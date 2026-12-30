#!/usr/bin/env python3
"""limited.py SECONDS CMD...: runs CMD and exits as it does. When CMD isn't done after SECONDS, stderr gets what each process it started is
doing, all of them are ended, and the exit status is 124: the threads with their states and stacks, what they wait for, and how much the
processes compute and read from the disk meanwhile. Linux only.

It needs no debugger. A thread's stack is read from the process's memory, which a process may do with those it started: the words of the
stack that follow a call instruction, by their functions' names. A few can be left over from calls that have returned."""
import bisect
import ctypes
import os
import platform
import re
import signal
import struct
import subprocess
import sys
import time
from pathlib import Path

PROC = Path('/proc')
MARK = f'LEAP_LIMITED={os.getpid()}-{time.time_ns()}'
FRAMES = 45  # of a thread
STACK = 1 << 18  # bytes of a stack that are looked at
X86 = platform.machine() == 'x86_64'
# The calls that say what a thread waits for, by whether the first argument is a file.
CALLS = {0: ('read', True), 1: ('write', True), 7: ('poll', False), 61: ('wait4', False), 72: ('fcntl', True), 73: ('flock', True), 74: ('fsync', True),
         202: ('futex', False), 230: ('clock_nanosleep', False), 232: ('epoll_wait', True), 247: ('waitid', False), 271: ('ppoll', False)} if X86 else {}


def text(path):
    try:
        return path.read_text(errors='replace')
    except OSError:
        return ''


def link(path):
    try:
        return os.readlink(path)
    except OSError:
        return '?'


def processes():
    """Those that CMD started, itself included: they have the mark in their environment."""
    found = []
    for p in PROC.iterdir():
        if p.name.isdigit() and p.name != str(os.getpid()):
            try:
                if MARK.encode() in (p / 'environ').read_bytes().split(b'\0'):
                    found.append(p)
            except OSError:
                pass
    return sorted(found, key=lambda p: int(p.name))


def usage(p):
    """What `p` has used: seconds computed, pages it waited for the disk for, bytes read from the disk."""
    stat = text(p / 'stat').rpartition(')')[2].split()
    if len(stat) < 13:
        return None
    read = re.search(r'^read_bytes: (\d+)', text(p / 'io'), re.M)
    return (int(stat[11]) + int(stat[12])) / os.sysconf('SC_CLK_TCK'), int(stat[9]), int(read[1]) if read else 0


class Symbols:
    """The functions of the files that the processes have mapped, by address."""

    def __init__(self):
        self.files = {}

    def name(self, file, at):
        if file not in self.files:
            rows = []
            for args in (['nm', '-C', '--defined-only', file], ['nm', '-C', '-D', '--defined-only', file]):
                try:
                    out = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=120).stdout.decode(errors='replace')
                except (OSError, subprocess.TimeoutExpired):
                    out = ''
                rows = sorted((int(a, 16), n) for a, kind, n in re.findall(r'^([0-9a-f]+) ([tTwWiu]) (.*)$', out, re.M))
                if rows:
                    break
            self.files[file] = ([a for a, _ in rows], [n for _, n in rows])
        starts, names = self.files[file]
        i = bisect.bisect_right(starts, at) - 1
        return names[i] if i >= 0 else hex(at)


def follows_call(code):
    """Whether the 7 bytes `code` end in a call instruction (x86-64)."""
    return code[2] == 0xe8 or any(code[7 - n] == 0xff and code[8 - n] >> 3 & 7 == 2 for n in range(2, 8))


class Memory:
    """A process's memory, and which of it is code."""

    def __init__(self, p):
        self.file = open(p / 'mem', 'rb', 0)
        self.maps, bases = [], {}
        for line in text(p / 'maps').splitlines():
            span, kind, offset, _, _, *name = line.split(None, 5)
            start, end = (int(x, 16) for x in span.split('-'))
            name = name[0] if name else ''
            if int(offset, 16) == 0:
                bases.setdefault(name, start)
            self.maps.append((start, end, kind, name))
        self.code = [(start, end, name, bases[name]) for start, end, kind, name in self.maps if 'x' in kind and name.startswith('/') and name in bases]

    def read(self, at, n):
        try:
            self.file.seek(at)
            return self.file.read(n)
        except (OSError, ValueError, OverflowError):
            return b''

    def function(self, at, symbols, is_return):
        for start, end, name, base in self.code:
            if start <= at < end:
                if is_return and X86:
                    code = self.read(at - 7, 7)
                    if len(code) < 7 or not follows_call(code):
                        return None
                return f"{symbols.name(name, at - base - is_return)}  [{os.path.basename(name)}]"
        return None

    def stack(self, sp, pc, symbols):
        frames = [self.function(pc, symbols, False) or hex(pc)]
        end = next((end for start, end, _, _ in self.maps if start <= sp < end), sp)
        words = self.read(sp, min(STACK, end - sp))
        for (word,) in struct.iter_unpack('<Q', words[:len(words) // 8 * 8]):
            name = self.function(word, symbols, True)
            if name and name != frames[-1]:
                frames.append(name)
                if len(frames) == FRAMES:
                    break
        return frames


def thread(p, t, memory, symbols):
    """The lines about thread `t` of process `p`."""
    call = text(t / 'syscall').split()
    state = text(t / 'stat').rpartition(')')[2].split()[:1]
    what = ' '.join(call[:1]) or 'gone'
    if len(call) == 9:
        nr, args = int(call[0]), [int(a, 16) for a in call[1:7]]
        name, has_file = CALLS.get(nr, (f'call {nr}', False))
        what = name + (f" of {args[0]}: {link(p / 'fd' / str(args[0]))}" if has_file else '')
        if name in ('poll', 'ppoll') and memory:
            fds = struct.unpack(f'<{min(args[1], 16) * 2}i', memory.read(args[0], min(args[1], 16) * 8) or bytes(min(args[1], 16) * 8))[::2]
            what += ' of ' + ', '.join(f"{fd}: {link(p / 'fd' / str(fd))}" for fd in fds)
        elif name in ('futex', 'wait4', 'waitid'):
            what += f' {hex(args[0])}' if name == 'futex' else f' {ctypes.c_int(args[0]).value}'
    lines = [f"  thread {t.name} {text(t / 'comm').strip()}: {'/'.join(state)}, {what}, in the kernel at {text(t / 'wchan') or '-'}"]
    if memory and len(call) in (3, 9):
        lines += [f'      {frame}' for frame in memory.stack(int(call[-2], 16), int(call[-1], 16), symbols)]
    return lines


def report(seconds, out):
    print(f'not done after {seconds:g} s', file=out)
    for name in ('loadavg', 'pressure/cpu', 'pressure/io', 'pressure/memory'):
        print(f"{name}: {' | '.join(text(PROC / name).splitlines())}", file=out)
    print(' '.join(re.findall(r'^(?:MemAvailable|Dirty|Writeback):.*', text(PROC / 'meminfo'), re.M)), file=out)
    before = {p: usage(p) for p in processes()}
    time.sleep(2)
    symbols = Symbols()
    for p in processes():
        now, was = usage(p), before.get(p)
        if not now:
            continue
        parent = text(p / 'stat').rpartition(')')[2].split()[1]
        print(f"\nprocess {p.name}, child of {parent}: {text(p / 'cmdline').replace(chr(0), ' ')[:300]}", file=out)
        print(f'  {now[0]:.2f} s computed, {now[1]} page faults from the disk, {now[2] >> 20} MB read' +
              (f'; in the last 2 s {now[0] - was[0]:.2f} s, {now[1] - was[1]}, {(now[2] - was[2]) >> 10} KB' if was else ''), file=out)
        for fd in sorted((p / 'fd').iterdir() if os.access(p / 'fd', os.R_OK) else [], key=lambda fd: int(fd.name)):
            locks = re.findall(r'^lock:\s*(.*)$', text(p / 'fdinfo' / fd.name), re.M)
            if locks or link(fd).startswith(('pipe:', 'socket:')):
                print(f"  file {fd.name}: {link(fd)}{''.join(' LOCK ' + lock for lock in locks)}", file=out)
        try:
            memory = Memory(p)
        except OSError as e:
            memory = None
            print(f'  no stacks: {e}', file=out)
        for t in sorted((p / 'task').iterdir(), key=lambda t: int(t.name)):
            print('\n'.join(thread(p, t, memory, symbols)), file=out)
    waiting = [line for line in text(PROC / 'locks').splitlines() if '->' in line]
    print('\nwaiting for locks:', *(waiting or ['nobody']), sep='\n  ', file=out)


def main():
    seconds, command = float(sys.argv[1]), sys.argv[2:]
    # A process whose parent has ended becomes this one's child, so that its memory can be read too.
    ctypes.CDLL(None).prctl(36, 1, 0, 0, 0)  # PR_SET_CHILD_SUBREAPER
    name, _, value = MARK.partition('=')
    child = subprocess.Popen(command, env={**os.environ, name: value})
    try:
        code = child.wait(seconds)
        sys.exit(code if code >= 0 else 128 - code)
    except subprocess.TimeoutExpired:
        pass
    try:
        report(seconds, sys.stderr)
    finally:
        sys.stderr.flush()
        while left := processes():
            for p in left:
                try:
                    os.kill(int(p.name), signal.SIGKILL)
                except ProcessLookupError:
                    pass
            # The ended ones that nobody waits for go.
            try:
                while os.waitpid(-1, os.WNOHANG)[0]:
                    pass
            except ChildProcessError:
                break
            time.sleep(0.05)
    sys.exit(124)


if __name__ == '__main__':
    main()
