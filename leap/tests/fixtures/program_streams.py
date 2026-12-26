"""A program that the user starts reads and writes the standard streams of its caller as it goes (#1056): `program_streams.py
COMMAND...` talks to the program of `program_streams.lean`, line by line, through pipes and through a terminal."""
import os
import pty
import select
import signal
import subprocess
import sys
import time

command = sys.argv[1:]
LIMIT = 60


def expect(fd: int, wanted: bytes) -> bytes:
    """What comes from `fd` up to `wanted`, or fail."""
    got, end = b"", time.monotonic() + LIMIT
    while wanted not in got:
        if not select.select([fd], [], [], max(0, end - time.monotonic()))[0]:
            sys.exit(f"no {wanted!r} from {command} within {LIMIT} s, only {got!r}")
        new = os.read(fd, 4096)
        if not new:
            sys.exit(f"{command} ended before {wanted!r}, after {got!r}")
        got += new
    return got


# Each line's reply comes before the next line is sent. The two outputs stay apart, and the exit status is the program's.
program = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
out, err = b"", expect(program.stderr.fileno(), b"ready\n")
for line in (b"one", b"two"):
    program.stdin.write(line + b"\n")
    program.stdin.flush()
    out += expect(program.stdout.fileno(), b"echo: " + line + b"\n")
program.stdin.close()
ended = time.monotonic()
out, err = out + program.stdout.read(), err + program.stderr.read()
code = program.wait(LIMIT)
# The program leaves a `sleep 100` behind, which has none of its streams.
if (out, err, code) != (b"echo: one\necho: two\nbye\n", b"ready\n", 3) or time.monotonic() - ended > LIMIT:
    sys.exit(f"{command}: {out!r}, {err!r}, exit {code}")

# A high status is the program's own, not a signal's. A signal's is told in one line at most.
for argument, codes, told in [("200", [200], [b""]), ("killed", [-9, 137], [b"", b"error: the program was terminated by signal 9\n"])]:
    done = subprocess.run(command + [argument], stdin=subprocess.DEVNULL, capture_output=True, timeout=LIMIT)
    out = b"" if argument == "killed" else b"bye\n"
    if done.returncode not in codes or done.stdout != out or done.stderr not in [b"ready\n" + more for more in told]:
        sys.exit(f"{command} {argument}: {done.stdout!r}, {done.stderr!r}, exit {done.returncode}")

# In a terminal, where a program outside the foreground's process group would be stopped as it reads.
pid, terminal = pty.fork()
if pid == 0:
    # A job in the background has the interrupt ignored, and the programs it starts too.
    signal.signal(signal.SIGINT, signal.SIG_DFL)
    os.execvp(command[0], command)
expect(terminal, b"ready\r\n")
os.write(terminal, b"three\n")
expect(terminal, b"echo: three\r\n")
# The terminal's interrupt ends it.
os.write(terminal, b"\x03")
end = time.monotonic() + LIMIT
while (done := os.waitpid(pid, os.WNOHANG))[0] == 0:
    if time.monotonic() > end:
        os.killpg(pid, signal.SIGKILL)
        sys.exit(f"{command} goes on after an interrupt")
    time.sleep(0.05)
if done[1] == 0:
    sys.exit(f"{command} ended well on an interrupt")
