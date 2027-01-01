#!/usr/bin/env python3
"""edits.py prepare OUT ARM | unit OUT ARM | inputs: how long after a one-line edit in the editor the whole file is right, by stock Lean's
language server or leap's, on the CPUs that BENCH_CPUS names.

FILES are the files edited, each with its project in the shared data. ARM is `stock` or a leap checkout with its measured build
(bench/measure-build.sh). prepare gives ARM a copy of its own of each project (~/stock-builds/edits/stock or .../leap) and builds there, with
ARM, what the files import, and the files; its logs go to OUT. unit measures, and writes OUT/records.json: one record, whose window's
wallSeconds adds up the files' medians, with each file's seconds beside it. inputs prints what of this script decides the times.

A file is opened, and when it is done, one line is put in and taken out again, in two theorems: the file's first with at least two tactics and the one nearest its
middle; in each a `skip` before the middle tactic, then a line with an error there. An edit's `whole` ends when the server has answered that all diagnostics
of the version are out, its `error` when the error that was put in is. An edit after which the messages are not those of the file
as it is, and the error put in, makes the measurement no measurement."""
import hashlib
import json
import os
from pathlib import Path
import queue
import re
import statistics
import subprocess
import sys
import threading
import time

REPO = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(REPO / 'bench'))
from window import parse_cpus  # noqa: E402

SHARED = Path.home() / 'code/leap-scratch/projects'
COPIES = Path.home() / 'stock-builds/edits'
FILES = {
    'Clean': ['Clean/Circomlib/Gates.lean', 'Clean/Gadgets/SHA256/Maj32.lean', 'Clean/Halo2/Keygen/Semantics.lean', 'Clean/Tables/BLAKE3/ProcessBlocksInductive.lean'],
    'CompPoly': ['CompPoly/Bivariate/CMvEquiv.lean', 'CompPoly/Fields/Binary/AdditiveNTT/Intermediate.lean', 'CompPoly/Multivariate/Lawful.lean', 'CompPoly/Univariate/Raw/Ops.lean'],
    'Strata': ['Strata/DL/Lambda/LExprDenoteBeta.lean', 'Strata/DL/Lambda/LExprTypeSpecProps.lean', 'Strata/Languages/Core/IncrementalSolveCorrect.lean',
               'Strata/Languages/Core/Typing/Soundness/TypingAssumptions.lean'],
}
THEOREM = re.compile(r'(@\[.*\] *)?((private|protected|omit .* in) )*(theorem|lemma)\b')
WRONG = 'nope_undefined'
SILENCE = 900  # seconds without a word of the server


class Failed(Exception):
    """Why there is no measurement."""


def theorems(lines):
    """Each theorem of LINES whose proof has at least two tactics side by side: its first line, the line after its last, those tactics' lines and their indentation."""
    i = 0
    while i < len(lines):
        if not THEOREM.match(lines[i]):
            i += 1
            continue
        j = i + 1
        while j < len(lines) and (not lines[j].strip() or lines[j][0].isspace() or lines[j][0] == '|'):
            j += 1
        by = next((k for k in range(i, j) if re.search(r'(:=|=>) by$', lines[k].rstrip())), None)
        first = None if by is None else next((k for k in range(by + 1, j) if lines[k].strip() and not lines[k].strip().startswith('--')), None)
        if first is not None:
            pad = len(lines[first]) - len(lines[first].lstrip())
            tactics = [k for k in range(by + 1, j) if re.match(r' {%d}[^\s\-·|)}\]]' % pad, lines[k])]
            if pad and len(tactics) >= 2:
                yield i, j, tactics, ' ' * pad
        i = j


def places(lines):
    """The theorems edited in LINES."""
    found = list(theorems(lines))
    if not found:
        raise Failed('no theorem to edit')
    middle = min(found, key=lambda t: abs(t[0] - len(lines) / 2))
    return [found[0]] + ([middle] if middle != found[0] else [])


class Server:
    """The language server COMMAND in the directory PROJECT with one file open."""

    def __init__(self, command, env, project, file):
        self.uri, self.version = (project / file).as_uri(), 0
        self.process = subprocess.Popen(command, cwd=project, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        self.inbox = queue.Queue()
        self.reader = threading.Thread(target=self.read, daemon=True)
        self.reader.start()
        self.send(id=0, method='initialize', params={'processId': os.getpid(), 'rootUri': project.as_uri(),
                                                      'capabilities': {'lean': {'incrementalDiagnosticSupport': True}}})
        self.answer(0, None)
        self.send(method='initialized', params={})

    def read(self):
        out = self.process.stdout
        while True:
            length = 0
            while line := out.readline().strip():
                if line.lower().startswith(b'content-length'):
                    length = int(line.split(b':')[1])
            if not length:
                self.inbox.put((0, None))
                return
            self.inbox.put((time.monotonic(), json.loads(out.read(length))))

    def send(self, **message):
        body = json.dumps({'jsonrpc': '2.0', **message}).encode()
        self.process.stdin.write(b'Content-Length: %d\r\n\r\n' % len(body) + body)
        self.process.stdin.flush()

    def answer(self, request, broken):
        """The answer to REQUEST: when it came, when an error within the lines BROKEN was there (None when none was), and the file's errors."""
        seen, errors = None, []
        while True:
            try:
                at, m = self.inbox.get(timeout=SILENCE)
            except queue.Empty:
                raise Failed(f'the server was silent for {SILENCE} s') from None
            if m is None:
                raise Failed('the server ended')
            if 'method' in m and 'id' in m:
                self.send(id=m['id'], result=None)
                continue
            p = m.get('params') or {}
            if m.get('method') == 'textDocument/publishDiagnostics' and p['uri'] == self.uri and p.get('version') in (None, self.version):
                errors = (errors if p.get('isIncremental') else []) + [d for d in p['diagnostics'] if d.get('severity') == 1]
                if broken and seen is None and any(broken[0] <= d['range']['start']['line'] < broken[1] for d in errors):
                    seen = at
            if m.get('id') == request and 'method' not in m:
                if 'error' in m:
                    raise Failed(f'the server answered {m["error"]}')
                return at, seen, sorted((d['range']['start']['line'], d['message']) for d in errors)

    def show(self, text, broken=None):
        """The file as TEXT: the seconds until it is done and until an error is within the lines BROKEN, and its errors."""
        self.version += 1
        start = time.monotonic()
        if self.version == 1:
            self.send(method='textDocument/didOpen', params={'textDocument': {'uri': self.uri, 'languageId': 'lean4', 'version': 1, 'text': text}, 'dependencyBuildMode': 'never'})
        else:
            self.send(method='textDocument/didChange', params={'textDocument': {'uri': self.uri, 'version': self.version}, 'contentChanges': [{'text': text}]})
        self.send(id=self.version, method='textDocument/waitForDiagnostics', params={'uri': self.uri, 'version': self.version})
        done, seen, errors = self.answer(self.version, broken)
        # The next edit of somebody who types comes later than the answer to this one.
        time.sleep(0.3)
        return done - start, None if seen is None else seen - start, errors

    def end(self):
        self.process.kill()
        self.process.wait()
        self.reader.join()
        self.process.stdin.close()
        self.process.stdout.close()


def edited(command, env, project, file):
    """The seconds of FILE's opening and of each edit in it."""
    text = (project / file).read_text()
    lines = text.split('\n')
    server = Server(command, env, project, file)
    try:
        opened, _, base = server.show(text)
        if any('mports are out of date' in message or 'ependencies are out of date' in message for _, message in base):
            raise Failed(f'{file}: {base[0][1][:200]}')
        whole, error = [], []
        for start, end, tactics, pad in places(lines):
            at = tactics[len(tactics) // 2]
            for line, broken in ((f'{pad}skip', None), (f'{pad}exact {WRONG}', (start, end + 1))):
                seconds, seen, errors = server.show('\n'.join(lines[:at] + [line] + lines[at:]), broken)
                if broken is None and len(errors) != len(base) or broken and (seen is None or not any(WRONG in message for _, message in errors)):
                    raise Failed(f'{file}: after {line.strip()!r} in line {at + 1} the errors are {errors[:3]}')
                whole.append(seconds)
                if broken:
                    error.append(seen)
                seconds, _, errors = server.show(text)
                if errors != base:
                    raise Failed(f'{file}: without {line.strip()!r} in line {at + 1} the errors are {errors[:3]}, not {base[:3]}')
                whole.append(seconds)
        return {'open': opened, 'whole': whole, 'error': error}
    finally:
        server.end()


def tools(arm):
    """ARM's name here, the directory of its programs, its language server and the environment it runs in."""
    env = {'HOME': os.environ['HOME'], 'TMPDIR': os.environ.get('TMPDIR', '/tmp'), 'LANG': 'C.UTF-8', 'LAKE_NO_CACHE': '1', 'LAKE_ARTIFACT_CACHE': 'false', 'ELAN_HOME': str(Path.home() / '.elan')}
    system = f'{Path.home()}/.elan/bin:/usr/local/bin:/usr/bin:/bin'
    if arm == 'stock':
        return 'stock', ['lake', 'serve'], ['lake', 'build'], {**env, 'PATH': system}
    bin_ = COPIES / 'bin'
    bin_.mkdir(parents=True, exist_ok=True)
    (bin_ / 'leap').unlink(missing_ok=True)
    (bin_ / 'leap').symlink_to(Path(arm).resolve() / 'leap/target/measure/leap-elab')
    toolchain = subprocess.run(['bash', REPO / 'bench/leap-toolchain.sh', arm], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    return 'leap', [str(bin_ / 'leap'), 'serve'], [str(bin_ / 'leap'), 'build'], {**env, 'PATH': f'{bin_}:{system}', 'LEAP_TOOLCHAIN': toolchain, 'LEAP_CACHE_URL': 'http://127.0.0.1:9'}


def prepare(out, arm):
    name, _, build, env = tools(arm)
    for project, files in FILES.items():
        where = COPIES / name / project
        where.mkdir(parents=True, exist_ok=True)
        # What ARM built here before stays, and is built again where it no longer fits. Of stock's builds the shared data has those of Mathlib.
        subprocess.run(['rsync', '-a', '--delete', '--copy-unsafe-links', '--chmod=u+w', '--exclude=/.lake/build', '--exclude=/.lake/leap',
                        *([] if arm == 'stock' else ['--exclude=.lake/build']), f'{SHARED / project}/', f'{where}/'], check=True)
        with open(out / f'edits-{name}-{project}.log', 'w') as log:
            if subprocess.run([*build, *(f.removesuffix('.lean').replace('/', '.') for f in files)], cwd=where, env=env, stdout=log, stderr=subprocess.STDOUT).returncode != 0:
                sys.exit(f'edits.py: {name} did not build {project} ({log.name})')


def unit(out, arm):
    os.sched_setaffinity(0, parse_cpus(os.environ.get('BENCH_CPUS', '0-7')))
    name, serve, _, env = tools(arm)
    files, why = {}, None
    try:
        for project, names in FILES.items():
            for file in names:
                files[file] = edited(serve, env, COPIES / name / project, file)
                print(file, json.dumps(files[file]), flush=True)
    except Failed as e:
        why = str(e)
    window = None if why else {'wallSeconds': sum(statistics.median(f['whole']) for f in files.values())}
    (out / 'records.json').write_text(json.dumps([{'unit': 'editor', 'cache': 'edit', 'ok': why is None, 'why': why, 'window': window, 'lanes': None, 'files': files}], indent=1) + '\n')


def main(args):
    match args:
        case ['inputs']:
            print(hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        case ['prepare' | 'unit' as step, out, arm]:
            Path(out).mkdir(parents=True, exist_ok=True)
            {'prepare': prepare, 'unit': unit}[step](Path(out).resolve(), arm if arm == 'stock' else str(Path(arm).resolve()))
        case _:
            sys.exit('usage: edits.py inputs | prepare OUT stock|TREE | unit OUT stock|TREE')


if __name__ == '__main__':
    main(sys.argv[1:])
