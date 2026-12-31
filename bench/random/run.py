#!/usr/bin/env python3
"""run.py OUT --seed N [--files K] [--generator NAME]: files of random declarations, elaborated by stock Lean and by leap, which have to print the same.

A generator is a module of this directory (generators, below): its `declarations(random, n)` gives a file's prelude and N declarations, the same for the
same seed, its `COMPONENT` names the part of leap they are about, and its docstring says what they try. Each run makes K files of every generator from the
seed N. The files are elaborated by leap's release build of this checkout (leap/target/release, with its native library) on its published toolchain set
(bench/leap-toolchain.sh), and by elan's Lean of the version that leap is built for (leap/lean-meta/lean-toolchain).

What is compared is all that each prints on stdout and its exit status, without what the two may count apart: the numbers of metavariables, and the module's name within private names
and macro scopes.
accepted.json lists the differences that stay, each with its reason: a component, and regular expressions for the lines that stock and leap print in each
other's place. A difference that matches one is none.

A file with a difference is cut down to declarations that still make one, as it can depend on what was elaborated before, and written to
OUT/GENERATOR-I.lean. OUT/differences.jsonl has a line for each: `component`, `seed`, `file`, `declaration` (what is left of the file after the prelude),
and `stock` and `leap`, the lines that each prints in the other's place. The exit status is 0 with differences too, and another one when the comparison
itself did not work: a program that is missing, a prelude stock refuses, a leap that
does not start, stock not done in time."""
import argparse
import concurrent.futures
import difflib
import importlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
GENERATORS = ['instances', 'universes', 'matches', 'macros', 'views']
DECLARATIONS = 100
TIMEOUT = 300
JOBS = 4
NOISE = [(re.compile(r'\?([um])\.\d+'), r'?\1'), (re.compile(r'_private(\.[A-Za-z_][A-Za-z_0-9]*)+\.0'), '_private'),
         (re.compile(r'_@(\.[A-Za-z_][A-Za-z_0-9]*)+\.\d+\._hygCtx'), '_@._hygCtx')]


class NoComparison(Exception):
    """The comparison did not work, whatever leap does."""


class Side:
    """Stock Lean or leap: a command that elaborates the file named last, and its environment."""

    def __init__(self, command: list[str], env: dict[str, str]):
        self.command, self.env = command, env


def sides(work: Path) -> tuple[Side, Side]:
    """Stock and leap for files in WORK, leap with a home of its own there, which has nothing but its toolchain set."""
    toolchain = (REPO / 'leap/lean-meta/lean-toolchain').read_text().strip()
    (work / 'lean-toolchain').write_text(toolchain + '\n')
    name = toolchain.replace('/', '--').replace(':', '---')
    elan = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan'))
    published = subprocess.run(['bash', REPO / 'bench/leap-toolchain.sh', REPO], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    installed = work / 'home/.cache/leap/toolchains'
    installed.mkdir(parents=True)
    (installed / name).symlink_to(published)
    # leap does what the name it is started by says.
    (work / 'leap').symlink_to(REPO / 'leap/target/release/leap-elab')
    env = {k: v for k, v in os.environ.items() if not k.startswith(('LEAP_', 'LEAN_'))}
    return (Side([str(elan / 'toolchains' / name / 'bin/lean')], env),
            Side([str(work.resolve() / 'leap'), 'lean'], env | {'HOME': str(work.resolve() / 'home'), 'ELAN_HOME': str(elan), 'LEAP_NO_UPDATE_CHECK': '1'}))


def output(side: Side, file: Path, stderr: bool = False) -> str:
    """What SIDE prints for FILE, in its directory, and its exit status if it isn't 0, without the file's name and what the two count apart. STDERR, where
    leap tells of errors before a slow file is done, is left out unless asked for."""
    try:
        run = subprocess.run([*side.command, file.name], cwd=file.parent, env=side.env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors='replace', timeout=TIMEOUT)
        ended = f'ended by signal {-run.returncode}\n' if run.returncode < 0 else f'exit status {run.returncode}\n' if run.returncode else ''
        text = (run.stderr if stderr else '') + run.stdout + ended
    except subprocess.TimeoutExpired:
        text = f'not done after {TIMEOUT} s\n'
    text = re.sub(rf'^\S*{re.escape(file.name)}:', 'FILE:', text, flags=re.M)
    for pattern, by in NOISE:
        text = pattern.sub(by, text)
    return text


Change = tuple[str, str]


class Case:
    """A file's prelude and declarations, and how to compare a part of them."""

    def __init__(self, name: str, prelude: str, declarations: list[str], accepted: list[dict[str, str]], work: Path, both: tuple[Side, Side]):
        self.name, self.prelude, self.declarations, self.accepted, self.work, self.both, self.runs = name, prelude, declarations, accepted, work, both, 0

    def changes(self, declarations: list[str]) -> list[Change]:
        """The lines that stock and leap print in each other's place for these declarations, without the accepted ones."""
        self.runs += 1
        file = self.work / f'{self.name}_{self.runs}.lean'
        # leap answers a file it has seen from its cache.
        file.write_text('\n'.join([self.prelude, *declarations, f'-- {os.getpid()} {self.runs}', '']))
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            stock, leap = (text.splitlines() for text in pool.map(lambda side: output(side, file), self.both))
        file.unlink()
        if stock and re.match(r'(ended by signal|not done after) ', stock[-1]):
            raise NoComparison(f'{file.name}: stock: {stock[-1]}')
        blocks = [block for block in difflib.SequenceMatcher(None, stock, leap, autojunk=False).get_opcodes() if block[0] != 'equal']
        return [('\n'.join(stock[a:b]), '\n'.join(leap[c:d])) for _, a, b, c, d in blocks if not self.is_accepted(stock[a:b], leap[c:d])]

    def is_accepted(self, stock: list[str], leap: list[str]) -> bool:
        """Whether these lines in each other's place are an accepted difference, or one in each line."""
        def one(s: str, l: str) -> bool:
            return any(re.fullmatch(x['stock'], s) and re.fullmatch(x['leap'], l) for x in self.accepted)
        return one('\n'.join(stock), '\n'.join(leap)) or len(stock) == len(leap) and all(map(one, stock, leap))

    def reduced(self) -> list[str]:
        """The declarations without those that a difference doesn't need, taken out in ever smaller parts."""
        kept, part = self.declarations, max(1, len(self.declarations) // 2)
        while True:
            i = 0
            while i < len(kept):
                rest = kept[:i] + kept[i + part:]
                if rest and self.changes(rest):
                    kept = rest
                else:
                    i += part
            if part == 1:
                return kept
            part = max(1, part // 2)


def check(generator: str, i: int, seed: int, accepted: list[dict[str, str]], out: Path, work: Path, both: tuple[Side, Side]) -> dict[str, str | int] | None:
    """The line of differences.jsonl for the generator's file I, if stock and leap differ on it."""
    module = importlib.import_module(generator)
    prelude, declarations = module.declarations(random.Random(f'{seed}/{i}'), DECLARATIONS)
    case = Case(f'{generator}{i}', prelude, declarations, [x for x in accepted if x['component'] == module.COMPONENT], work, both)
    if not case.changes(declarations):
        return None
    kept = case.reduced()
    # A difference that does not come every time is one of the whole file.
    changes = case.changes(kept) or [('', 'a difference that did not come again')]
    file = f'{generator}-{i}.lean'
    (out / file).write_text('\n'.join([prelude, *kept, '']))
    return {'component': module.COMPONENT, 'seed': seed, 'file': file, 'declaration': '\n'.join(kept),
            'stock': '\n'.join(s for s, _ in changes), 'leap': '\n'.join(l for _, l in changes)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('out', type=Path)
    parser.add_argument('--seed', type=int, required=True)
    parser.add_argument('--files', type=int, default=40)
    parser.add_argument('--generator', choices=GENERATORS, action='append')
    args = parser.parse_args()
    sys.path.insert(0, str(HERE))
    generators = args.generator or GENERATORS
    accepted = json.loads((HERE / 'accepted.json').read_text())
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out, prefix='work-') as directory, concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        work = Path(directory)
        both = sides(work)
        for generator in generators:
            file = work / f'{generator}.lean'
            file.write_text(importlib.import_module(generator).declarations(random.Random(0), 0)[0] + '\n')
            if printed := output(both[0], file, stderr=True):
                raise NoComparison(f'{generator}: stock prints for the prelude: {printed[:300]}')
        # Whatever leap prints for this is about its installation, not a difference in every file.
        (work / 'starts.lean').write_text('def x := 1\n')
        if printed := output(both[1], work / 'starts.lean', stderr=True):
            raise NoComparison(f'leap does not start: {printed[:300]}')
        runs = [(generator, i) for generator in generators for i in range(args.files)]
        found = [d for d in pool.map(lambda run: check(*run, args.seed, accepted, args.out, work, both), runs) if d]
    (args.out / 'differences.jsonl').write_text(''.join(json.dumps(d, ensure_ascii=False) + '\n' for d in found))
    for d in found:
        print(f'{d["component"]}: {args.out / str(d["file"])}')
    print(f'{len(runs)} files of {DECLARATIONS} declarations, {len(found)} with a difference')
    return 0


if __name__ == '__main__':
    sys.exit(main())
