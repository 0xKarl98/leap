#!/usr/bin/env python3
"""run.py OUT --seed N [--files K] [--generator NAME]: files of random declarations, elaborated by stock Lean and by leap, which have to print the same.

A generator is a module of this directory (generators, below): its `declarations(random, n)` gives a file's prelude and N declarations, the same for the
same seed, its `COMPONENT` names the part of leap they are about, and its docstring says what they try. Each run makes K files of every generator from the
seed N. The files are elaborated with Lean's `lean` and leap's `leap lean` on the PATH, in OUT, whose `lean-toolchain` is the Lean version leap is built
for (leap/lean-meta/lean-toolchain).

What is compared is all that each prints, without what the two may count apart: the numbers of metavariables, and the module's name within private names
and macro scopes.
accepted.json lists the differences that stay, each with its reason: a component, and regular expressions for the lines that stock and leap print in each
other's place. A difference that matches one is none.

A file with a difference is cut down to declarations that still make one, as it can depend on what was elaborated before, and written to
OUT/GENERATOR-I.lean. OUT/differences.jsonl has a line for each: `component`, `seed`, `file`, `declaration` (what is left of the file after the prelude),
and `stock` and `leap`, the lines that each prints in the other's place. The exit status is 0 with differences too, and another one when the comparison
itself did not work: a command that can't be run, a prelude stock refuses, stock not done in time."""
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
GENERATORS = ['instances', 'universes', 'matches', 'macros', 'views']
DECLARATIONS = 100
STOCK, LEAP = ['lean'], ['leap', 'lean']
TIMEOUT = 300
JOBS = 4
NOISE = [(re.compile(r'\?([um])\.\d+'), r'?\1'), (re.compile(r'_private(\.[A-Za-z_][A-Za-z_0-9]*)+\.0'), '_private'),
         (re.compile(r'_@(\.[A-Za-z_][A-Za-z_0-9]*)+\.\d+\._hygCtx'), '_@._hygCtx')]


class NoComparison(Exception):
    """The comparison did not work, whatever leap does."""


def output(command: list[str], file: Path) -> str:
    """What COMMAND prints for FILE, in its directory, without the file's name and what the two count apart."""
    try:
        run = subprocess.run([*command, file.name], cwd=file.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace', timeout=TIMEOUT)
        text = run.stdout + (f'ended by signal {-run.returncode}\n' if run.returncode < 0 else '')
    except subprocess.TimeoutExpired:
        text = f'not done after {TIMEOUT} s\n'
    if command == STOCK and re.search(r'^(ended by signal|not done after) ', text, re.M):
        raise NoComparison(f'{file.name}: stock {text[-300:]}')
    text = re.sub(rf'^\S*{re.escape(file.name)}:', 'FILE:', text, flags=re.M)
    for pattern, by in NOISE:
        text = pattern.sub(by, text)
    return text


Change = tuple[str, str]


class Case:
    """A file's prelude and declarations, and how to compare a part of them."""

    def __init__(self, name: str, prelude: str, declarations: list[str], accepted: list[dict[str, str]], work: Path):
        self.name, self.prelude, self.declarations, self.accepted, self.work, self.runs = name, prelude, declarations, accepted, work, 0

    def changes(self, declarations: list[str]) -> list[Change]:
        """The lines that stock and leap print in each other's place for these declarations, without the accepted ones."""
        self.runs += 1
        file = self.work / f'{self.name}_{self.runs}.lean'
        # leap answers a file it has seen from its cache.
        file.write_text('\n'.join([self.prelude, *declarations, f'-- {os.getpid()} {self.runs}', '']))
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            stock, leap = (text.splitlines() for text in pool.map(lambda command: output(command, file), (STOCK, LEAP)))
        file.unlink()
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


def check(generator: str, i: int, seed: int, accepted: list[dict[str, str]], out: Path, work: Path) -> dict[str, str | int] | None:
    """The line of differences.jsonl for the generator's file I, if stock and leap differ on it."""
    module = importlib.import_module(generator)
    prelude, declarations = module.declarations(random.Random(f'{seed}/{i}'), DECLARATIONS)
    case = Case(f'{generator}{i}', prelude, declarations, [x for x in accepted if x['component'] == module.COMPONENT], work)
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
    toolchain = (HERE.parents[1] / 'leap/lean-meta/lean-toolchain').read_text()
    (args.out / 'lean-toolchain').write_text(toolchain)
    with tempfile.TemporaryDirectory(dir=args.out, prefix='work-') as directory, concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        work = Path(directory)
        (work / 'lean-toolchain').write_text(toolchain)
        for generator in generators:
            file = work / f'{generator}.lean'
            file.write_text(importlib.import_module(generator).declarations(random.Random(0), 0)[0] + '\n')
            if printed := output(STOCK, file):
                raise NoComparison(f'{generator}: stock prints for the prelude: {printed[:300]}')
        runs = [(generator, i) for generator in generators for i in range(args.files)]
        found = [d for d in pool.map(lambda run: check(*run, args.seed, accepted, args.out, work), runs) if d]
    (args.out / 'differences.jsonl').write_text(''.join(json.dumps(d, ensure_ascii=False) + '\n' for d in found))
    for d in found:
        print(f'{d["component"]}: {args.out / str(d["file"])}')
    print(f'{len(runs)} files of {DECLARATIONS} declarations, {len(found)} with a difference')
    return 0


if __name__ == '__main__':
    sys.exit(main())
