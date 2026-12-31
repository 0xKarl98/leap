#!/usr/bin/env python3
"""lean-file.py stock|RELEASE filled|new OUT.json: how long `lean FILE` takes on a small file without a project, by stock Lean (elan's `lean`) or by the
extracted leap release RELEASE: the mean over FILES, each with a line of its own at every run, as after an edit; in a home that earlier runs filled, or in a new
one at each run. OUT.json has the seconds of each round over FILES (rounds) and the middle one (wallSeconds). A round before those is thrown away."""
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

ROUNDS = 9
FILES = ('''def clamp (x lo hi : Int) : Int := if x < lo then lo else if x > hi then hi else x

theorem clamp_ge (x lo hi : Int) (h : lo ≤ hi) : lo ≤ clamp x lo hi := by
  unfold clamp; split <;> (try split) <;> omega
''', '''def g (a b : Nat) : Nat := if h : b = 0 then a else g b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

example : g 0 0 = 0 := by unfold g; simp
''', '''theorem one : 1 + 1 = 2 := rfl
''')


def main(arm, home, out):
    user, version = Path.home(), (Path.home() / 'code/leap-scratch/ml-check/lean-toolchain').read_text()
    lean = user / '.elan/bin/lean' if arm == 'stock' else Path(arm).resolve() / 'bin/lean'
    # What a run leaves going in its home may still write there when the directory goes.
    with tempfile.TemporaryDirectory(prefix='lean-file-', ignore_cleanup_errors=True) as tmp:
        work = Path(tmp) / 'work'
        work.mkdir()
        (work / 'lean-toolchain').write_text(version)

        def new_home(name):
            """An empty home, but for the release's own toolchain, which its first use would download."""
            at = Path(tmp) / name
            toolchains = at / '.cache/leap/toolchains'
            toolchains.mkdir(parents=True)
            if arm != 'stock':
                (toolchains / version.strip().replace('/', '--').replace(':', '---')).symlink_to(lean.parent.parent / 'toolchain')
            return at

        def seconds(text, run, at):
            (work / 'File.lean').write_text(f'{text}\nexample : {run} = {run} := rfl\n')
            env = {'HOME': str(at), 'ELAN_HOME': str(user / '.elan'), 'PATH': '/usr/bin:/bin', 'TMPDIR': tmp, 'LC_ALL': 'C.UTF-8'}
            start = time.perf_counter()
            r = subprocess.run([lean, 'File.lean'], cwd=work, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            took = time.perf_counter() - start
            if r.returncode != 0:
                sys.exit(f'lean-file.py: {lean} exited {r.returncode}: {r.stdout[:2000]}')
            return took

        filled = new_home('filled')
        rounds = [statistics.mean(seconds(text, len(FILES) * r + i, filled if home == 'filled' else new_home(f'home-{r}-{i}')) for i, text in enumerate(FILES))
                  for r in range(ROUNDS + 1)][1:]
    Path(out).write_text(json.dumps({'rounds': rounds, 'wallSeconds': statistics.median(rounds)}) + '\n')


if __name__ == '__main__':
    match sys.argv[1:]:
        case [arm, 'filled' | 'new' as home, out]:
            main(arm, home, out)
        case _:
            sys.exit('usage: lean-file.py stock|RELEASE filled|new OUT.json')
