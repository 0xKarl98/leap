"""python3 -m unittest test_run, in bench/random/: with a stock that prints each `#print` line's word, and a leap that prints some otherwise."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent

LEAN = '''#!/usr/bin/env python3
import re, sys
text = open(sys.argv[-1]).read()
prelude_error = {prelude_error}
word = ''
{wrong}
if prelude_error: print('error')
for i, word in enumerate(re.findall(r'^#synth (\\w+)', text, re.M)):
    print(f'{{sys.argv[-1]}}:{{i}}:0: {{word}}' if not ({wrong}) else 'WRONG')
'''


class RunTest(unittest.TestCase):
    def run_with(self, wrong: str, prelude_error: bool = False, accepted: str = '[]') -> tuple[subprocess.CompletedProcess[str], list[dict[str, str]]]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            here = root / 'bench/random'
            here.mkdir(parents=True)
            for name in ('run.py', 'instances.py'):
                (here / name).write_text((HERE / name).read_text())
            (here / 'accepted.json').write_text(accepted)
            (root / 'leap/lean-meta').mkdir(parents=True)
            (root / 'leap/lean-meta/lean-toolchain').write_text('leanprover/lean4:v4.0.0\n')
            (root / 'bench/leap-toolchain.sh').write_text(f'echo {root}\n')
            for file, w in (('elan/toolchains/leanprover--lean4---v4.0.0/bin/lean', 'False'), ('leap/target/release/leap-elab', wrong)):
                (root / file).parent.mkdir(parents=True)
                (root / file).write_text(LEAN.format(wrong=w, prelude_error=prelude_error))
                (root / file).chmod(0o755)
            run = subprocess.run([sys.executable, '-B', str(here / 'run.py'), str(root / 'out'), '--seed', '1', '--files', '2', '--generator', 'instances'],
                                 env=os.environ | {'ELAN_HOME': str(root / 'elan')}, capture_output=True, text=True)
            found = root / 'out/differences.jsonl'
            return run, [json.loads(line) for line in found.read_text().splitlines()] if found.exists() else []

    def test_equal_outputs_are_no_difference(self) -> None:
        run, found = self.run_with('False')
        self.assertEqual((run.returncode, found), (0, []), run.stderr)

    def test_a_difference_is_cut_down_to_its_declaration(self) -> None:
        run, found = self.run_with("word == 'Hashable'")
        self.assertEqual((run.returncode, len(found)), (0, 2), run.stderr)
        for d in found:
            self.assertEqual((d['component'], d['seed'], d['leap']), ('instance search', 1, 'WRONG'))
            self.assertRegex(d['declaration'], r'\A(set_option .* in\n)?#synth Hashable .*\Z')
            self.assertEqual(d['stock'], 'FILE:0:0: Hashable')

    def test_what_leap_says_early_is_no_difference_and_its_exit_status_is_one(self) -> None:
        early = "__import__('os').write(2, b'x (not finished): 1:0: error') and False"
        self.assertEqual(self.run_with(f"'#synth' in text and {early}")[1], [])
        found = self.run_with("word == 'Repr' and __import__('atexit').register(__import__('os')._exit, 3) is None")[1]
        self.assertEqual({d['leap'].splitlines()[-1] for d in found}, {'exit status 3'})

    def test_an_accepted_difference_is_none_and_hides_no_other(self) -> None:
        accepted = json.dumps([{'component': 'instance search', 'stock': '.*Hashable', 'leap': 'WRONG', 'reason': 'a test'}])
        self.assertEqual(self.run_with("word == 'Hashable'", accepted=accepted)[1], [])
        found = self.run_with("word in ('Hashable', 'BEq')", accepted=accepted)[1]
        self.assertEqual({d['declaration'].split('#synth ')[1].split()[0] for d in found}, {'BEq'})

    def test_a_leap_that_does_not_start_is_no_comparison(self) -> None:
        run, _ = self.run_with("print('no toolchain set')")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn('leap does not start: no toolchain set', run.stderr)

    def test_a_prelude_that_stock_refuses_is_no_comparison(self) -> None:
        run, found = self.run_with('False', prelude_error=True)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn('stock prints for the prelude', run.stderr)


if __name__ == '__main__':
    unittest.main()
