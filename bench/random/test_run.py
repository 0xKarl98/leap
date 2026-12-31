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
if prelude_error: print('error')
for i, word in enumerate(re.findall(r'^#synth (\\w+)', text, re.M)):
    print(f'{{sys.argv[-1]}}:{{i}}:0: {{word}}' if not {wrong} else 'WRONG')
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
            (root / 'leap/lean-meta/lean-toolchain').write_text('stock\n')
            (root / 'bin').mkdir()
            for name, w in (('lean', 'False'), ('leap', wrong)):
                (root / 'bin' / name).write_text(LEAN.format(wrong=w, prelude_error=prelude_error))
                (root / 'bin' / name).chmod(0o755)
            run = subprocess.run([sys.executable, '-B', str(here / 'run.py'), str(root / 'out'), '--seed', '1', '--files', '2', '--generator', 'instances'],
                                 env=os.environ | {'PATH': f'{root / "bin"}:{os.environ["PATH"]}'}, capture_output=True, text=True)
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

    def test_an_accepted_difference_is_none_and_hides_no_other(self) -> None:
        accepted = json.dumps([{'component': 'instance search', 'stock': '.*Hashable', 'leap': 'WRONG', 'reason': 'a test'}])
        self.assertEqual(self.run_with("word == 'Hashable'", accepted=accepted)[1], [])
        found = self.run_with("word in ('Hashable', 'BEq')", accepted=accepted)[1]
        self.assertEqual({d['declaration'].split('#synth ')[1].split()[0] for d in found}, {'BEq'})

    def test_a_prelude_that_stock_refuses_is_no_comparison(self) -> None:
        run, found = self.run_with('False', prelude_error=True)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn('stock prints for the prelude', run.stderr)


if __name__ == '__main__':
    unittest.main()
