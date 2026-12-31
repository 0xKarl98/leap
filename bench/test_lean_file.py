"""lean-file.py: what each run finds, with a `lean` stood in."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name('lean-file.py')
LEAN = '''#!/bin/sh
echo "$HOME $(ls "$HOME/.cache/leap/toolchains") $(cat lean-toolchain) $(cat "$1" | cksum | cut -d' ' -f1) $(ls "$HOME" | wc -l)" >> "$(dirname "$0")/runs"
touch "$HOME/used"
[ ! -e "$(dirname "$0")/fails" ]
'''


class LeanFile(unittest.TestCase):
    def measured(self, home, arm, fails=False):
        """What lean-file.py says of ARM in HOME, its status, and the runs: (home, its toolchains, the version, the file's sum, how much was in the home)."""
        with tempfile.TemporaryDirectory() as tmp:
            at = Path(tmp)
            (at / 'code/leap-scratch/ml-check').mkdir(parents=True)
            (at / 'code/leap-scratch/ml-check/lean-toolchain').write_text('leanprover/lean4:v4.99.0\n')
            lean = at / ('.elan/bin/lean' if arm == 'stock' else 'release/bin/lean')
            lean.parent.mkdir(parents=True)
            lean.write_text(LEAN)
            lean.chmod(0o755)
            if fails:
                (lean.parent / 'fails').touch()
            r = subprocess.run([sys.executable, '-B', SCRIPT, arm if arm == 'stock' else at / 'release', home, at / 'out.json'], env={**os.environ, 'HOME': tmp},
                               capture_output=True, text=True)
            return r.returncode, json.loads((at / 'out.json').read_text()) if r.returncode == 0 else r.stderr, [l.split(' ') for l in (lean.parent / 'runs').read_text().splitlines()]

    def test_every_run_has_a_changed_file_and_the_home_asked_for(self):
        for arm, toolchains in (('stock', ''), ('release', 'leanprover--lean4---v4.99.0')):
            for home in ('filled', 'new'):
                status, out, runs = self.measured(home, arm)
                self.assertEqual((status, len(out['rounds']), len(runs)), (0, 9, 30))
                self.assertEqual(sorted(out['rounds'])[4], out['wallSeconds'])
                self.assertEqual(len({sum_ for *_, sum_, _ in runs}), 30)
                self.assertEqual({(t, v) for _, t, v, _, _ in runs}, {(toolchains, 'leanprover/lean4:v4.99.0')})
                self.assertEqual((len({at for at, *_ in runs}), sum(used == '0' for *_, used in runs)), (1, 1) if home == 'filled' else (30, 30))

    def test_a_run_that_fails_ends_it(self):
        status, said, runs = self.measured('filled', 'stock', fails=True)
        self.assertEqual((status, len(runs)), (1, 1))
        self.assertIn('exited 1', said)


if __name__ == '__main__':
    unittest.main()
