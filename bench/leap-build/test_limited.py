"""limited.py: a command's own exit status, and what it says of one that takes too long."""
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

LIMITED = Path(__file__).with_name('limited.py')


def run(seconds, *command):
    return subprocess.run([sys.executable, '-B', LIMITED, str(seconds), *command], capture_output=True, text=True, timeout=60)


class Limited(unittest.TestCase):
    def test_a_command_in_time_is_as_without_it(self):
        out = run(30, 'sh', '-c', 'echo out; echo err >&2; exit 7')
        self.assertEqual((out.returncode, out.stdout, out.stderr), (7, 'out\n', 'err\n'))
        self.assertEqual(run(30, 'sh', '-c', 'kill -9 $$').returncode, 137)

    def test_a_command_that_waits_is_told_of_and_ended_with_all_it_started(self):
        # A process that waits for a lock another one holds, whose parent has ended.
        code = '''
import fcntl, os, sys, time
a, b = open(sys.argv[1], 'w'), open(sys.argv[1], 'w')
fcntl.flock(a, fcntl.LOCK_EX)
if os.fork() == 0:
    if os.fork() == 0:
        a.close(); print(os.getpid(), flush=True); fcntl.flock(b, fcntl.LOCK_EX)
    os._exit(0)
b.close(); time.sleep(50)
'''
        with tempfile.TemporaryDirectory() as d:
            lock = f'{d}/the.lock'
            begun = time.monotonic()
            out = run(1.5, sys.executable, '-c', code, lock)
            self.assertLess(time.monotonic() - begun, 40)
        self.assertEqual(out.returncode, 124)
        waiter = out.stdout.strip()
        self.assertIn('not done after 1.5 s', out.stderr)
        self.assertIn(f'process {waiter}, child of ', out.stderr)
        self.assertRegex(out.stderr, r'LOCK .*FLOCK')
        self.assertRegex(out.stderr, r'-> FLOCK .* ' + waiter)
        self.assertNotIn('no stacks', out.stderr)
        self.assertFalse(Path(f'/proc/{waiter}').exists())


if __name__ == '__main__':
    unittest.main()
