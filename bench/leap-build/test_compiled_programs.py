"""Unit tests for bench/leap-build/compiled-programs.py."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location(
    "compiled_programs", Path(__file__).with_name("compiled-programs.py")
)
assert SPEC and SPEC.loader
MOD = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = MOD
SPEC.loader.exec_module(MOD)


def _res(
    rc: int | None = 0,
    stdout: bytes = b"ok\n",
    stderr: bytes = b"",
    timed_out: bool = False,
    elapsed_s: float = 0.01,
):
    return MOD.CmdResult(rc=rc, timed_out=timed_out, stdout=stdout, stderr=stderr, elapsed_s=elapsed_s)


EMPTY_DELTA = {"created": {}, "deleted": [], "modified": {}}


class CompiledProgramsTests(unittest.TestCase):
    def test_is_launcher_checks_trailer(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            launcher = p / "launcher"
            launcher.write_bytes(b"\x7fELF...payload" + b"LEAPEXE1")
            native = p / "native"
            native.write_bytes(b"\x7fELF...native-binary")
            short = p / "short"
            short.write_bytes(b"ELF")
            self.assertTrue(MOD.is_launcher(launcher))
            self.assertFalse(MOD.is_launcher(native))
            self.assertFalse(MOD.is_launcher(short))
            self.assertFalse(MOD.is_launcher(p / "missing"))

    def test_normalize_stdout_bytes_is_narrow_and_lossless(self) -> None:
        a = b"measurement: compress 0.123 s\nok\n"
        b = b"measurement: compress 0.456 s\nok\n"
        na, ca = MOD.normalize_stdout_bytes(a, allow_measurement_lines=True)
        nb, cb = MOD.normalize_stdout_bytes(b, allow_measurement_lines=True)
        self.assertEqual(na, nb)
        self.assertEqual((ca, cb), (1, 1))
        # Disabled by default: numbers stay verbatim.
        self.assertNotEqual(
            MOD.normalize_stdout_bytes(a, allow_measurement_lines=False)[0],
            MOD.normalize_stdout_bytes(b, allow_measurement_lines=False)[0],
        )
        # Invalid UTF-8 bytes are compared raw and never collapsed to U+FFFD.
        self.assertNotEqual(
            MOD.normalize_stdout_bytes(b"\x80\n", allow_measurement_lines=True)[0],
            MOD.normalize_stdout_bytes(b"\x81\n", allow_measurement_lines=True)[0],
        )
        # Non-numeric measurement lines are not silently masked.
        self.assertNotEqual(
            MOD.normalize_stdout_bytes(b"measurement: x foo\n", allow_measurement_lines=True)[0],
            MOD.normalize_stdout_bytes(b"measurement: x bar\n", allow_measurement_lines=True)[0],
        )

    def test_check_exit_rejects_timeouts_and_different_failures(self) -> None:
        # Two timeouts never match.
        ok, reason = MOD.check_exit(_res(rc=None, timed_out=True), _res(rc=None, timed_out=True), "0")
        self.assertFalse(ok)
        self.assertEqual(reason, "both_timed_out")
        ok, reason = MOD.check_exit(_res(rc=None, timed_out=True), _res(rc=None, timed_out=True), "nonzero")
        self.assertFalse(ok)
        self.assertEqual(reason, "both_timed_out")

        # Two different nonzero exits never match.
        ok, reason = MOD.check_exit(_res(rc=1), _res(rc=2), "nonzero")
        self.assertFalse(ok)
        self.assertIn("exit_mismatch", reason)
        ok, reason = MOD.check_exit(_res(rc=1), _res(rc=-11), "nonzero")
        self.assertFalse(ok)
        self.assertIn("exit_mismatch", reason)

        # Identical nonzero exit matches when expected_exit == "nonzero", fails when "0".
        self.assertEqual(MOD.check_exit(_res(rc=1), _res(rc=1), "nonzero"), (True, None))
        ok, reason = MOD.check_exit(_res(rc=1), _res(rc=1), "0")
        self.assertFalse(ok)
        self.assertIn("unexpected_nonzero_exit", reason)

        # Specific expected integer exit code.
        self.assertEqual(MOD.check_exit(_res(rc=2), _res(rc=2), "2"), (True, None))
        self.assertFalse(MOD.check_exit(_res(rc=1), _res(rc=1), "2")[0])

    def test_evaluate_rounds_checks_every_round_stderr_and_files(self) -> None:
        # Mismatch on round 0 caught even if round 1 matches.
        res = MOD.evaluate_rounds(
            [(_res(stdout=b"a\n"), EMPTY_DELTA, EMPTY_DELTA), (_res(stdout=b"b\n"), EMPTY_DELTA, EMPTY_DELTA)],
            [(_res(stdout=b"x\n"), EMPTY_DELTA, EMPTY_DELTA), (_res(stdout=b"b\n"), EMPTY_DELTA, EMPTY_DELTA)],
            expected_exit="0",
            allow_measurement_lines=False,
            check_file_effects=True,
        )
        self.assertFalse(res["stdout_match"])
        self.assertFalse(res["deterministic"])
        self.assertFalse(res["output_match"])

        # Stderr mismatch caught (raw bytes, never discarded).
        res_err = MOD.evaluate_rounds(
            [(_res(stderr=b"warn A\n"), EMPTY_DELTA, EMPTY_DELTA)],
            [(_res(stderr=b"warn B\n"), EMPTY_DELTA, EMPTY_DELTA)],
            expected_exit="0",
            allow_measurement_lines=False,
            check_file_effects=True,
        )
        self.assertTrue(res_err["stdout_match"])
        self.assertFalse(res_err["stderr_match"])
        self.assertFalse(res_err["output_match"])

        # File-effect mismatch caught; identical deterministic file write across 2 rounds passes.
        delta_a = {"created": {"out.bin": ["file", "aaa"]}, "deleted": [], "modified": {}}
        delta_b = {"created": {"out.bin": ["file", "bbb"]}, "deleted": [], "modified": {}}
        res_files = MOD.evaluate_rounds(
            [(_res(), delta_a, delta_a)],
            [(_res(), delta_b, delta_b)],
            expected_exit="0",
            allow_measurement_lines=False,
            check_file_effects=True,
        )
        self.assertFalse(res_files["files_match"])
        self.assertFalse(res_files["output_match"])

        res_det_file = MOD.evaluate_rounds(
            [(_res(), delta_a, delta_a), (_res(), EMPTY_DELTA, delta_a)],
            [(_res(), delta_a, delta_a), (_res(), EMPTY_DELTA, delta_a)],
            expected_exit="0",
            allow_measurement_lines=False,
            check_file_effects=True,
        )
        self.assertTrue(res_det_file["files_match"])
        self.assertTrue(res_det_file["deterministic"])
        self.assertTrue(res_det_file["output_match"])

    def test_eval_lake_exe_end_to_end_strict_checks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            proj = root / "proj"
            proj.mkdir()
            home = root / "home"
            home.mkdir()
            elan = root / "elan"
            (elan / "bin").mkdir(parents=True)
            work = root / "work"
            work.mkdir()

            def make_builder(name: str, exe_body: str) -> Path:
                p = root / name
                p.write_text(
                    "#!/bin/sh\n"
                    "mkdir -p .lake/build/bin\n"
                    "cat <<'EOF' > .lake/build/bin/demo\n"
                    f"{exe_body}\n"
                    "EOF\n"
                    "chmod +x .lake/build/bin/demo\n"
                )
                p.chmod(0o755)
                return p

            # 1. Exact match across 2 rounds including file write + passing oracle.
            same_exe = "#!/bin/sh\nprintf 'hello\\n'\nprintf 'diag\\n' >&2\nprintf 'data' > artifact.txt\n"
            b_stock = make_builder("stock_ok", same_exe)
            b_leap = make_builder("leap_ok", same_exe)
            r = MOD.eval_lake_exe(
                name="ok",
                src_dir=proj,
                exe_name="demo",
                args=[],
                run_env={},
                expected_exit="0",
                stock_lake=b_stock,
                leap_bin=b_leap,
                stock_home=home,
                leap_home=home,
                elan_home=elan,
                work_root=work,
                toolchain="leanprover/lean4:v4.37.0",
                timeout=10,
                rounds=2,
                oracle_cmd=["python3", "-c", "import sys; from pathlib import Path; sys.exit(0 if Path(sys.argv[1]).read_bytes()==b'hello\\n' else 1)", "{stdout}"],
            )
            self.assertTrue(MOD.row_passed(r, require_native=True))

            # 2. Both time out -> must FAIL, never match.
            hang_exe = "#!/bin/sh\nsleep 5\n"
            r_to = MOD.eval_lake_exe(
                name="to",
                src_dir=proj,
                exe_name="demo",
                args=[],
                run_env={},
                expected_exit="nonzero",
                stock_lake=make_builder("stock_to", hang_exe),
                leap_bin=make_builder("leap_to", hang_exe),
                stock_home=home,
                leap_home=home,
                elan_home=elan,
                work_root=work,
                toolchain="leanprover/lean4:v4.37.0",
                timeout=1,
                rounds=1,
            )
            self.assertTrue(r_to["stock_timed_out"])
            self.assertTrue(r_to["leap_timed_out"])
            self.assertFalse(r_to["exit_match"])
            self.assertFalse(MOD.row_passed(r_to, require_native=True))

            # 3. Oracle failure fails the row even when stock and leap agree.
            r_orc = MOD.eval_lake_exe(
                name="orc_fail",
                src_dir=proj,
                exe_name="demo",
                args=[],
                run_env={},
                expected_exit="0",
                stock_lake=b_stock,
                leap_bin=b_leap,
                stock_home=home,
                leap_home=home,
                elan_home=elan,
                work_root=work,
                toolchain="leanprover/lean4:v4.37.0",
                timeout=10,
                rounds=1,
                oracle_cmd=["python3", "-c", "import sys; sys.exit(1)"],
            )
            self.assertFalse(r_orc["oracle_match"])
            self.assertFalse(MOD.row_passed(r_orc, require_native=True))

    def test_snapshot_and_diff_tree(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / ".lake").mkdir()
            (root / ".lake" / "ignored").write_bytes(b"1")
            (root / "keep.txt").write_bytes(b"v1")
            (root / "del.txt").write_bytes(b"bye")
            before = MOD.snapshot_tree(root)
            (root / ".lake" / "ignored").write_bytes(b"2")
            (root / "keep.txt").write_bytes(b"v2")
            (root / "del.txt").unlink()
            (root / "new.bin").write_bytes(b"\x00\xff")
            delta = MOD.diff_snapshots(before, MOD.snapshot_tree(root))
            self.assertEqual(delta["deleted"], ["del.txt"])
            self.assertEqual(list(delta["created"].keys()), ["new.bin"])
            self.assertEqual(list(delta["modified"].keys()), ["keep.txt"])

    def test_extract_fallback_reason(self) -> None:
        log = "warning: Main: using the launcher because Lean.Environment: l_Lean_importModules may load modules at run time\n"
        self.assertEqual(
            MOD.extract_fallback_reason(log),
            "Lean.Environment: l_Lean_importModules may load modules at run time",
        )
        self.assertIsNone(MOD.extract_fallback_reason("✔ Built hello\n"))

    def test_parse_init_sh_and_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            init = Path(tmp) / "foo.lean.init.sh"
            init.write_text('TEST_ARGS=("a" "b c")\nTEST_EXIT=nonzero\nexport LEAN_STACK_SIZE_KB=8192\n')
            meta = MOD.parse_init_sh(init)
            self.assertEqual(meta["args"], ["a", "b c"])
            self.assertEqual(meta["exit"], "nonzero")
            self.assertEqual(meta["env"].get("LEAN_STACK_SIZE_KB"), "8192")
            self.assertNotIn("parse_err", meta)

            bad = Path(tmp) / "bad.lean.init.sh"
            bad.write_text("exit 7\n")
            bad_meta = MOD.parse_init_sh(bad)
            self.assertIn("parse_err", bad_meta)

    def test_project_manifest_and_summary_accounting(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            manifest = root / "targets.toml"
            manifest.write_text(
                '[[program]]\nname = "tool-a"\nproject = "proj"\nexe = "toolA"\nargs = ["--check", "{project}/in.txt"]\n'
            )
            entries = MOD.load_project_manifest(manifest)
            self.assertEqual(len(entries), 1)
            self.assertEqual(entries[0]["project"], (root / "proj").resolve())
            self.assertFalse(entries[0]["allow_measurement_lines"])
            self.assertTrue(entries[0]["check_file_effects"])

            ok = {
                "name": "a",
                "stock_build_rc": 0,
                "leap_build_rc": 0,
                "stock_exists": True,
                "leap_exists": True,
                "leap_native": True,
                "exit_match": True,
                "stdout_match": True,
                "stderr_match": True,
                "files_match": True,
                "deterministic": True,
                "oracle_match": True,
            }
            launcher = {**ok, "name": "b", "leap_native": False, "fallback_reason": "MetaLoader"}
            skipped = {"name": "c", "skipped": "no_compile"}
            parse_fail = {"name": "d", "parse_err": "syntax error"}
            summary = MOD.summarize_rows([ok, launcher, skipped, parse_fail], require_native=True)
            self.assertEqual(summary["native"], 1)
            self.assertEqual(summary["matched"], 2)
            self.assertEqual(summary["skipped"], 1)
            self.assertEqual(summary["skipped_by_reason"], {"no_compile": ["c"]})
            self.assertEqual(summary["launchers"], 1)
            self.assertEqual(summary["launchers_by_reason"], {"MetaLoader": ["b"]})
            self.assertEqual(summary["failed"], ["b", "d"])


if __name__ == "__main__":
    unittest.main()
