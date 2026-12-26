"""python3 -m unittest test_licenses, in release/: licenses.py against a small graph of crates."""
from __future__ import annotations

import hashlib
import io
import os
from pathlib import Path
import tarfile
import tempfile
from typing import Any
import unittest

import licenses


def license_files(root: Path) -> None:
    """What `licenses.collect` leaves in the release ROOT, in small."""
    files = ["LICENSE", "NOTICE", "LICENSES", "third-party/README.md", "third-party/libuv/LICENSE", "third-party/rust/COPYRIGHT.html",
             "third-party/crates/im-15.1.0/LICENCE.md"]
    for f in files:
        (root / f).parent.mkdir(parents=True, exist_ok=True)
        (root / f).write_text(f"the text of {f}\n")
    (root / licenses.SUMS).write_text("".join(f"{hashlib.sha256((root / f).read_bytes()).hexdigest()}  {f}\n" for f in files))


class Licenses(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.t = Path(tmp.name)

    def package(self, name: str, license: str | None, *files: str, source: str | None = licenses.CRATES_IO) -> dict[str, Any]:
        d = self.t / "registry" / f"{name}-1.0.0"
        for f in ("Cargo.toml", "src/lib.rs", "src/license.rs", *files):
            (d / f).parent.mkdir(parents=True, exist_ok=True)
            (d / f).write_text(f"{name}: {f}")
        return {"id": name, "name": name, "version": "1.0.0", "license": license, "source": source, "manifest_path": str(d / "Cargo.toml")}

    def test_only_what_is_linked_from_elsewhere_counts(self) -> None:
        packages = [self.package(n, "MIT", source=None if n in ("leap", "rt") else licenses.CRATES_IO) for n in ("leap", "rt", "used", "deep", "builds", "tests", "both")]

        def dep(name: str, *kinds: str | None) -> dict[str, Any]:
            return {"pkg": name, "dep_kinds": [{"kind": k} for k in kinds]}
        deps = {"leap": [dep("rt", None), dep("builds", "build"), dep("tests", "dev"), dep("both", "build", None)], "rt": [dep("used", None)],
                "used": [dep("deep", None), dep("rt", "dev")], "builds": [dep("tests", None)]}
        graph = {"packages": packages, "resolve": {"root": "leap", "nodes": [{"id": p["id"], "deps": deps.get(p["id"], [])} for p in packages]}}
        self.assertEqual([p["name"] for p in licenses.linked(graph)], ["both", "deep", "used"])

    def test_a_crate_s_texts_are_its_own_and_those_of_the_code_it_brings(self) -> None:
        zstd = self.package("zstd-sys", "BSD-3-Clause", "LICENSE.BSD-3-Clause", "zstd/LICENSE", "zstd/COPYING")
        plain = self.package("im", "MPL-2.0+", "LICENCE.md", "NOTICE")
        rows = licenses.crates([plain, zstd], self.t / "crates")
        self.assertEqual(sorted(str(f.relative_to(self.t / "crates")) for f in (self.t / "crates").rglob("*") if f.is_file()),
                         ["im-1.0.0/LICENCE.md", "im-1.0.0/NOTICE", "zstd-sys-1.0.0/LICENSE.BSD-3-Clause", "zstd-sys-1.0.0/zstd/LICENSE"])
        self.assertEqual(rows.splitlines()[0], "| im | 1.0.0 | MPL-2.0+ | https://crates.io/crates/im/1.0.0 |")

    def test_a_crate_without_a_text_or_with_an_unread_license_stops_the_release(self) -> None:
        for package, why in ((self.package("bare", "MIT"), "no license text"), (self.package("copyleft", "GPL-3.0-only", "COPYING"), "GPL-3.0-only, is not among"),
                             (self.package("silent", None, "LICENSE"), "None, is not among"),
                             (self.package("fork", "MIT", "LICENSE", source="git+https://example.org/fork"), "not from crates.io")):
            with self.subTest(package["name"]), self.assertRaisesRegex(licenses.Refused, why):
                licenses.crates([package], self.t / "crates")

    def lacks(self, root: Path) -> list[str]:
        packed = io.BytesIO()
        with tarfile.open(fileobj=packed, mode="w") as tar:
            tar.add(root, "leap")
        packed.seek(0)
        with tarfile.open(fileobj=packed) as tar:
            return licenses.missing(tar, "leap")

    def test_an_archive_lacks_what_is_gone_changed_or_never_listed(self) -> None:
        root = self.t / "root"
        license_files(root)
        self.assertEqual(self.lacks(root), [])
        (root / "NOTICE").unlink()
        (root / "third-party/libuv/LICENSE").write_text("")
        self.assertEqual(self.lacks(root), ["NOTICE", "third-party/libuv/LICENSE"])
        license_files(root)
        sums = root / licenses.SUMS
        sums.write_text("".join(line for line in sums.read_text().splitlines(True) if "LICENSES" not in line and "/rust/" not in line))
        self.assertEqual(self.lacks(root), ["LICENSES", "third-party/rust/"])
        os.remove(sums)
        self.assertEqual(self.lacks(root), [licenses.SUMS])


if __name__ == "__main__":
    unittest.main()
