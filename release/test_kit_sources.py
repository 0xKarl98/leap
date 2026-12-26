"""python3 -m unittest test_kit_sources, in release/: kit_sources.py with tables of its own, and the checkout's tables."""
from __future__ import annotations

import hashlib
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest import mock

import kit_sources
from test_licenses import pack_kit


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class KitSources(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.t = Path(tmp.name)

    def tables(self, **files: str) -> None:
        d = self.t / "tables"
        d.mkdir()
        for name, text in {"README": "Sources.\n", **files}.items():
            (d / f"{name}.{'md' if name == 'README' else 'tsv'}").write_text(text)
        patched = mock.patch.object(kit_sources, "TABLES", d)
        patched.start()
        self.addCleanup(patched.stop)

    def test_only_a_kit_with_the_libraries_of_the_table_has_its_source(self) -> None:
        gnu = {"lib/crt1.o": b"crt1", "lib/glibc/libc.so": b"libc", "lib/libgmp.a": b"gmp", "lib/libgcc_s.so.1": b"gcc"}
        self.tables(libraries="# columns\n" + "".join(f"{digest(data)}\tlinux-x86_64\t{f}\n" for f, data in gnu.items()) + f"{digest(b'arm')}\tlinux-aarch64\tlib/libgmp.a\n")
        kit, packed = self.t / "kit", self.t / "kit.tar.zst"

        def wrong() -> list[str]:
            pack_kit(kit, packed)
            return kit_sources.wrong(packed, "linux-x86_64")
        for f, data in {**gnu, "lib/libLLVM.so": b"any", "lib/clang/19/lib/clang_rt.crtbegin.o": b"LLVM's"}.items():
            (kit / f).parent.mkdir(parents=True, exist_ok=True)
            (kit / f).write_bytes(data)
        (kit / "lib/libgcc_s.so").symlink_to("libgcc_s.so.1")
        self.assertEqual(wrong(), [])
        self.assertEqual(kit_sources.wrong(packed, "linux-aarch64"), sorted(gnu))
        for f in ("lib/libatomic.so.1", "lib/libgcc.a", "lib/glibc/libnew.so", "lib/crtbeginS.o"):  # one more
            (kit / f).write_bytes(b"new")
            self.assertEqual(wrong(), [f])
            (kit / f).unlink()
        (kit / "lib/libgmp.a").write_bytes(b"another gmp")
        self.assertEqual(wrong(), ["lib/libgmp.a"])
        (kit / "lib/libgmp.a").unlink()
        self.assertEqual(wrong(), ["lib/libgmp.a"])

    def test_the_archive_has_the_originals_and_is_the_same_each_time(self) -> None:
        there = self.t / "there"
        there.write_bytes(b"an original")
        self.tables(libraries="", sources="")
        source = kit_sources.Source(digest(b"an original"), "all", "gmp/gmp.tar", there.as_uri())
        made = []
        for store in ("one", "one", "two"):
            to = self.t / "sources-1.tar"
            kit_sources.pack([source], self.t / store, to, 1797989055)
            made.append(to.read_bytes())
        self.assertEqual(len(set(made)), 1)
        with tarfile.open(self.t / "sources-1.tar") as archive:
            self.assertEqual(archive.getnames(), [f"sources-1/{f}" for f in ("README.md", "gmp/gmp.tar", "libraries.tsv", "sources.tsv")])
            packed = archive.extractfile("sources-1/gmp/gmp.tar")
            assert packed is not None
            self.assertEqual(packed.read(), b"an original")
        there.unlink()
        kit_sources.fetch(source, self.t / "one")  # kept, not fetched again
        there.write_bytes(b"something else")
        with self.assertRaisesRegex(kit_sources.Refused, "other bytes"):
            kit_sources.fetch(source, self.t / "three")
        self.assertFalse((self.t / "three" / source.sha256).exists())

    def test_the_checkout_has_the_sources_of_each_lean_version_it_builds(self) -> None:
        patches = [row.split("\t")[0] for row in (kit_sources.TABLES.parents[1] / "leap/lean-meta/lean-patches.tsv").read_text().splitlines() if not row.startswith("#")]
        for platform in ("linux-x86_64", "linux-aarch64"):
            places = [s.place for s in kit_sources.rows(platform, patches)]
            self.assertEqual(len(places), len(set(places)))
            self.assertEqual(sorted(p.split("-")[0] for p in places if p.endswith((".xz", ".bz2"))), ["gcc", "glibc", "gmp", "nixpkgs"])
            self.assertEqual(sum(of == platform for _, of, _ in kit_sources.table("libraries.tsv")), 19)
        for row in kit_sources.table("sources.tsv"):
            self.assertRegex("\t".join(row), r"^[0-9a-f]{64}\t(all|linux-\w+|[0-9.]+(-rc[0-9]+)?)\t[^/\t][^\t]*\thttps://[^\t]+$")
        with self.assertRaisesRegex(kit_sources.Refused, "lacks lean-4.99.0/flake.nix"):
            kit_sources.rows("linux-x86_64", ["4.99.0"])


if __name__ == "__main__":
    unittest.main()
