#!/usr/bin/env python3
"""release/licenses.py CHECKOUT STOCK ROOT TARGET: the license texts of all that the release ROOT ships, written into it. CHECKOUT is
leap's, STOCK the stock Lean toolchain the release takes files from, TARGET the Rust target it is built for.

LICENSE and NOTICE are leap's. LICENSES is stock Lean's: it has the texts of Lean, LLVM (libc++ too), CaDiCaL and leantar. third-party/ has
the others: crates/NAME-VERSION/ of each crate linked into the binaries, rust/ of Rust's standard library, tools and the LLVM they
use, libuv/ (release/third-party/libuv), leap-kernel/ with the kernel's own notice, and README.md, which says what is from where. third-party/SHA256SUMS lists every one of
these files by its path from ROOT, and `missing` says which of them an archive lacks.

A crate without a license text ends it, and so does one whose license is not in ACCEPTED: someone has to read that license
first."""
from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path
from typing import Any

# Licenses (Cargo.toml's `license`) under which a crate may be linked into a release: each lets leap's binaries have it with its text. The
# MPL's also wants its source to be found, which README.md says, and any change to the crate's files to be published.
ACCEPTED = {
    "MIT", "MIT OR Apache-2.0", "MIT/Apache-2.0", "Apache-2.0", "Apache-2.0 OR MIT", "Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT",
    "BSD-3-Clause", "BSD-3-Clause AND BSD-2-Clause", "CC0-1.0 OR Apache-2.0 OR Apache-2.0 WITH LLVM-exception",
    "CC0-1.0 OR MIT-0 OR Apache-2.0", "(MIT OR Apache-2.0) AND Unicode-3.0", "MPL-2.0+", "Unlicense OR MIT", "Zlib", "Zlib OR Apache-2.0 OR MIT",
}
TEXT = re.compile(r"(licen[cs]e|copying|copyright|notice|unlicense)", re.I)
# zstd is under the BSD license or the GPL: leap has it under the first, whose text is beside this one.
OTHER = {Path("zstd/COPYING")}
TOP = ("LICENSE", "NOTICE", "LICENSES", "third-party/README.md")
SUMS = "third-party/SHA256SUMS"
CRATES_IO = "registry+https://github.com/rust-lang/crates.io-index"
README = """# Third-party software in this release

leap itself is under `../LICENSE`, with `../NOTICE`, and its kernel's notice is `leap-kernel/NOTICE`. This directory and `../LICENSES` have the licenses of what else the release contains.

| What | Where it is used | License text |
|---|---|---|
| Lean's sources, `leantar`, CaDiCaL, LLVM's libc++ | `src/lean`, `bin/leantar`, `toolchain/bin/cadical`, `bin/leap-elab` | `../LICENSES` |
| libuv | `bin/leap-elab` | `libuv/` |
| Rust's standard library, and `opt`, `llc`, `rust-lld` and `libLLVM` as Rust ships them | the binaries in `bin/`, `sysroot/` | `rust/`, and LLVM's in `../LICENSES` |

These Rust crates are linked into the binaries, unmodified. Each one's text is in `crates/NAME-VERSION/`, and its source at the address given.

| Crate | Version | License | Source |
|---|---|---|---|
"""


class Refused(Exception):
    pass


def linked(metadata: dict[str, Any]) -> list[dict[str, Any]]:
    """The packages from elsewhere that the root package of METADATA (`cargo metadata`) is linked with: those its normal dependencies
    reach, and not what only builds or tests need."""
    nodes = {n["id"]: n for n in metadata["resolve"]["nodes"]}
    seen: set[str] = set()
    todo = [metadata["resolve"]["root"]]
    while todo:
        if (package := todo.pop()) not in seen:
            seen.add(package)
            todo += [d["pkg"] for d in nodes[package]["deps"] if any(k["kind"] is None for k in d["dep_kinds"])]
    return sorted((p for p in metadata["packages"] if p["id"] in seen and p["source"] is not None), key=lambda p: (p["name"], p["version"]))


def texts(crate: Path) -> list[Path]:
    """The license files of the CRATE's sources, of code it brings along too, by their paths in it."""
    return sorted(f for p in crate.rglob("*") if p.is_file() and TEXT.match(p.name) and p.suffix not in (".rs", ".c", ".h")
                  and (f := p.relative_to(crate)) not in OTHER)


def crates(packages: list[dict[str, Any]], to: Path) -> str:
    """The license texts of PACKAGES, copied to TO/NAME-VERSION, and their rows of README.md."""
    rows = []
    for p in packages:
        name = f"{p['name']} {p['version']}"
        if p["source"] != CRATES_IO:
            raise Refused(f"{name} is not from crates.io but {p['source']}")
        if p["license"] not in ACCEPTED:
            raise Refused(f"the license of {name}, {p['license']}, is not among those accepted: read it, then add it to ACCEPTED")
        source = Path(p["manifest_path"]).parent
        if not (found := texts(source)):
            raise Refused(f"{name} has no license text")
        for f in found:
            target = to / f"{p['name']}-{p['version']}" / f
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / f, target)
        rows.append(f"| {p['name']} | {p['version']} | {p['license']} | https://crates.io/crates/{p['name']}/{p['version']} |\n")
    return "".join(rows)


def collect(checkout: Path, stock: Path, root: Path, target: str) -> None:
    def rust(*cmd: str) -> str:  # the checkout's pinned toolchain applies in leap/
        return subprocess.run(cmd, cwd=checkout / "leap", stdout=subprocess.PIPE, text=True, check=True).stdout
    for f in ("LICENSE", "NOTICE"):
        shutil.copyfile(checkout / f, root / f)
    shutil.copyfile(stock / "LICENSES", root / "LICENSES")
    third = root / "third-party"
    shutil.copytree(checkout / "release/third-party", third)
    (third / "leap-kernel").mkdir()
    shutil.copyfile(checkout / "kernel/NOTICE", third / "leap-kernel/NOTICE")
    docs = Path(rust("rustc", "--print", "sysroot").strip()) / "share/doc/rust"
    (third / "rust").mkdir()
    for f in ("COPYRIGHT.html", "COPYRIGHT-library.html"):
        shutil.copyfile(docs / f, third / "rust" / f)
    shutil.copytree(docs / "licenses", third / "rust/licenses")
    packages = linked(json.loads(rust("cargo", "metadata", "--locked", "--format-version", "1", "--filter-platform", target)))
    (third / "README.md").write_text(README + crates(packages, third / "crates"))
    files = sorted(["LICENSE", "NOTICE", "LICENSES", *(str(p.relative_to(root)) for p in third.rglob("*") if p.is_file())])
    (root / SUMS).write_text("".join(f"{hashlib.sha256((root / f).read_bytes()).hexdigest()}  {f}\n" for f in files))


def missing(archive: tarfile.TarFile, name: str) -> list[str]:
    """The license files that the release directory NAME of ARCHIVE should have and lacks, or has with other bytes."""
    def digest(f: str) -> str | None:
        try:
            packed = archive.extractfile(f"{name}/{f}")
        except KeyError:
            return None
        return hashlib.sha256(packed.read()).hexdigest() if packed is not None else None
    if digest(SUMS) is None:
        return [SUMS]
    listing = archive.extractfile(f"{name}/{SUMS}")
    assert listing is not None
    sums = {f: d for d, f in (line.split("  ", 1) for line in listing.read().decode().splitlines())}
    parts = [part for part in ("third-party/libuv/", "third-party/rust/", "third-party/crates/") if not any(f.startswith(part) for f in sums)]
    return [f for f in TOP if f not in sums] + parts + [f for f, d in sums.items() if digest(f) != d]


def main(argv: list[str]) -> int:
    if len(argv) != 4:
        print((__doc__ or "").split("\n\n")[0], file=sys.stderr)
        return 2
    try:
        collect(Path(argv[0]), Path(argv[1]), Path(argv[2]), argv[3])
    except Refused as e:
        print(f"release/licenses.py: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
