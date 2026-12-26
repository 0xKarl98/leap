#!/usr/bin/env python3
"""The source code of the GNU libraries in the kits of native executables, which their licenses want offered beside them: publish.py puts
an archive of it into each release that has kits, one for each platform.

kit-sources/libraries.tsv has the GNU files of a kit by SHA-256, and kit-sources/sources.tsv their source: public originals, by address and
SHA-256. A kit with any other GNU file is refused (`wrong`), and so is a Lean version without its recipes (`rows`): find the source of what
stock Lean has then, and add it to both."""
from __future__ import annotations

import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from typing import NamedTuple
import urllib.request

TABLES = Path(__file__).resolve().parent / "kit-sources"
GNU = re.compile(r"lib/(glibc/.*|[^/]*crt[^/]*|lib(gmp|gcc|atomic)[^/]*)")
RECIPES = ("flake.nix", "flake.lock", "script/prepare-llvm-linux.sh")


class Refused(Exception):
    pass


class Source(NamedTuple):
    sha256: str
    use: str  # `all`, a platform or a Lean version
    place: str
    address: str


def table(name: str) -> list[list[str]]:
    return [line.split("\t") for line in (TABLES / name).read_text().splitlines() if not line.startswith("#")]


def rows(platform: str, patches: list[str]) -> list[Source]:
    """The files of the archive for the kits of PLATFORM and of the Lean versions PATCHES."""
    found = [s for s in (Source(*row) for row in table("sources.tsv")) if s.use in ("all", platform, *patches)]
    places = {s.place for s in found}
    if lacks := [f"lean-{patch}/{f}" for patch in patches for f in RECIPES if f"lean-{patch}/{f}" not in places]:
        raise Refused(f"release/kit-sources/sources.tsv lacks {', '.join(lacks)}")
    if not any(s.use == platform for s in found):
        raise Refused(f"release/kit-sources/sources.tsv has no sources for {platform}")
    return found


def wrong(kit: Path, platform: str) -> list[str]:
    """The GNU files of the archive KIT that are not those whose source we have, and those it lacks."""
    known = {place: digest for digest, of, place in table("libraries.tsv") if of == platform}
    found: dict[str, str] = {}
    with subprocess.Popen(["zstd", "-dcq", str(kit)], stdout=subprocess.PIPE) as unpacked:
        assert unpacked.stdout is not None
        with tarfile.open(fileobj=unpacked.stdout, mode="r|") as archive:
            for member in archive:
                place = member.name.removeprefix("kit/")
                if GNU.fullmatch(place) and not member.isdir() and not member.issym():
                    packed = archive.extractfile(member) if member.isfile() else None
                    found[place] = hashlib.sha256(packed.read()).hexdigest() if packed is not None and place not in found else ""
        unpacked.stdout.read()
    return sorted(f for f in found.keys() | known.keys() if found.get(f) != known.get(f))


def fetch(source: Source, store: Path) -> Path:
    """SOURCE's file, kept in the directory STORE under its SHA-256."""
    if (kept := store / source.sha256).exists():
        return kept
    store.mkdir(parents=True, exist_ok=True)
    part = store / f"{source.sha256}.part"
    with urllib.request.urlopen(source.address, timeout=60) as remote, part.open("wb") as local:
        shutil.copyfileobj(remote, local)
    with part.open("rb") as f:
        if (digest := hashlib.file_digest(f, "sha256").hexdigest()) != source.sha256:
            raise Refused(f"{source.address} has other bytes ({digest}) than release/kit-sources/sources.tsv says")
    return part.rename(kept)


def pack(sources: list[Source], store: Path, to: Path, epoch: int) -> None:
    """The archive TO of SOURCES, with the README.md and the tables, all under its own name and of the time EPOCH: the same bytes each time."""
    files = {name: TABLES / name for name in ("README.md", "sources.tsv", "libraries.tsv")} | {s.place: fetch(s, store) for s in sources}
    with tarfile.open(to, "w", format=tarfile.USTAR_FORMAT) as archive:
        for place, path in sorted(files.items()):
            member = tarfile.TarInfo(f"{to.name.removesuffix('.tar')}/{place}")
            member.size, member.mtime = path.stat().st_size, epoch
            with path.open("rb") as f:
                archive.addfile(member, f)
