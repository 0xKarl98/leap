#!/usr/bin/env python3
"""changelog.py TAG=COMMIT...: makes the CHANGELOG section of a leap version, whose release for each Lean version is TAG, built from COMMIT.

Between releases, each change has its entries in a file of its own, `changelog.d/TOPIC.md` (CONTRIBUTING.md). This joins the files that the
COMMITs have, in the order of their names, into one section of this checkout's CHANGELOG.md, below "Unreleased", and deletes them here. An
entry of which only some COMMITs have the file starts with `**4.37 only**`, for the Lean version of its TAG, unless it says so itself. A file
that no COMMIT has is of a later change and stays for the next release.

Entries that stand under "Unreleased" in CHANGELOG.md itself come first in the section when a COMMIT has them there too. The others stay.

With the same arguments every branch gets the same section, so that merging one into the other has nothing to decide."""
from __future__ import annotations

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
FILES = "changelog.d"
UNRELEASED = "## Unreleased"


class Refused(Exception):
    """Why there is no section."""


def git(root: Path, *args: str) -> str:
    done = subprocess.run(["git", "-C", str(root), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if done.returncode:
        raise Refused(f"git {' '.join(args)}: {done.stderr.strip()}")
    return done.stdout


def entries(name: str, text: str) -> list[str]:
    """The entries of a file: each a line that starts with `- `, with the indented lines below it."""
    found: list[str] = []
    for line in text.splitlines():
        if line.startswith("- ") and line[2:].strip():
            found.append(line.rstrip())
        elif line.startswith("  ") and line.strip() and found:
            found[-1] += "\n" + line.rstrip()
        elif line.strip():
            raise Refused(f"{name}: not an entry, which is one line that starts with `- `, or a part of one, which is indented: {line[:80]!r}")
    if not found:
        raise Refused(f"{name}: no entry")
    return found


def files(root: Path, commit: str) -> dict[str, str]:
    """The files of entries that `commit` has, by name."""
    names = git(root, "ls-tree", "-z", "--name-only", commit, f"{FILES}/").split("\0")[:-1]
    if odd := [name for name in names if not name.endswith(".md")]:
        raise Refused(f"{commit}: not a file of entries: {', '.join(odd)}")
    return {name: git(root, "show", f"{commit}:{name}") for name in names}


def unreleased(text: str) -> tuple[str, list[str], str]:
    """A changelog before the entries under "Unreleased", these, and what follows."""
    found = re.fullmatch(rf"(.*?^{UNRELEASED}\n)(.*?)(^## .*|\Z)", text, re.M | re.S)
    if not found:
        raise Refused(f"CHANGELOG.md has no heading `{UNRELEASED}`")
    before, inside, after = found.groups()
    return before, entries("CHANGELOG.md", inside) if inside.strip() else [], after


def only(entry: str, tags: list[str]) -> str:
    """`entry` as one of the releases `tags` alone."""
    if re.match(r"- \*\*[0-9.]+ only\*\*", entry):
        return entry
    versions = " and ".join(tag.rsplit("-", 1)[0] for tag in tags)
    return f"- **{versions} only**: {entry[2:]}"


def section(root: Path, releases: dict[str, str]) -> None:
    """Make the section of `releases`, each tag's commit."""
    path = root / "CHANGELOG.md"
    before, here, after = unreleased(path.read_text())
    for tag in releases:
        if re.search(rf"^## (?:[^\n]*, )?{re.escape(tag)}(?:,|$)", after, re.M):
            raise Refused(f"CHANGELOG.md has a section {tag} already")
    listed = {tag: unreleased(git(root, "show", f"{commit}:CHANGELOG.md"))[1] for tag, commit in releases.items()}
    released = [entry for entry in here if any(entry in there for there in listed.values())]
    had = {tag: files(root, commit) for tag, commit in releases.items()}
    for name in sorted(set().union(*had.values())):
        tags = [tag for tag in releases if name in had[tag]]
        made = entries(name, had[tags[0]][name])
        released += made if len(tags) == len(releases) else [only(entry, tags) for entry in made]
    if not released:
        raise Refused("no entry")
    later = [entry for entry in here if entry not in released]
    text = "".join(f"{part}\n\n" for part in ["\n".join(later), f"## {', '.join(releases)}", "\n".join(released)] if part)
    path.write_text(f"{before}\n{text}{after}".rstrip("\n") + "\n")
    for name in set().union(*had.values()):
        (root / name).unlink(missing_ok=True)


def main(args: list[str]) -> int:
    releases = dict(arg.split("=", 1) for arg in args if re.fullmatch(r"[0-9]+\.[0-9]+-[0-9]+\.[0-9]+=[^=]+", arg))
    if not args or len(releases) != len(args):
        print("usage: changelog.py TAG=COMMIT..., such as 4.37-0.19=main 4.36-0.19=lean-4.36", file=sys.stderr)
        return 2
    try:
        section(ROOT, releases)
    except Refused as why:
        print(f"changelog.py: {why}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
