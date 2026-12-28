#!/usr/bin/env bash
# `leap env lean --run` over modules that are built and that the workspace's set has lost, as a module below them has another build: the script
# runs over the very builds that they were, where the cache has them over the present ones, and elaborates none of them. Else it is refused with
# an error that says so and names `leap build`.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=${LEAP:-$repo/leap/target/release/leap-elab}
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} HOME=$work/home LEAN_ELAN
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")"
ln -s "$scratch/deps/leap/$name" "$base"
python3 -B - "$leap" "$work" "$here/root/lean-toolchain" "$ELAN_HOME/toolchains/$LEAN_ELAN/bin/lake" <<'PY'
import os, subprocess, sys
from pathlib import Path

leap, work, toolchain, lake = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]).read_text(), sys.argv[4]
(work / "leap").symlink_to(leap)
bad = []

def project(name, system):
    """A library in three files, each over the one before, with the module system or without, and a script over the last."""
    at = work / name; (at / "Top").mkdir(parents=True)
    pre, public = ("module\n", "public ") if system else ("", "")
    (at / "lean-toolchain").write_text(toolchain)
    (at / "lakefile.toml").write_text('name = "top"\ndefaultTargets = ["Top"]\n[[lean_lib]]\nname = "Top"\n')
    (at / "Top/Low.lean").write_text(f"{pre}{public}theorem low (n : Nat) : 0 + n = n := by simp\n{public}def one : Nat := 1\n")
    (at / "Top/Mid.lean").write_text(f"{pre}{public}import Top.Low\n{public}theorem mid (n : Nat) : 0 + n = n := low n\n{public}def two : Nat := one + 1\n")
    (at / "Top.lean").write_text(f"{pre}{public}import Top.Mid\n{public}def three : Nat := two + 1\n")
    (at / "S.lean").write_text('import Top\ndef main (args : List String) : IO Unit := IO.println s!"ran {three} {args}"\n')
    return at

def run(at, *args):
    r = subprocess.run([work / "leap", *args], cwd=at, capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr

def expect(what, at, code=0, out="ran 3 [a]\n", parts=()):
    got = run(at, "env", "lean", "--run", "S.lean", "a")
    if got[0] != code or (out is not None and got[1:] != (out, "")) or not all(p in got[1] + got[2] for p in parts): bad.append(f"{what}: {got}")

def build(at, *targets):
    code, out, err = run(at, "build", *targets)
    assert code == 0, (at.name, targets, out + err)

def edit(file, text): file.write_text(file.read_text() + text)

REPLACED = "leap's build of {} is over a build that leap has replaced since"
def refused(what, at, module): expect(what, at, 1, None, [REPLACED.format(module), "`leap build`"])

for system in (False, True):
    kind = "with modules" if system else "without modules"
    public = "public " if system else ""
    at = project("m" if system else "f", system); low, mid = at / "Top/Low.lean", at / "Top/Mid.lean"
    # What an import does when it is elaborated is not done again for a script.
    if not system: mid.write_text("import Lean\n" + mid.read_text() + 'run_cmd IO.FS.withFile "journal" .append (·.putStrLn "again")\n')
    journal = lambda: (at / "journal").read_text() if not system else ""
    build(at); expect(f"{kind}, as built", at)
    # Another build below them, by which they could be others: the builds over it are not there.
    first = low.read_text(); edit(low, f"{public}theorem more : 1 = 1 := rfl\n"); build(at, "Top.Low"); before = journal()
    refused(f"{kind}, the lowest alone is built again", at, "Top.Mid")
    if journal() != before: bad.append(f"{kind}: the script elaborated an import")
    # The one that they were built over: they are what they were.
    second = low.read_text(); low.write_text(first); build(at, "Top.Low"); expect(f"{kind}, the lowest as it was", at)
    low.write_text(second); build(at); expect(f"{kind}, all is built again", at)
    if system:
        # What an importer doesn't see.
        for n in range(2): edit(low, f"\n\ntheorem hidden{n} : 2 = 2 := rfl\n"); build(at, *(("Top.Low",) if n else ())); expect(f"{kind}, after an edit that importers don't see ({n})", at)
        expect(f"{kind}, once more", at)
        build(at); expect(f"{kind}, after another build", at)
        old = mid.read_text(); edit(mid, "public theorem changed : 1 = 1 := rfl\n"); expect(f"{kind}, a changed import that the set has", at)
        edit(low, "\ntheorem hidden2 : 2 = 2 := rfl\n"); build(at, "Top.Low"); refused(f"{kind}, a changed import that it has lost", at, "Top.Mid")
        mid.write_text(old); expect(f"{kind}, the import as it was", at)
    # One that was never built is Lean's error.
    (at / "T.lean").write_text("import Top.New\ndef main : IO Unit := pure ()\n"); (at / "Top/New.lean").write_text("module\n" if system else "")
    code, out, err = run(at, "env", "lean", "--run", "T.lean")
    if code != 1 or "Top/New.olean" not in out + err: bad.append(f"{kind}, an import that was never built: {code} {out + err}")

# Lake's older build of an import has other imports than leap's, which counts: one of them is gone by now.
at = project("stock", True); top = (at / "Top.lean").read_text()
(at / "Top/Old.lean").write_text("module\npublic def old : Nat := 5\n"); (at / "Top.lean").write_text("module\npublic import Top.Old\npublic def three : Nat := old\n")
subprocess.run([lake, "build"], cwd=at, check=True, stdout=subprocess.DEVNULL, env={**os.environ, "LAKE_NO_CACHE": "1"})
(at / "Top.lean").write_text(top); build(at); expect("over Lake's older build", at)
edit(at / "Top/Low.lean", "theorem hidden : 2 = 2 := rfl\n"); build(at, "Top.Low"); expect("an import below Lake's older build", at)
(at / "Top/Old.lean").unlink(); (at / ".lake/build/lib/lean/Top/Old.olean").unlink(); expect("an import of Lake's older build is gone", at)

# A root that waited for the kernel has no artifact.
at = work / "waits"; (at / "Lib").mkdir(parents=True); (at / "lean-toolchain").write_text(toolchain)
(at / "lakefile.toml").write_text('name = "waits"\ndefaultTargets = ["Lib", "Root"]\n[[lean_lib]]\nname = "Lib"\n[[lean_lib]]\nname = "Root"\n')
for n in range(6): (at / f"Lib/M{n}.lean").write_text(f"def m{n} : Nat := {n}\n")
(at / "Lib.lean").write_text("".join(f"import Lib.M{n}\n" for n in range(6))); (at / "Root.lean").write_text("import Lib.M0\n")
(at / "S.lean").write_text('import Root\ndef main (args : List String) : IO Unit := IO.println s!"ran {m0 + 3} {args}"\n'); build(at); expect("a root", at)
edit(at / "Lib/M0.lean", "theorem one : 1 = 1 := rfl\n"); build(at)
assert any('"waiting":true' in l for l in (at / ".lake/leap/build/status.jsonl").read_text().splitlines()), "no root waits"
expect("a root that waits", at)
edit(at / "Lib/M0.lean", "theorem two : 2 = 2 := rfl\n"); build(at, "Lib.M0"); refused("a root that waited", at, "Root")
build(at); expect("the root is built again", at)
if bad: sys.exit("lost builds:\n" + "\n".join(bad))
PY
