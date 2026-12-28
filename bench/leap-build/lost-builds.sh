#!/usr/bin/env bash
# `leap env lean --run` over modules that are built and that the workspace's set has lost, as a module below them has another build: the script
# runs, prints nothing else, and its imports are made of the sources they were built of. An import that has changed since is an error that says so.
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
python3 -B - "$leap" "$work" "$here/root/lean-toolchain" <<'PY'
import subprocess, sys
from pathlib import Path

leap, work, toolchain = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]).read_text()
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

for system in (False, True):
    kind = "with modules" if system else "without modules"
    public = "public " if system else ""
    at = project("m" if system else "f", system)
    build(at); expect(f"{kind}, as built", at)
    edit(at / "Top/Low.lean", f"{public}theorem more : 1 = 1 := rfl\n"); build(at, "Top.Low")
    expect(f"{kind}, the lowest alone is built again", at)
    expect(f"{kind}, once more", at)
    # What the script needed made, the next build has from the cache.
    code, out, err = run(at, "build")
    if code or "Built" in out + err: bad.append(f"{kind}, the build after it: {code} {out + err}")
    expect(f"{kind}, all is built again", at)
    # What an importer with the module system doesn't see.
    edit(at / "Top/Low.lean", "\n\ntheorem hidden : 2 = 2 := rfl\n" if system else "\n\n"); build(at)
    expect(f"{kind}, after an edit that importers don't see", at)
    build(at); expect(f"{kind}, after another build", at)
    # An import that is another now, over another build of what is below it.
    edit(at / "Top/Low.lean", f"{public}theorem again : 3 = 3 := rfl\n"); build(at, "Top.Low")
    old = (at / "Top/Mid.lean").read_text(); edit(at / "Top/Mid.lean", f"{public}theorem changed : 1 = 1 := rfl\n")
    expect(f"{kind}, a changed import", at, 1, None, ["Top.Mid has changed since leap built it", "leap build"])
    (at / "Top/Mid.lean").write_text(old); expect(f"{kind}, the import as it was", at)
    build(at); expect(f"{kind}, all is built at the end", at)
    # One that was never built is Lean's error.
    (at / "T.lean").write_text("import Top.New\ndef main : IO Unit := pure ()\n"); (at / "Top/New.lean").write_text("module\n" if system else "")
    code, out, err = run(at, "env", "lean", "--run", "T.lean")
    if code != 1 or "Top/New.olean" not in out + err: bad.append(f"{kind}, an import that was never built: {code} {out + err}")
if bad: sys.exit("lost builds:\n" + "\n".join(bad))
PY
