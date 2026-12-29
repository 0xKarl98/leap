#!/usr/bin/env bash
# While an edited module runs in its lane, the base process already installs the cached modules that only the waiting root
# imports: it reads them before the edited module is done.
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
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} LEAN_ELAN HOME=$work/home
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")" "$work/proj/Proj"
ln -s "$scratch/deps/leap/$name" "$base"
cp "$here/root/lean-toolchain" "$work/proj/lean-toolchain"
python3 -B - "$leap" "$work" <<'PY'
import subprocess, sys, time
from pathlib import Path

leap, work = sys.argv[1], Path(sys.argv[2])
proj, started, go = work / "proj", work / "started", work / "go"
siblings = range(1, 4)
(proj / "lakefile.toml").write_text('name = "proj"\ndefaultTargets = ["Proj"]\n[[lean_lib]]\nname = "Proj"\n')
for i in siblings:
    (proj / f"Proj/M{i}.lean").write_text(f"def m{i} := {i}\n" + "".join(f"theorem t{i}_{j} : m{i} + {j} = {i} + {j} := rfl\n" for j in range(1000)))
(proj / "Proj.lean").write_text("import Proj.M0\n" + "".join(f"import Proj.M{i}\n" for i in siblings) + "theorem all : m0 + m1 = m1 + m0 := Nat.add_comm ..\n")

def edit(value, waits):
    text = f"import Lean\ndef m0 : Nat := {value}\n"
    if waits:
        text += f"""run_cmd do
  IO.FS.writeFile "{started}" ""
  for _ in [0:6000] do
    if ← System.FilePath.pathExists "{go}" then break
    IO.sleep 20
"""
    (proj / "Proj/M0.lean").write_text(text)

def start(*targets):
    return subprocess.Popen(["leap", "build", "--offline", "-j", "2", *targets], executable=leap, cwd=proj,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

def finish(build):
    out = build.communicate(timeout=300)[0]
    assert build.returncode == 0, out
    return out

def descendants(pid):
    found = [pid]
    for task in Path(f"/proc/{pid}/task").iterdir():
        for child in (task / "children").read_text().split(): found += descendants(int(child))
    return found

def bytes_read(build):
    """What the base process, the build's process that has read the most, has read."""
    most = 0
    for pid in descendants(build.pid):
        try: most = max(most, int(Path(f"/proc/{pid}/io").read_text().split()[1]))
        except (PermissionError, FileNotFoundError, ProcessLookupError): pass
    return most

def read_while_waiting(value, *targets):
    for f in (started, go): f.unlink(missing_ok=True)
    edit(value, True)
    build = start(*targets)
    try:
        while not started.exists():
            assert build.poll() is None, build.communicate()[0]
            time.sleep(0.02)
        last, since = bytes_read(build), time.monotonic()
        while time.monotonic() - since < 1:
            time.sleep(0.05)
            now = bytes_read(build)
            if now != last: last, since = now, time.monotonic()
    finally:
        go.write_text("")
        out = finish(build)
    return last, out

edit(0, False)
finish(start())
alone, _ = read_while_waiting(1, "Proj.M0")
ahead, out = read_while_waiting(2)
assert f"{len(siblings)} modules cached, 2 built" in out, out
print(f"install-ahead: the base process read {alone} bytes for the edited module alone and {ahead} with the root")
assert ahead - alone > 1_000_000, "the cached siblings are not installed while the edited module runs"
PY
echo "install-ahead: ok"
