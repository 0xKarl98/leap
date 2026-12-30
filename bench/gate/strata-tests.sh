#!/usr/bin/env bash
# bench/gate/strata-tests.sh OUT: `leap build StrataTest`, Strata's test library, in a copy of its pinned checkout in the shared data, from an
# empty cache, with this checkout's build of leap. The tests compare what Strata prints with what they expect (`#guard_msgs`), so a module that
# fails is a difference from stock Lean, but for those of strata-tests-known.txt, which fail with stock Lean too. Many call the solvers cvc5
# and z3: those of Strata's own CI (its .github/actions), cvc5 in the stable safe mode, are downloaded into ~/stock-builds/solvers unless they
# are there, each checked by its hash. OUT gets the build's log and result.json: the modules that were built and that failed. Exits 1 when one
# that isn't known fails, or a known one doesn't, or a module of the library is missing from the log; 3 when a solver can't be downloaded, before
# anything is built. The solvers are programs from outside: run this only on a machine without credentials.
set -euo pipefail
out=$(realpath -m "$1")
repo=$(cd "$(dirname "$0")/../.." && pwd)
shared=${SCRATCH:-$HOME/code/leap-scratch}
toolchain=$(bash "$repo/bench/leap-toolchain.sh" "$repo")
source "$repo/bench/lean-version.sh"
mkdir -p "$out"

case $(uname -m) in
  x86_64) cvc5=cvc5-Linux-x86_64-static cvc5_hash=dcdbfada0ce493ee98259c0816e0daafc561c223aadb3af298c2968e73ea39c6
    z3=z3-4.15.2-x64-glibc-2.39 z3_hash=85d2da1bf440fca3288874c2a06e23f96d09befcc21b5a7489fe0fa40444e685 ;;
  aarch64) cvc5=cvc5-Linux-arm64-static cvc5_hash=2a4c108367f20b0c8990abd6b9535a5d62e08908d471d4671c00734e408f85bc
    z3=z3-4.15.2-arm64-glibc-2.34 z3_hash=13ef5c1f91cae46c3de493cd1f98954331e4e7d0850bbbcf208b818d452bf99b ;;
  *) echo "strata-tests: no solvers for $(uname -m)" >&2; exit 2 ;;
esac
solvers=$HOME/stock-builds/solvers/$cvc5_hash-$z3_hash
if [ ! -d "$solvers" ]; then
  mkdir -p "$(dirname "$solvers")"
  made=$(mktemp -d "$solvers.XXXXXX")
  fetch() {
    curl -fsSL --retry 5 --retry-all-errors --connect-timeout 30 -o "$made/$2.zip" "https://github.com/$1/$2.zip" ||
      { echo "strata-tests: https://github.com/$1/$2.zip could not be downloaded; no test ran" >&2; rm -rf "$made"; exit 3; }
    echo "$3  $made/$2.zip" | sha256sum -c --quiet || { echo "strata-tests: $2.zip has another hash than $3; no test ran" >&2; rm -rf "$made"; exit 2; }
    python3 -m zipfile -e "$made/$2.zip" "$made"
    rm "$made/$2.zip"
  }
  fetch cvc5/cvc5/releases/download/cvc5-1.3.4 "$cvc5" "$cvc5_hash"
  fetch Z3Prover/z3/releases/download/z3-4.15.2 "$z3" "$z3_hash"
  mkdir "$made/bin"
  mv "$made/$cvc5/bin/cvc5" "$made/bin/cvc5-bin"
  mv "$made/$z3/bin/z3" "$made/bin/z3"
  printf '#!/bin/sh\nexec "$(dirname "$0")/cvc5-bin" --safe-mode=stable "$@"\n' > "$made/bin/cvc5"
  chmod 755 "$made"/bin/*
  chmod 755 "$made"
  # Another run may have put them there meanwhile.
  mv -T "$made" "$solvers" 2> /dev/null || rm -rf "$made"
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
rsync -a --chmod=u+w --exclude=.lake/build --exclude='*/.lake/build' --exclude=.lake/leap "$shared/projects/Strata/" "$work/Strata/"
mkdir -p "$work/home/.cache/leap/toolchains"
ln -s "$toolchain" "$work/home/.cache/leap/toolchains/$LEAN_ELAN"
ln -s "$repo/leap/target/release/leap-elab" "$work/leap"
code=0
(cd "$work/Strata" && env -u LEAN_PATH -u LEAP_LEAN_PATH -u LEAP_BUILD_CACHE HOME="$work/home" ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" \
  LAKE_NO_CACHE=1 LEAP_NO_UPDATE_CHECK=1 PATH="$solvers/bin:$PATH" "$work/leap" build --offline StrataTest) > "$out/build.log" 2>&1 || code=$?
python3 -B - "$out" "$work/Strata" "$repo/bench/gate/strata-tests-known.txt" "$code" <<'PY'
import json, re, sys
from pathlib import Path

out, strata, known, code = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4])
known = {l.split()[0] for l in known.read_text().splitlines() if l.strip()}
library = {".".join(f.relative_to(strata).with_suffix("").parts) for f in (strata / "StrataTest").rglob("*.lean")}
built, failed = set(), set()
for line in (out / "build.log").read_text().splitlines():
    if m := re.match(r"(\S) \[\d+/\d+\] \w+ (StrataTest\S*)", line): (failed if m[1] == "✖" else built).add(m[2])
(out / "result.json").write_text(json.dumps({"exit": code, "built": sorted(built), "failed": sorted(failed)}, indent=1) + "\n")
bad = [f"{m} fails, and not with stock Lean" for m in sorted(failed - known)]
bad += [f"{m} is in strata-tests-known.txt and doesn't fail" for m in sorted(known - failed)]
bad += [f"{m} is missing from the build's log" for m in sorted(library - built - failed)]
if code != (1 if failed else 0): bad.append(f"leap build ended with exit status {code}")
print(f"strata-tests: {len(built)} modules built, {len(failed)} failed, {len(failed & known)} of them with stock Lean too")
if bad: sys.exit("strata-tests:\n" + "\n".join(bad))
PY
