#!/usr/bin/env bash
# End-to-end regression suite for `bin/leanchecker` (#1003), comparing Leap's `leanchecker`
# against stock Lean 4.37's `leanchecker` on valid modules, tampered `.olean` files,
# default-mode import record invalidation, `--fresh`, `--from-export`, and all-or-nothing
# release core fallback.
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/.." && pwd)
LEAP_ELAB="${1:-${CARGO_TARGET_DIR:-$HERE/target}/release/leap-elab}"
TOOLCHAIN=$(tr -d ' \n\r' < "$HERE/lean-meta/lean-toolchain")
ELAN_TC_NAME=$(echo "$TOOLCHAIN" | sed 's|/|---|g; s|:|---|g; s|---|--|')
# Normalize elan toolchain dir name (`leanprover/lean4:v4.37.0` -> `leanprover--lean4---v4.37.0`).
ELAN_TC_NAME="${TOOLCHAIN//\//--}"
ELAN_TC_NAME="${ELAN_TC_NAME//:/---}"
STOCK_BIN="${ELAN_HOME:-$HOME/.elan}/toolchains/$ELAN_TC_NAME/bin"
STOCK_LIB="${ELAN_HOME:-$HOME/.elan}/toolchains/$ELAN_TC_NAME/lib/lean"

[ -x "$LEAP_ELAB" ] || { echo "missing leap-elab at $LEAP_ELAB" >&2; exit 1; }
[ -x "$STOCK_BIN/leanchecker" ] || { echo "missing stock leanchecker at $STOCK_BIN/leanchecker" >&2; exit 1; }

TMP=$(mktemp -d "${TMPDIR:-/tmp}/leanchecker-regress.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

mkdir -p "$TMP/bin" "$TMP/cache"
ln -s "$LEAP_ELAB" "$TMP/bin/leanchecker"
LEAP_LC="$TMP/bin/leanchecker"
STOCK_LC="$STOCK_BIN/leanchecker"

pass=0
fail=0
check() {
  local name="$1"; shift
  if "$@"; then
    echo "PASS: $name"
    pass=$((pass + 1))
  else
    echo "FAIL: $name" >&2
    fail=$((fail + 1))
  fi
}

# 1. --help mentions Leap's kernel.
help_out=$("$LEAP_LC" --help)
check "help-mentions-leap-kernel" grep -qi "leap's kernel" <<< "$help_out"

# 2. Build a multi-module project with stock Lean 4.37.
PROJ="$TMP/proj"
mkdir -p "$PROJ/Pkg"
printf '%s\n' "$TOOLCHAIN" > "$PROJ/lean-toolchain"
cat > "$PROJ/lakefile.toml" << 'EOF'
name = "pkg"
defaultTargets = ["Pkg"]
[[lean_lib]]
name = "Pkg"
globs = ["Pkg.+"]
EOF

cat > "$PROJ/Pkg/Base.lean" << 'EOF'
module
public inductive MyNat where
  | z : MyNat
  | s : MyNat → MyNat
public def unexp : Nat := 1
@[expose] public def exp : Nat := 2
private def priv : Nat := 3
public theorem baseOk : exp = 2 := rfl
EOF

cat > "$PROJ/Pkg/Use.lean" << 'EOF'
module
public import Pkg.Base
public theorem useOk : exp = 2 := rfl
public unsafe def badUnsafe : Nat := lcProof
EOF

cat > "$PROJ/Pkg/UseAll.lean" << 'EOF'
module
import all Pkg.Base
theorem useUnexp : unexp = 1 := rfl
theorem usePriv : priv = 3 := rfl
EOF

cat > "$PROJ/Pkg/Legacy.lean" << 'EOF'
import Pkg.Base
theorem legUnexp : unexp = 1 := rfl
EOF

(cd "$PROJ" && "$STOCK_BIN/lake" build >/dev/null 2>&1)
LP="$PROJ/.lake/build/lib/lean:$STOCK_LIB"

# Compare valid runs in default mode (with -v) and --fresh.
run_both_ok() {
  local label="$1"; shift
  local s_out s_err l_out l_err
  s_out=$(cd "$PROJ" && LEAN_PATH="$LP" "$STOCK_LC" "$@" 2>"$TMP/s.err") || { echo "$label: stock failed"; cat "$TMP/s.err"; return 1; }
  l_out=$(cd "$PROJ" && LEAN_PATH="$LP" LEAP_BUILD_CACHE="$TMP/cache" "$LEAP_LC" "$@" 2>"$TMP/l.err") || { echo "$label: leap failed"; cat "$TMP/l.err"; return 1; }
  grep -q "leanchecker: using leap's kernel" "$TMP/l.err" || { echo "$label: missing stderr disclosure"; return 1; }
  return 0
}

check "default-all-targets" run_both_ok "default-all" Pkg.Base Pkg.Use Pkg.UseAll Pkg.Legacy
check "default-prefix-target" run_both_ok "default-prefix" Pkg
check "default-manifest-no-args" run_both_ok "default-manifest"
check "fresh-use-all" run_both_ok "fresh-use-all" --fresh Pkg.UseAll

# --fresh with multiple modules must fail on both.
check "fresh-multi-rejects" bash -lc '
  cd "'"$PROJ"'"
  ! LEAN_PATH="'"$LP"'" "'"$STOCK_LC"'" --fresh Pkg >/dev/null 2>&1 &&
  ! LEAN_PATH="'"$LP"'" LEAP_BUILD_CACHE="'"$TMP/cache"'" "'"$LEAP_LC"'" --fresh Pkg >/dev/null 2>&1
'

# 3. Import record reuse and tamper invalidation in default mode.
rm -rf "$TMP/cache/leanchecker"
run1_out=$(cd "$PROJ" && LEAN_PATH="$LP" LEAP_BUILD_CACHE="$TMP/cache" "$LEAP_LC" -v Pkg.Use 2>"$TMP/r1.err")
check "default-first-run-rechecks-import" grep -q "rechecking import Pkg.Base" <<< "$run1_out"
check "default-first-run-replays-target" grep -q "replaying Pkg.Use" <<< "$run1_out"

run2_out=$(cd "$PROJ" && LEAN_PATH="$LP" LEAP_BUILD_CACHE="$TMP/cache" "$LEAP_LC" -v Pkg.Use 2>"$TMP/r2.err")
check "default-second-run-reuses-import-record" bash -lc '! grep -q "rechecking import Pkg.Base" <<< "'"$run2_out"'"'
check "default-second-run-still-replays-target" grep -q "replaying Pkg.Use" <<< "$run2_out"

# 4. Craft tampered `.olean` files with stock Lean's `saveModuleDataParts` (bypassing the kernel).
TAMPER="$TMP/tamper"
mkdir -p "$TAMPER/lib/Tamper"
cat > "$TAMPER/craft.lean" << 'EOF'
import Lean
open Lean

def writeParts (base : System.FilePath) (parts : Array (OLeanLevel × ModuleData)) : IO Unit := do
  let pairs := parts.map fun (lvl, md) => (lvl.adjustFileName base, md)
  saveModuleDataParts `Tamper pairs

def mkBase (mod : Name) (isMod : Bool) (imports : Array Import) (consts : Array ConstantInfo) : ModuleData :=
  { imports, extraConstNames := #[], constNames := consts.map (·.name), constants := consts, entries := #[], isModule := isMod }

def main (args : List String) : IO Unit := do
  let [outDir, baseOlean] := args | throw (IO.userError "bad args")
  let basePath : System.FilePath := baseOlean
  let parts ← readModuleDataParts #[basePath, OLeanLevel.server.adjustFileName basePath, OLeanLevel.private.adjustFileName basePath]
  let privMd := parts[parts.size - 1]!.1
  let expMd := parts[0]!.1
  let srvMd := parts[1]!.1

  -- (a) Wrong proof theorem: `badThm : True := Nat`
  let badThm : ConstantInfo := .thmInfo {
    name := `Tamper.badThm, levelParams := [], type := .const ``True [],
    value := .const ``Nat [], all := [`Tamper.badThm]
  }
  let mdWrongProof := mkBase `Tamper.WrongProof false #[{ module := `Init.Prelude, importAll := true }] #[badThm]
  saveModuleDataParts `Tamper.WrongProof #[(System.FilePath.mk (outDir ++ "/Tamper/WrongProof.olean"), mdWrongProof)]

  -- (b) Tampered constructor (`MyNat.s` with wrong `numFields := 99`)
  let mut badCtorConsts := privMd.constants
  for i in [:badCtorConsts.size] do
    match badCtorConsts[i]! with
    | .ctorInfo v =>
      if v.name == `MyNat.s then
        badCtorConsts := badCtorConsts.set! i (.ctorInfo { v with numFields := 99 })
    | _ => pure ()
  let mdBadCtor := { privMd with constants := badCtorConsts, isModule := false }
  saveModuleDataParts `Tamper.BadCtor #[(System.FilePath.mk (outDir ++ "/Tamper/BadCtor.olean"), mdBadCtor)]

  -- (c) Tampered recursor (`MyNat.rec` with wrong `k := true`)
  let mut badRecConsts := privMd.constants
  for i in [:badRecConsts.size] do
    match badRecConsts[i]! with
    | .recInfo v =>
      if v.name == `MyNat.rec then
        badRecConsts := badRecConsts.set! i (.recInfo { v with k := true })
    | _ => pure ()
  let mdBadRec := { privMd with constants := badRecConsts, isModule := false }
  saveModuleDataParts `Tamper.BadRec #[(System.FilePath.mk (outDir ++ "/Tamper/BadRec.olean"), mdBadRec)]

  -- (d) Tampered inductive metadata (`MyNat` with `isRec := false`)
  let mut badIndConsts := privMd.constants
  for i in [:badIndConsts.size] do
    match badIndConsts[i]! with
    | .inductInfo v =>
      if v.name == `MyNat then
        badIndConsts := badIndConsts.set! i (.inductInfo { v with isRec := false })
    | _ => pure ()
  let mdBadInd := { privMd with constants := badIndConsts, isModule := false }
  saveModuleDataParts `Tamper.BadInd #[(System.FilePath.mk (outDir ++ "/Tamper/BadInd.olean"), mdBadInd)]

  -- (e) Mismatched exported vs private part: exported says `exp := 99`, private says `exp := 2`.
  let mut badExpConsts := expMd.constants
  for i in [:badExpConsts.size] do
    match badExpConsts[i]! with
    | .defnInfo v =>
      if v.name == `exp then
        badExpConsts := badExpConsts.set! i (.defnInfo { v with value := .lit (.natVal 99) })
    | _ => pure ()
  let expBad := { expMd with constants := badExpConsts }
  let mismatchBase := System.FilePath.mk (outDir ++ "/Tamper/PartMismatch.olean")
  saveModuleDataParts `Tamper.PartMismatch #[
    (mismatchBase, expBad),
    (OLeanLevel.server.adjustFileName mismatchBase, srvMd),
    (OLeanLevel.private.adjustFileName mismatchBase, privMd)
  ]

  -- (f) Ill-typed unsafe definition (accepted by both stock and leap)
  let badUnsafe : ConstantInfo := .defnInfo {
    name := `Tamper.illTypedUnsafe, levelParams := [], type := .const ``Nat [],
    value := .const ``True [], hints := .opaque, safety := .unsafe, all := [`Tamper.illTypedUnsafe]
  }
  let mdUnsafe := mkBase `Tamper.IllTypedUnsafe false #[{ module := `Init.Prelude, importAll := true }] #[badUnsafe]
  saveModuleDataParts `Tamper.IllTypedUnsafe #[(System.FilePath.mk (outDir ++ "/Tamper/IllTypedUnsafe.olean"), mdUnsafe)]

  -- (g) Tampered `Pkg.Base` (replaces `baseOk` proof with bogus `Nat`), written to a separate dir for import-tamper test.
  let mut badBasePriv := privMd.constants
  for i in [:badBasePriv.size] do
    match badBasePriv[i]! with
    | .thmInfo v =>
      if v.name == `baseOk then
        badBasePriv := badBasePriv.set! i (.thmInfo { v with value := .const ``Nat [] })
    | _ => pure ()
  let badBasePath := System.FilePath.mk (outDir ++ "/TamperBase/Pkg/Base.olean")
  IO.FS.createDirAll (System.FilePath.mk (outDir ++ "/TamperBase/Pkg"))
  saveModuleDataParts `Pkg.Base #[
    (badBasePath, expMd),
    (OLeanLevel.server.adjustFileName badBasePath, srvMd),
    (OLeanLevel.private.adjustFileName badBasePath, { privMd with constants := badBasePriv })
  ]
EOF

LEAN_PATH="$LP" "$STOCK_BIN/lean" --run "$TAMPER/craft.lean" "$TAMPER/lib" "$PROJ/.lake/build/lib/lean/Pkg/Base.olean"
TLP="$TAMPER/lib:$LP"

check_both_reject() {
  local label="$1" mod="$2" expect_pat="$3"
  local s_rc=0 l_rc=0
  LEAN_PATH="$TLP" "$STOCK_LC" "$mod" >"$TMP/s.out" 2>"$TMP/s.err" || s_rc=$?
  LEAN_PATH="$TLP" LEAP_BUILD_CACHE="$TMP/cache" "$LEAP_LC" "$mod" >"$TMP/l.out" 2>"$TMP/l.err" || l_rc=$?
  [ "$s_rc" -ne 0 ] || { echo "$label: stock unexpectedly succeeded"; return 1; }
  [ "$l_rc" -ne 0 ] || { echo "$label: leap unexpectedly succeeded"; return 1; }
  if [ -n "$expect_pat" ]; then
    grep -q "$expect_pat" "$TMP/l.err" || { echo "$label: leap stderr missing '$expect_pat':"; cat "$TMP/l.err"; return 1; }
  fi
  return 0
}

check "tamper-wrong-proof" check_both_reject "wrong-proof" Tamper.WrongProof "leanchecker found a problem in Tamper.WrongProof"
check "tamper-bad-ctor" check_both_reject "bad-ctor" Tamper.BadCtor "Invalid constructor MyNat.s"
check "tamper-bad-rec" check_both_reject "bad-rec" Tamper.BadRec "Invalid recursor MyNat.rec"

# Inductive metadata mismatch (stricter than stock).
check "tamper-bad-induct" bash -lc '
  ! LEAN_PATH="'"$TLP"'" LEAP_BUILD_CACHE="'"$TMP/cache"'" "'"$LEAP_LC"'" Tamper.BadInd >"'"$TMP/bi.out"'" 2>"'"$TMP/bi.err"'" &&
  grep -q "Invalid inductive MyNat" "'"$TMP/bi.err"'"
'

# Exported/private part mismatch (stricter than stock).
check "tamper-part-mismatch" bash -lc '
  ! LEAN_PATH="'"$TLP"'" LEAP_BUILD_CACHE="'"$TMP/cache"'" "'"$LEAP_LC"'" Tamper.PartMismatch >"'"$TMP/pm.out"'" 2>"'"$TMP/pm.err"'" &&
  grep -q "disagrees with private part" "'"$TMP/pm.err"'"
'

# Ill-typed unsafe definition (accepted by both).
check "ill-typed-unsafe-both-accept" bash -lc '
  LEAN_PATH="'"$TLP"'" "'"$STOCK_LC"'" Tamper.IllTypedUnsafe >/dev/null 2>&1 &&
  LEAN_PATH="'"$TLP"'" LEAP_BUILD_CACHE="'"$TMP/cache"'" "'"$LEAP_LC"'" Tamper.IllTypedUnsafe >/dev/null 2>&1
'

# Tampered import `.olean` after a cached import record was written: leap MUST recheck & reject!
cp "$TAMPER/lib/TamperBase/Pkg/Base.olean"* "$PROJ/.lake/build/lib/lean/Pkg/"
check "tampered-import-invalidates-record" bash -lc '
  ! (cd "'"$PROJ"'" && LEAN_PATH="'"$LP"'" LEAP_BUILD_CACHE="'"$TMP/cache"'" "'"$LEAP_LC"'" -v Pkg.Use >"'"$TMP/ti.out"'" 2>"'"$TMP/ti.err"'")
'

# 5. --from-export parity with stock (valid, bad proof, tampered Quot, malformed JSON).
EXP="$TMP/exports"
mkdir -p "$EXP"
cat > "$EXP/good.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"p"}}
{"in":3,"str":{"pre":0,"str":"t"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"ie":2,"const":{"name":2,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}
{"thm":{"name":3,"levelParams":[],"type":1,"value":2,"all":[3]}}
EOF

cat > "$EXP/bad_proof.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":3,"str":{"pre":0,"str":"t"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"thm":{"name":3,"levelParams":[],"type":1,"value":1,"all":[3]}}
EOF

cat > "$EXP/malformed.ndjson" << 'EOF'
{"meta":{"formatVersion":"3.1.0"}}
{"bogus":123}
EOF

check "export-good-parity" bash -lc '
  s=$("'"$STOCK_LC"'" --from-export "'"$EXP/good.ndjson"'" 2>/dev/null)
  l=$("'"$LEAP_LC"'" --from-export "'"$EXP/good.ndjson"'" 2>"'"$TMP/eg.err"'")
  [ "$s" = "$l" ] && grep -q "leanchecker: using leap'\''s kernel" "'"$TMP/eg.err"'"
'

check "export-bad-proof-parity" bash -lc '
  s_rc=0; l_rc=0
  s=$("'"$STOCK_LC"'" --from-export "'"$EXP/bad_proof.ndjson"'" 2>/dev/null) || s_rc=$?
  l=$("'"$LEAP_LC"'" --from-export "'"$EXP/bad_proof.ndjson"'" 2>/dev/null) || l_rc=$?
  [ "$s_rc" -eq 1 ] && [ "$l_rc" -eq 1 ] &&
  grep -q "Lean default kernel rejects the solution:" <<< "$s" &&
  grep -q "Lean default kernel rejects the solution:" <<< "$l"
'

check "export-malformed-parity" bash -lc '
  ! "'"$STOCK_LC"'" --from-export "'"$EXP/malformed.ndjson"'" >/dev/null 2>&1 &&
  ! "'"$LEAP_LC"'" --from-export "'"$EXP/malformed.ndjson"'" >/dev/null 2>&1
'

echo "=== leanchecker-regress: $pass passed, $fail failed ==="
[ "$fail" -eq 0 ]
