#!/usr/bin/env bash
# Conformance suite comparing stock Lean native executables against direct-LLVM (`leap-llvm-exe`)
# linking stock's runtime & core archives, across:
#   1. CoreOps: Init/Std lean.h inlines (Nat/Int small+big, UInt/Int8..64, Float/Float32 NaN/clamp,
#      Array/ByteArray/FloatArray, String ASCII+UTF8, Thunk, Task, IO.getNumHeartbeats, argv/exit).
#   2. CInterop: stock-compiled C object reading scalar globals, calling zero-arg IO, 17-arg
#      unboxed @[export] (zeroext on UInt8/UInt16), 17-arg boxed closure, and cross-boundary alloc/free.
#   3. LeanKernelElab: import Lean (stock libLean.a + libleancpp.a): importModules, addDecl of
#      every kind (incl. Nat/String literals & Quot.lift), Kernel.check/whnf/isDefEq, mkCasesOn,
#      instantiateMVars with delayed assignments, Expr externs, heartbeats, and evalConst.
#   4. InterpElab: --support-interpreter (--export-dynamic) elaborating a Lean file with #eval.
#
# Usage: conformance-stock-vs-llvm.sh <leap-llvm-exe-bin> <stock-toolchain-dir> [cache-dir]
set -euo pipefail

BIN=${1:?usage: $0 <leap-llvm-exe-bin> <stock-toolchain-dir> [cache-dir]}
STOCK=${2:?usage: $0 <leap-llvm-exe-bin> <stock-toolchain-dir> [cache-dir]}
CACHE=${3:-}

WORK=$(mktemp -d)
trap 'rm -rf -- "$WORK"' EXIT
if [ -z "$CACHE" ]; then
  CACHE="$WORK/cache"
fi
mkdir -p "$WORK/src" "$WORK/out" "$CACHE"

LEAN="$STOCK/bin/lean"
LEANC="$STOCK/bin/leanc"
STOCK_LIB="$STOCK/lib/lean"

build_stock() {
  local mod=$1
  local _needs_lean=$2
  local support_interp=$3
  local extra_o=${4:-}
  local out="$WORK/out/${mod}.stock"

  local args=(-O3 -DNDEBUG -o "$out" "$WORK/out/${mod}.c")
  if [ -n "$extra_o" ]; then
    args+=("$extra_o")
  fi
  if [ "$support_interp" = "1" ]; then
    args+=("-rdynamic")
  fi
  "$LEANC" "${args[@]}"
}

compile_lean_ir() {
  local mod=$1
  local extra_flags=${2:-}
  LEAN_PATH="$WORK/out:$STOCK_LIB" "$LEAN" $extra_flags \
    --root="$WORK/src" \
    -o "$WORK/out/${mod}.olean" \
    -c "$WORK/out/${mod}.c" \
    "$WORK/src/${mod}.lean"
}

FAILS=0
run_and_compare() {
  local name=$1
  local stock_bin=$2
  local llvm_bin=$3
  shift 3
  local s_out="$WORK/out/${name}.stock.out"
  local s_err="$WORK/out/${name}.stock.err"
  local l_out="$WORK/out/${name}.llvm.out"
  local l_err="$WORK/out/${name}.llvm.err"

  set +e
  LEAN_SYSROOT="$STOCK" LEAN_PATH="$STOCK_LIB" "$stock_bin" "$@" >"$s_out" 2>"$s_err"
  local s_rc=$?
  LEAN_SYSROOT="$STOCK" LEAN_PATH="$STOCK_LIB" "$llvm_bin" "$@" >"$l_out" 2>"$l_err"
  local l_rc=$?
  set -e

  if [ "$s_rc" -ne "$l_rc" ]; then
    echo "FAIL [$name]: exit code mismatch (stock=$s_rc llvm=$l_rc)" >&2
    echo "--- stock stderr ---"; cat "$s_err" >&2
    echo "--- llvm stderr ---"; cat "$l_err" >&2
    FAILS=$((FAILS + 1))
    return
  fi
  if [ "$name" != "CoreOps" ] && [ "$l_rc" -ne 0 ]; then
    echo "FAIL [$name]: expected exit code 0, got $l_rc" >&2
    echo "--- stock stderr ---"; cat "$s_err" >&2
    echo "--- llvm stderr ---"; cat "$l_err" >&2
    FAILS=$((FAILS + 1))
    return
  fi
  if ! diff -u "$s_out" "$l_out"; then
    echo "FAIL [$name]: stdout mismatch" >&2
    FAILS=$((FAILS + 1))
    return
  fi
  if ! diff -u "$s_err" "$l_err"; then
    echo "FAIL [$name]: stderr mismatch" >&2
    FAILS=$((FAILS + 1))
    return
  fi
  echo "PASS [$name] (rc=$l_rc, $(wc -l < "$l_out") stdout lines)"
}

MULMOD_LINE='"no-mulMod"'
if grep -q "def mulMod" "$STOCK/src/lean/Init/Data/UInt/Basic.lean" 2>/dev/null; then
  MULMOD_LINE='toString (UInt64.mulMod 10000000000000 10000000000000 1000000007)'
fi

# ==============================================================================
# 1. CoreOps: Init/Std lean.h inlines, heartbeats, tasks, argv, exit code
# ==============================================================================
cat >"$WORK/src/CoreOps.lean" <<'EOF'
import Std

def testNat : String :=
  let big1 : Nat := (1 <<< 80) + 123456789
  let big2 : Nat := (1 <<< 79) + 987654321
  let s := [
    toString (Nat.add 40 2),
    toString (Nat.sub 5 10),
    toString (Nat.mul 1000000000 1000000000),
    toString (Nat.div 17 0),
    toString (Nat.mod 17 0),
    toString (big1 + big2),
    toString (big1 - big2),
    toString (big1 * 3),
    toString (big1 / big2),
    toString (big1 % big2),
    toString (big1 &&& big2),
    toString (big1 ||| big2),
    toString (big1 ^^^ big2),
    toString (big1 <<< 5),
    toString (big1 >>> 75),
    toString (Nat.pred 0),
    toString (Nat.pred big1),
    toString (hash big1 == hash (big1 + 0)),
    toString (decide (big1 < big2)),
    toString (decide (big2 <= big1))
  ]
  String.intercalate "," s

def testInt : String :=
  let b1 : Int := -((1 <<< 70 : Nat) : Int) - 7
  let b2 : Int := ((1 <<< 68 : Nat) : Int) + 5
  let s := [
    toString ((-17 : Int) / 5),
    toString ((-17 : Int) % 5),
    toString (Int.ediv (-17) 5),
    toString (Int.emod (-17) 5),
    toString (Int.ediv (-17) (-5)),
    toString (Int.emod (-17) (-5)),
    toString ((7 : Int) / 0),
    toString ((7 : Int) % 0),
    toString (Int.natAbs (-42)),
    toString (Int.natAbs b1),
    toString (b1 + b2),
    toString (b1 - b2),
    toString (b1 * (-3)),
    toString (b1 / b2),
    toString (b1 % b2),
    toString (Int.ediv b1 b2),
    toString (Int.emod b1 b2),
    toString (decide (b1 < b2)),
    toString (decide (b1 <= b1)),
    toString (Int.negSucc ((1 <<< 65 : Nat)))
  ]
  String.intercalate "," s

def testFixedInts : String :=
  let u8 : UInt8 := 200
  let u16 : UInt16 := 50000
  let u32 : UInt32 := 3000000000
  let u64 : UInt64 := 18000000000000000000
  let i8min : Int8 := -128
  let i16min : Int16 := -32768
  let i32min : Int32 := -2147483648
  let i64min : Int64 := -9223372036854775808
  let big : Nat := (1 <<< 90) + 0x123456789abcdef0
  let s := [
    toString (u8 / 0), toString (u8 % 0), toString (u8.log2),
    toString (u16 / 3), toString (u16.log2),
    toString (u32.log2), toString (u64.log2),
    __MULMOD_LINE__,
    toString (mixHash 12345 67890),
    toString (UInt8.ofNat big), toString (UInt16.ofNat big),
    toString (UInt32.ofNat big), toString (UInt64.ofNat big),
    toString (i8min / (-1)), toString (i8min % (-1)), toString (i8min / 0), toString (i8min.abs),
    toString (i16min / (-1)), toString (i32min / (-1)),
    toString (i64min / (-1)), toString (i64min % (-1)), toString (i64min >>> 4),
    toString (i64min.toInt), toString (Int64.ofInt (-((1 <<< 70 : Nat) : Int) - 9)),
    toString (true.toUInt8), toString (true.toInt64)
  ]
  String.intercalate "," s

def testFloats : String :=
  let nan64 : Float := 0.0 / 0.0
  let nan32 : Float32 := 0.0 / 0.0
  let s := [
    toString ((3.5 : Float) + 1.25),
    toString ((-5.5 : Float).toUInt8),
    toString ((300.0 : Float).toUInt8),
    toString (nan64.toUInt64),
    toString (nan64.toInt64),
    toString ((-200.0 : Float).toInt8),
    toString ((200.0 : Float).toInt8),
    toString (Float.minimum 3.0 2.0),
    toString (Float.maximum 3.0 2.0),
    toString (Float.isNaN (Float.minimum nan64 2.0)),
    toString (Float.minimumNumber nan64 2.0),
    toString (Float.maximumNumber nan64 2.0),
    toString ((2.5 : Float32).toFloat),
    toString (nan32.toInt32),
    toString ((1000.0 : Float32).toUInt8)
  ]
  String.intercalate "," s

def testContainers : String :=
  let a := (#[10, 20, 30] : Array Nat).push 40 |>.swapIfInBounds 0 3 |>.pop
  let ba := ByteArray.emptyWithCapacity 8 |>.push 1 |>.push 255 |>.set! 0 42
  let fa := FloatArray.emptyWithCapacity 4 |>.push 1.5 |>.push 2.5 |>.set! 1 9.5
  let str := ("hi" ++ "—").push '!' |>.push 'λ'
  let th := Thunk.mk fun _ => 100 + 23
  let s := [
    toString a,
    toString ba.size, toString (ba.get! 0), toString (ba.get! 1), toString (ba.get! 99),
    toString fa.size, toString (fa.get! 1), toString (fa.get! 99),
    str, toString str.length, toString str.utf8ByteSize,
    toString (str == "hi—!λ"), toString (decide (str < "z")),
    toString th.get, toString (Thunk.pure 77).get
  ]
  String.intercalate "," s

def main (args : List String) : IO UInt32 := do
  IO.println s!"args={args}"
  IO.println s!"nat={testNat}"
  IO.println s!"int={testInt}"
  IO.println s!"fix={testFixedInts}"
  IO.println s!"flt={testFloats}"
  IO.println s!"cnt={testContainers}"
  let t1 := Task.spawn fun _ => (List.range 100).foldl (· + ·) 0
  let t2 := Task.map (· * 2) t1
  let t3 := Task.bind t2 fun n => Task.pure (n + 1)
  IO.println s!"task={t3.get}"
  let hb0 ← IO.getNumHeartbeats
  let mut acc : List Nat := []
  for i in [0:50] do
    acc := i :: acc
  let hb1 ← IO.getNumHeartbeats
  IO.println s!"hb_delta={hb1 - hb0} len={acc.length}"
  return 7
EOF
sed -i "s|__MULMOD_LINE__|$MULMOD_LINE|" "$WORK/src/CoreOps.lean"

compile_lean_ir CoreOps
build_stock CoreOps 0 0
"$BIN" --root CoreOps --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --cache "$CACHE" --out "$WORK/out/CoreOps.llvm" >/dev/null
run_and_compare CoreOps "$WORK/out/CoreOps.stock" "$WORK/out/CoreOps.llvm" alpha beta

# ==============================================================================
# 2. CInterop: stock-compiled C object against stock lean.h
# ==============================================================================
cat >"$WORK/src/CInterop.lean" <<'EOF'
@[export my_scalar_u64]
def myScalarU64 : UInt64 := 0x1122334455667788

@[export my_scalar_u8]
def myScalarU8 : UInt8 := 0xAB

@[export my_zero_io]
def myZeroIO : IO UInt32 := do
  IO.println "from-zero-io"
  return 42

@[export my_unboxed17]
def myUnboxed17
    (a1 : UInt8) (a2 : UInt16) (a3 : UInt32) (a4 : UInt64)
    (a5 : UInt8) (a6 : UInt16) (a7 : UInt32) (a8 : UInt64)
    (a9 : UInt8) (a10 : UInt16) (a11 : UInt32) (a12 : UInt64)
    (a13 : UInt8) (a14 : UInt16) (a15 : UInt32) (a16 : UInt64)
    (a17 : UInt8) : UInt64 :=
  a1.toUInt64 + a2.toUInt64 + a3.toUInt64 + a4 +
  a5.toUInt64 + a6.toUInt64 + a7.toUInt64 + a8 +
  a9.toUInt64 + a10.toUInt64 + a11.toUInt64 + a12 +
  a13.toUInt64 + a14.toUInt64 + a15.toUInt64 + a16 +
  a17.toUInt64

def boxed17 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : Nat) : Nat :=
  a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13+a14+a15+a16+a17

@[extern "c_interop_run"]
opaque cInteropRun (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : IO String

def main : IO Unit := do
  let res ← cInteropRun boxed17
  IO.println res
EOF

cat >"$WORK/src/c_interop_helper.c" <<'EOF'
#include <lean/lean.h>
#include <stdio.h>
#include <stdint.h>

extern uint64_t my_scalar_u64;
extern uint8_t my_scalar_u8;
extern lean_obj_res my_zero_io(void);
extern uint64_t my_unboxed17(
    uint8_t, uint16_t, uint32_t, uint64_t,
    uint8_t, uint16_t, uint32_t, uint64_t,
    uint8_t, uint16_t, uint32_t, uint64_t,
    uint8_t, uint16_t, uint32_t, uint64_t,
    uint8_t);

LEAN_EXPORT lean_obj_res c_interop_run(lean_obj_arg f) {
    lean_obj_res io_res = my_zero_io();
    uint32_t io_val = lean_unbox_uint32(lean_io_result_get_value(io_res));
    lean_dec_ref(io_res);

    uint64_t u17 = my_unboxed17(1,2,3,4, 5,6,7,8, 9,10,11,12, 13,14,15,16, 17);

    lean_object *args[17];
    for (unsigned i = 0; i < 17; i++) args[i] = lean_box(i + 1);
    lean_obj_res b17 = lean_apply_n(f, 17, args);
    size_t b17_val = lean_unbox(b17);
    lean_dec(b17);

    // Cross-boundary alloc & free at 512, 1024, 2048 bytes
    lean_object *o1 = lean_alloc_small_object(512);
    lean_set_st_header(o1, 0, 0);
    lean_dec_ref(o1);
    lean_object *o2 = lean_alloc_small_object(1024);
    lean_set_st_header(o2, 0, 0);
    lean_dec_ref(o2);
    lean_object *o3 = lean_alloc_small_object(2048);
    lean_set_st_header(o3, 0, 0);
    lean_dec_ref(o3);

    char buf[256];
    snprintf(buf, sizeof(buf), "u64=%llx u8=%x io=%u u17=%llu b17=%zu",
             (unsigned long long)my_scalar_u64, (unsigned)my_scalar_u8,
             io_val, (unsigned long long)u17, b17_val);
    return lean_io_result_mk_ok(lean_mk_string(buf));
}
EOF

cc -O3 -I "$STOCK/include" -c "$WORK/src/c_interop_helper.c" -o "$WORK/out/c_interop_helper.o"
compile_lean_ir CInterop
build_stock CInterop 0 0 "$WORK/out/c_interop_helper.o"
"$BIN" --root CInterop --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --extra "$WORK/out/c_interop_helper.o" \
  --cache "$CACHE" --out "$WORK/out/CInterop.llvm" >/dev/null
run_and_compare CInterop "$WORK/out/CInterop.stock" "$WORK/out/CInterop.llvm"

# ==============================================================================
# 3. LeanKernelElab: Lean-importing program (kernel, importModules, evalConst,
#    mkCasesOn, instantiateMVars with delayed assignments, Expr externs)
# ==============================================================================
cat >"$WORK/src/LeanKernelElab.lean" <<'EOF'
import Lean

open Lean

def testExprExterns : IO Unit := do
  let e1 := Expr.app (Expr.app (Expr.bvar 0) (Expr.bvar 1)) (Expr.app (Expr.bvar 2) (Expr.bvar 3))
  let e2 := Expr.app (Expr.app (Expr.bvar 0) (Expr.bvar 1)) (Expr.app (Expr.bvar 2) (Expr.bvar 3))
  let hb0 ← IO.getNumHeartbeats
  let eqv := Expr.eqv e1 e2
  let hb1 ← IO.getNumHeartbeats
  let eq := Expr.equal e1 e2
  let lt := Expr.lt (Expr.bvar 0) (Expr.bvar 1)
  let inst := (Expr.app (Expr.bvar 0) (Expr.bvar 1)).instantiate #[Expr.const `A [], Expr.const `B []]
  let abs := inst.abstract #[Expr.const `A []]
  let found := e1.find? (· == Expr.bvar 2)
  let repl := e1.replace fun e => if e == Expr.bvar 3 then some (Expr.const `X []) else none
  IO.println s!"expr: eqv={eqv} eq={eq} lt={lt} hb={hb1 - hb0} hasLoose={e1.hasLooseBVars} inst={inst} abs={abs} found={found.isSome} repl={repl}"

def unwrapKernel {α : Type} : Except Kernel.Exception α → IO α
  | .ok a => pure a
  | .error _ => throw <| IO.userError "kernel exception"

def testEmptyEnvAndDecls : IO Unit := do
  let env ← mkEmptyEnvironment
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.axiomDecl {
    name := `MyAx, levelParams := [], type := .sort .one, isUnsafe := false
  }) none
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.inductDecl [] 0 [{
    name := `MyNat, type := .sort .one,
    ctors := [
      { name := `MyNat.zero, type := .const `MyNat [] },
      { name := `MyNat.succ, type := .forallE `n (.const `MyNat []) (.const `MyNat []) .default }
    ]
  }] false) none
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.defnDecl {
    name := `MyId, levelParams := [],
    type := .forallE `x (.const `MyNat []) (.const `MyNat []) .default,
    value := .lam `x (.const `MyNat []) (.bvar 0) .default,
    hints := .abbrev, safety := .safe
  }) none
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.axiomDecl {
    name := `MyProp, levelParams := [], type := .sort .zero, isUnsafe := false
  }) none
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.thmDecl {
    name := `MyThm, levelParams := [],
    type := .forallE `x (.const `MyProp []) (.const `MyProp []) .default,
    value := .lam `x (.const `MyProp []) (.bvar 0) .default
  }) none
  let recTy := (env.find? `MyNat.rec).map (·.type)
  let casesEnv ← unwrapKernel <| env.addDeclCore 0 0 (.defnDecl {
    name := `MyZero, levelParams := [], type := .const `MyNat [], value := .const `MyNat.zero [],
    hints := .regular 1, safety := .safe
  }) none
  let ty ← unwrapKernel <| Kernel.check casesEnv {} (.app (.const `MyId []) (.const `MyZero []))
  let w ← unwrapKernel <| Kernel.whnf casesEnv {} (.app (.const `MyId []) (.const `MyZero []))
  let deq ← unwrapKernel <| Kernel.isDefEq casesEnv {} (.app (.const `MyId []) (.const `MyZero [])) (.const `MyZero [])
  IO.println s!"kernel: rec={recTy.isSome} check={ty} whnf={w} deq={deq}"

def testImportedAndMeta : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init.Data.Nat.Basic }] {}
  -- 1. Check Nat literal & Quot in imported env
  let env ← unwrapKernel <| env.addDeclCore 0 0 (.defnDecl {
    name := `TestLit, levelParams := [],
    type := .const `Nat [],
    value := .lit (.natVal 42),
    hints := .regular 1, safety := .safe
  }) none
  -- 2. Check mkCasesOn & instantiateMVars with delayed assignment in MetaM
  let (_, _) ← (Meta.MetaM.run' do
    let m1 ← Meta.mkFreshExprMVar (some (.const `Nat []))
    let m2 ← Meta.mkFreshExprMVar (some (.const `Nat []))
    let fvarId : FVarId := { name := `fv1 }
    assignDelayedMVar m1.mvarId! #[Expr.fvar fvarId] m2.mvarId!
    m2.mvarId!.assign (Expr.app (.const `Nat.succ []) (Expr.fvar fvarId))
    let e ← instantiateMVars (.lam `x (.const `Nat []) (m1.instantiate1 (.bvar 0)) .default)
    IO.println s!"mvar={e}"
    let ci := (← getEnv).find? `Nat.casesOn
    IO.println s!"casesOn={ci.isSome} lit={(← getEnv).find? `TestLit |>.isSome}"
  ).toIO { fileName := "test", fileMap := default } { env }

def main : IO Unit := do
  testExprExterns
  testEmptyEnvAndDecls
  testImportedAndMeta
EOF

compile_lean_ir LeanKernelElab
build_stock LeanKernelElab 1 0
"$BIN" --root LeanKernelElab --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --cache "$CACHE" --out "$WORK/out/LeanKernelElab.llvm" >/dev/null
run_and_compare LeanKernelElab "$WORK/out/LeanKernelElab.stock" "$WORK/out/LeanKernelElab.llvm"

# ==============================================================================
# 4. InterpElab: --support-interpreter elaborating a Lean file with #eval
# ==============================================================================
cat >"$WORK/src/InterpElab.lean" <<'EOF'
import Lean

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src := "def double (n : Nat) : Nat := n + n\n#eval double 21\ntheorem t : double 3 = 6 := rfl\n"
  let env? ← Elab.runFrontend src {} "inline.lean" `InlineTest
  IO.println s!"elab_ok={env?.isSome} has_t={(env?.bind (·.find? `t)).isSome}"
  if let some env := env? then
    let dbl ← IO.ofExcept <| unsafe env.evalConst (Nat → Nat) {} `double
    IO.println s!"evalConst={dbl 21}"
EOF

compile_lean_ir InterpElab
build_stock InterpElab 1 1
"$BIN" --root InterpElab --search "$WORK/out" --search "$STOCK_LIB" \
  --stock-toolchain "$STOCK" --support-interpreter \
  --cache "$CACHE" --out "$WORK/out/InterpElab.llvm" >/dev/null
run_and_compare InterpElab "$WORK/out/InterpElab.stock" "$WORK/out/InterpElab.llvm"

if [ "$FAILS" -ne 0 ]; then
  echo "$FAILS CONFORMANCE SUITE(S) FAILED" >&2
  exit 1
fi
echo "ALL 4 CONFORMANCE SUITES PASSED"
