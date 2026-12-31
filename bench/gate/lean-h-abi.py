#!/usr/bin/env python3
"""bench/gate/lean-h-abi.py: verify all three Leap runtime surfaces against Lean's `include/lean/lean.h`.

Checks a commit REV (or working tree with `--worktree`) across:
1. `leap-elab` C FFI ABI (`leap/lean-rt/src/capi.rs`):
   - Every `LEAN_EXPORT` function in `leap/lean-sysroot/include/lean/lean.h` called from any `static inline`
     wrapper in `lean.h` must be exported by `capi.rs` (no exclusions allowed).
   - Every other `LEAN_EXPORT` function in `lean.h` must be exported by `capi.rs` or listed in the explicit
     standalone-executable lifecycle table `STANDALONE_ONLY`.
   - Every `lean_*` export in `capi.rs` must exist in `lean.h` (no stale exports after a Lean upgrade).
2. Interpreter (`leap/lean-rt/src/externs.rs` + `leap/src/elab/lean_meta/externs.rs`):
   - When the commit's stock Lean toolchain is installed (mandatory under `--require-installed`), every
     `@[extern "lean_..."]` in stock's `src/lean/` naming a symbol declared in `lean.h` must be registered.
3. Standalone executables (`leap/lean-native/src/exe_lean_h.rs` + stock `libleanrt.a` / `libleancpp.a`):
   - Every `static inline` `lean.h` function targeted by a Lean `@[extern "lean_..."]` that is not defined in
     stock's `libleanrt.a` or `libleancpp.a` must be lowered by `exe_lean_h.rs`.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]

LEAN_H = "leap/lean-sysroot/include/lean/lean.h"
TOOLCHAIN = "leap/lean-meta/lean-toolchain"
CAPI_RS = "leap/lean-rt/src/capi.rs"
EXTERNS_RS = "leap/lean-rt/src/externs.rs"
META_EXTERNS_RS = "leap/src/elab/lean_meta/externs.rs"
EXE_LEAN_H_RS = "leap/lean-native/src/exe_lean_h.rs"

# Standalone-executable process lifecycle entrypoints in `lean.h` that C FFI libraries loaded into `leap-elab` do not
# call (`leap-elab` owns process initialization, teardown, and the task manager). Inline-called symbols may never appear
# here.
STANDALONE_ONLY: dict[str, str] = {
    "lean_init_task_manager": "standalone executable main() runtime initialization",
    "lean_init_task_manager_using": "standalone executable main() runtime initialization",
    "lean_finalize_task_manager": "standalone executable main() runtime teardown",
    "lean_finalize_for_exit_with_code": "standalone executable main() exit teardown",
    "lean_io_mark_end_initialization": "standalone executable main() init-phase marker",
    "lean_run_main": "standalone executable main() wrapper",
}


def read_blob(repo: Path, rev: str | None, rel: str) -> str:
    if rev is None:
        return (repo / rel).read_text(encoding="utf-8")
    r = subprocess.run(
        ["git", "-C", str(repo), "show", f"{rev}:{rel}"],
        capture_output=True, text=True, check=True,
    )
    return r.stdout


def strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def parse_lean_h(text: str) -> tuple[set[str], set[str], set[str]]:
    """Return `(exports, inlines, inline_called_exports)` from `lean.h`."""
    clean = strip_c_comments(text)
    exports = set(re.findall(r"\bLEAN_EXPORT\b[^;={]*?\b(lean_[a-zA-Z0-9_]+)\s*\(", clean))
    # Also capture non-`LEAN_EXPORT` runtime prototypes declared directly in `lean.h` (e.g. `lean_notify_assert`).
    exports.update(re.findall(r"(?m)^\s*(?:extern\s+)?void\s+(lean_[a-zA-Z0-9_]+)\s*\([^;{]*\)\s*;", clean))
    inlines = set(re.findall(r"\bstatic\s+inline\b[^;={]*?\b(lean_[a-zA-Z0-9_]+)\s*\(", clean))
    inline_called: set[str] = set()
    for m in re.finditer(r"\bstatic\s+inline\b[^{;]*\{", clean):
        i = m.end() - 1
        depth = 0
        start = i
        while i < len(clean):
            ch = clean[i]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        body = clean[start : i + 1]
        for sym in re.findall(r"\b(lean_[a-zA-Z0-9_]+)\s*\(", body):
            if sym in exports:
                inline_called.add(sym)
    return exports, inlines, inline_called


def strip_rust_comments_and_tests(text: str) -> str:
    # Drop `#[cfg(test)] mod tests { ... }` tail before parsing exports.
    idx = text.find("#[cfg(test)]")
    if idx != -1:
        text = text[:idx]
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def parse_capi_exports(capi_rs: str) -> set[str]:
    """Extract every `lean_*` C ABI symbol exported by `leap/lean-rt/src/capi.rs`."""
    code = strip_rust_comments_and_tests(capi_rs)
    syms: set[str] = set()
    # Direct `#[unsafe(no_mangle)] pub [unsafe] extern "C" fn lean_*`.
    syms.update(re.findall(r'pub\s+(?:unsafe\s+)?extern\s+"C"\s+fn\s+(lean_[a-zA-Z0-9_]+)\s*\(', code))
    # Declarative export macro blocks: `capi_safe! { ... }`, `capi_unsafe! { ... }`, `capi_once_cold! { ... }`,
    # `lean_apply_fns! { ... }`.
    for m in re.finditer(r"\b(?:capi_safe|capi_unsafe|capi_once_cold|lean_apply_fns)!\s*\{", code):
        i = m.end() - 1
        depth = 0
        start = i + 1
        while i < len(code):
            ch = code[i]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        block = code[start:i]
        # Top-level macro items start at brace depth 0 inside the block, separated by `;`.
        item_start = 0
        bdepth = 0
        for j, ch in enumerate(block):
            if ch == "{":
                bdepth += 1
            elif ch == "}":
                bdepth -= 1
            elif ch == ";" and bdepth == 0:
                item = block[item_start:j].strip()
                item_start = j + 1
                hm = re.match(r"^(lean_[a-zA-Z0-9_]+)\s*\(", item)
                if hm:
                    syms.add(hm.group(1))
    return syms


def parse_externs_registered(externs_rs: str, meta_externs_rs: str) -> set[str]:
    syms = set(re.findall(r'"(lean_[a-zA-Z0-9_]+)"', externs_rs))
    syms.update(re.findall(r'"(lean_[a-zA-Z0-9_]+)"', meta_externs_rs))
    return syms


def exe_lean_h_handles(exe_lean_h_rs: str, sym: str) -> bool:
    """Whether `exe_lean_h.rs`'s `emit_lean_h_inline` handles `static inline` symbol `sym`."""
    if f'"{sym}"' in exe_lean_h_rs:
        return True
    sections = [
        (r"^lean_(?:uint(?:8|16|32|64)|usize)_(.+)$", "fn emit_uint_inline", "fn emit_int_fixed_inline"),
        (r"^lean_(?:int(?:8|16|32|64)|isize)_(.+)$", "fn emit_int_fixed_inline", "fn emit_float_inline"),
        (r"^lean_float(?:32)?_(.+)$", "fn emit_float_inline", "fn emit_nat_inline"),
    ]
    for pat, start_marker, end_marker in sections:
        m = re.match(pat, sym)
        if not m:
            continue
        op = m.group(1)
        a = exe_lean_h_rs.find(start_marker)
        b = exe_lean_h_rs.find(end_marker, a) if a != -1 else -1
        if a != -1 and b != -1 and f'"{op}"' in exe_lean_h_rs[a:b]:
            return True
    return False


def elan_toolchain_dir(toolchain_str: str) -> Path | None:
    tc = toolchain_str.strip()
    if not tc:
        return None
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    # Elan escapes `/` as `--` and `:` as `---`.
    dir_name = tc.replace("/", "--").replace(":", "---")
    candidate = elan_home / "toolchains" / dir_name
    return candidate if candidate.is_dir() else None


def nm_defined_symbols(lib_path: Path) -> set[str]:
    if not lib_path.is_file():
        return set()
    out = subprocess.check_output(
        ["nm", "-g", "--defined-only", str(lib_path)],
        text=True, stderr=subprocess.DEVNULL,
    )
    syms: set[str] = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in ("T", "W", "D", "B", "R"):
            syms.add(parts[2])
    return syms


def scan_stock_externs(src_lean_dir: Path, h_all: set[str]) -> set[str]:
    found: set[str] = set()
    for p in src_lean_dir.rglob("*.lean"):
        text = p.read_text(encoding="utf-8", errors="ignore")
        for m in re.finditer(r"@\[[^\]]*\bextern\b[^\]]*\]", text):
            for sym in re.findall(r'"(lean_[a-zA-Z0-9_]+)"', m.group(0)):
                if sym in h_all:
                    found.add(sym)
    return found


def check_capi_surface(lean_h: str, capi_rs: str) -> list[str]:
    errors: list[str] = []
    exports, _inlines, inline_called = parse_lean_h(lean_h)
    capi_syms = parse_capi_exports(capi_rs)

    # Inline-called LEAN_EXPORTs can never be excluded.
    bad_excluded = sorted(inline_called & set(STANDALONE_ONLY))
    if bad_excluded:
        errors.append(f"capi.rs: inline-called lean.h symbols may not be in STANDALONE_ONLY: {', '.join(bad_excluded)}")

    missing_inline = sorted(inline_called - capi_syms)
    if missing_inline:
        errors.append(
            f"capi.rs: missing {len(missing_inline)} LEAN_EXPORT symbol(s) called by static inline wrappers in lean.h:\n"
            + "\n".join(f"  - {s}" for s in missing_inline)
        )

    missing_direct = sorted((exports - inline_called - set(STANDALONE_ONLY)) - capi_syms)
    if missing_direct:
        errors.append(
            f"capi.rs: missing {len(missing_direct)} LEAN_EXPORT symbol(s) from lean.h:\n"
            + "\n".join(f"  - {s}" for s in missing_direct)
        )

    stale = sorted(capi_syms - exports)
    if stale:
        errors.append(
            f"capi.rs: {len(stale)} exported lean_* symbol(s) not declared LEAN_EXPORT in lean.h:\n"
            + "\n".join(f"  - {s}" for s in stale)
        )
    return errors


def check_stock_surfaces(
    lean_h: str,
    externs_rs: str,
    meta_externs_rs: str,
    exe_lean_h_rs: str,
    tc_dir: Path,
) -> list[str]:
    errors: list[str] = []
    exports, inlines, _ = parse_lean_h(lean_h)
    h_all = exports | inlines
    src_dir = tc_dir / "src" / "lean"
    if not src_dir.is_dir():
        return [f"stock toolchain missing src/lean directory: {src_dir}"]

    src_externs = scan_stock_externs(src_dir, h_all)
    registered = parse_externs_registered(externs_rs, meta_externs_rs)
    missing_interp = sorted(src_externs - registered)
    if missing_interp:
        errors.append(
            f"externs.rs: missing {len(missing_interp)} @[extern] symbol(s) declared in lean.h:\n"
            + "\n".join(f"  - {s}" for s in missing_interp)
        )

    lib_dir = tc_dir / "lib" / "lean"
    lib_syms = nm_defined_symbols(lib_dir / "libleanrt.a") | nm_defined_symbols(lib_dir / "libleancpp.a")
    inline_only = sorted(s for s in (src_externs & inlines) if s not in lib_syms)
    missing_exe = [s for s in inline_only if not exe_lean_h_handles(exe_lean_h_rs, s)]
    if missing_exe:
        errors.append(
            f"exe_lean_h.rs: missing {len(missing_exe)} static-inline @[extern] symbol(s) not in libleanrt.a:\n"
            + "\n".join(f"  - {s}" for s in missing_exe)
        )
    return errors


def check_commit(repo: Path, rev: str | None, require_installed: bool) -> list[str]:
    lean_h = read_blob(repo, rev, LEAN_H)
    capi_rs = read_blob(repo, rev, CAPI_RS)
    errors = check_capi_surface(lean_h, capi_rs)

    tc_str = read_blob(repo, rev, TOOLCHAIN).strip()
    tc_dir = elan_toolchain_dir(tc_str)
    if tc_dir is None:
        if require_installed:
            errors.append(f"stock toolchain '{tc_str}' is not installed under ELAN_HOME (required by --require-installed)")
        else:
            print(f"lean-h-abi: notice: stock toolchain '{tc_str}' not installed; skipped interpreter/exe @[extern] scan", file=sys.stderr)
        return errors

    externs_rs = read_blob(repo, rev, EXTERNS_RS)
    meta_externs_rs = read_blob(repo, rev, META_EXTERNS_RS)
    exe_lean_h_rs = read_blob(repo, rev, EXE_LEAN_H_RS)
    errors.extend(check_stock_surfaces(lean_h, externs_rs, meta_externs_rs, exe_lean_h_rs, tc_dir))
    return errors


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("rev", nargs="?", default=None, help="git revision to inspect (omit with --worktree)")
    p.add_argument("--worktree", action="store_true", help="inspect the working tree instead of a git commit")
    p.add_argument("--require-installed", action="store_true", help="fail if the pinned stock Lean toolchain is not installed")
    p.add_argument("--repo", type=Path, default=ROOT, help="repository root")
    args = p.parse_args(argv)
    rev = None if args.worktree else (args.rev or "HEAD")
    errors = check_commit(args.repo, rev, args.require_installed)
    if errors:
        for e in errors:
            print(e, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
