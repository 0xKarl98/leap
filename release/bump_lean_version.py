#!/usr/bin/env python3
"""release/bump_lean_version.py: update a leap checkout to a newer Lean version on the same X.Y line.

Subcommands:
  bump NEW_VERSION
      Move this checkout from its current base Lean version (leap/lean-meta/lean-toolchain) to
      NEW_VERSION (e.g. 4.38.0-rc2 -> 4.38.0) using the installed stock toolchain under ELAN_HOME:
        1. Rewrite all tracked non-kernel lean-toolchain files to leanprover/lean4:vNEW_VERSION.
        2. Update leap/lean-meta/lean-patches.tsv with NEW_VERSION's githash and OpenSSL version.
        3. Sync leap/lean-sysroot/include/lean/{config.h,lean.h,mimalloc.h,version.h} from stock.
        4. Verify release/leantar/<ver>/ covers stock's leantar and stock's GNU libraries match
           release/kit-sources/libraries.tsv for this platform.
        5. Fetch NEW_VERSION's upstream build recipes and add their SHA-256 rows to
           release/kit-sources/sources.tsv.
        6. Check Lean-version drift against the prior version with bench/gate/lean-drift.py,
           carrying forward rows whose Lean and Rust digests are unchanged and exiting nonzero if
           any changed Lean declaration needs manual review.

  tables TOOLCHAIN_SET [LEAP_ELAB]
      Generate release/executable-abi/ and release/executable-loaders/ for this checkout's base
      Lean version over TOOLCHAIN_SET using LEAP_ELAB (default: leap/target/release/leap-elab),
      and diff against the previous table if one exists on the same X.Y line.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import platform as platform_mod
import re
import shutil
import subprocess
import sys
import urllib.request

import kit_sources

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
TOOLCHAIN_FILE = Path("leap/lean-meta/lean-toolchain")
PATCHES_FILE = Path("leap/lean-meta/lean-patches.tsv")
SYSROOT_HEADERS = ("config.h", "lean.h", "mimalloc.h", "version.h")
DRIFT_TSV = Path("bench/gate/lean-drift.tsv")
RECIPE_PATHS = (
    "flake.nix",
    "flake.lock",
    "script/prepare-llvm-linux.sh",
    "script/prepare-llvm-macos.sh",
    "src/CMakeLists.txt",
    ".github/workflows/ci.yml",
    ".github/workflows/build-template.yml",
)
RECIPE_BASE_URL = "https://raw.githubusercontent.com/leanprover/lean4"
VERSION_RE = re.compile(r"^(\d+)\.(\d+)\.(\d+)(?:-([A-Za-z0-9.-]+))?$")


class Refused(Exception):
    """Stop the version bump and explain why."""


def host_platform() -> str:
    sys_arch = f"{platform_mod.system()}-{platform_mod.machine()}"
    mapping = {
        "Linux-x86_64": "linux-x86_64",
        "Linux-aarch64": "linux-aarch64",
        "Darwin-arm64": "darwin-aarch64",
    }
    if sys_arch not in mapping:
        raise Refused(f"unsupported host platform: {sys_arch}")
    return mapping[sys_arch]


def elan_home() -> Path:
    return Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")


def stock_toolchain_dir(version: str) -> Path:
    return elan_home() / "toolchains" / f"leanprover--lean4---v{version}"


def parse_version(version: str) -> tuple[int, int, int, str]:
    m = VERSION_RE.fullmatch(version)
    if not m:
        raise Refused(f"invalid Lean version {version!r} (expected X.Y.Z or X.Y.Z-rcN)")
    return int(m[1]), int(m[2]), int(m[3]), m[4] or ""


def read_base_version(repo: Path) -> str:
    raw = (repo / TOOLCHAIN_FILE).read_text().strip()
    if not raw.startswith("leanprover/lean4:v"):
        raise Refused(f"{TOOLCHAIN_FILE} does not start with leanprover/lean4:v: {raw!r}")
    return raw.removeprefix("leanprover/lean4:v")


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True, stdout=subprocess.PIPE, text=True).stdout


def stock_metadata(stock: Path, expected_version: str) -> tuple[str, str, str]:
    """Return (githash, openssl_hex, leantar_version) from an installed stock Lean toolchain."""
    lean_bin = stock / "bin/lean"
    leantar_bin = stock / "bin/leantar"
    version_h = stock / "include/lean/version.h"
    if not lean_bin.is_file():
        raise Refused(
            f"stock Lean {expected_version} is not installed at {stock}: "
            f"run `elan toolchain install leanprover/lean4:v{expected_version}` first"
        )
    if not leantar_bin.is_file():
        raise Refused(f"stock toolchain lacks {leantar_bin}")
    if not version_h.is_file():
        raise Refused(f"stock toolchain lacks {version_h}")
    m = re.search(r'^#define\s+LEAN_VERSION_STRING\s+"([^"]+)"', version_h.read_text(), re.M)
    if not m or m[1] != expected_version:
        raise Refused(f"{version_h} reports LEAN_VERSION_STRING={m[1] if m else None!r}, expected {expected_version!r}")

    githash = subprocess.run([str(lean_bin), "--githash"], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    if not re.fullmatch(r"[0-9a-f]{40}", githash):
        raise Refused(f"{lean_bin} --githash returned unexpected value: {githash!r}")

    probe = 'import Lean\n#eval IO.println s!"0x{String.ofList (Nat.toDigits 16 Lean.openSSLVersion)}"\n'
    res = subprocess.run([str(lean_bin), "--stdin"], input=probe, check=True, stdout=subprocess.PIPE, text=True)
    ssl_lines = [line.strip() for line in res.stdout.splitlines() if line.strip().startswith("0x")]
    if len(ssl_lines) != 1 or not re.fullmatch(r"0x[0-9a-fA-F]+", ssl_lines[0]):
        raise Refused(f"could not read Lean.openSSLVersion from {lean_bin}: {res.stdout!r}")

    lt_out = subprocess.run([str(leantar_bin), "--version"], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    leantar_ver = lt_out.split()[-1] if lt_out.split() else ""
    if not re.fullmatch(r"\d+\.\d+\.\d+", leantar_ver):
        raise Refused(f"unexpected leantar --version output: {lt_out!r}")

    return githash, ssl_lines[0], leantar_ver


def update_toolchains(repo: Path, old_version: str, new_version: str) -> tuple[list[str], list[str]]:
    """Rewrite all tracked non-kernel lean-toolchain files; return (updated_paths, kernel_notices)."""
    tracked = [p for p in git(repo, "ls-files", "**/lean-toolchain", "lean-toolchain").splitlines() if p]
    old_text = f"leanprover/lean4:v{old_version}"
    new_text = f"leanprover/lean4:v{new_version}\n"
    updated: list[str] = []
    kernel_notices: list[str] = []
    for rel in sorted(tracked):
        p = repo / rel
        cur = p.read_text().strip()
        if rel.startswith("kernel/"):
            if rel.startswith("kernel/tests/") and cur != f"leanprover/lean4:v{new_version}":
                kernel_notices.append(f"{rel} is {cur!r} (owned by kernel team; notify kernel coordinator)")
            continue
        if cur != old_text:
            raise Refused(f"{rel} contains {cur!r}, expected {old_text!r}")
        p.write_text(new_text)
        updated.append(rel)
    if str(TOOLCHAIN_FILE) not in updated:
        raise Refused(f"{TOOLCHAIN_FILE} was not among tracked lean-toolchain files")
    return updated, kernel_notices


def update_patches_tsv(repo: Path, old_version: str, new_version: str, githash: str, openssl_hex: str) -> None:
    """Replace OLD_VERSION's row with NEW_VERSION in leap/lean-meta/lean-patches.tsv and validate it."""
    path = repo / PATCHES_FILE
    lines = path.read_text().splitlines(keepends=True)
    replaced = False
    out: list[str] = []
    for line in lines:
        stripped = line.strip()
        if stripped and not stripped.startswith("#"):
            cols = stripped.split("\t")
            if cols[0] == old_version:
                out.append(f"{new_version}\t{githash}\t{openssl_hex}\n")
                replaced = True
                continue
        out.append(line)
    if not replaced:
        raise Refused(f"{PATCHES_FILE} has no row for {old_version}")
    new_text = "".join(out)
    # Validate with bench/gate/lean-patches.py's own parser.
    spec = importlib.util.spec_from_file_location("lean_patches", repo / "bench/gate/lean-patches.py")
    assert spec is not None and spec.loader is not None
    lp = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lp)
    try:
        lp.parse_patches(new_text, new_version)
    except ValueError as e:
        raise Refused(f"updated {PATCHES_FILE} is invalid: {e}") from e
    path.write_text(new_text)


def sync_sysroot_headers(repo: Path, stock: Path) -> dict[str, str]:
    """Copy stock's include/lean headers into leap/lean-sysroot/include/lean; return status per file."""
    dst_dir = repo / "leap/lean-sysroot/include/lean"
    status: dict[str, str] = {}
    for name in SYSROOT_HEADERS:
        src = stock / "include/lean" / name
        dst = dst_dir / name
        if not src.is_file():
            raise Refused(f"stock toolchain lacks {src}")
        new_bytes = src.read_bytes()
        old_bytes = dst.read_bytes() if dst.is_file() else None
        if new_bytes == old_bytes:
            status[name] = "unchanged"
        else:
            dst.write_bytes(new_bytes)
            status[name] = "changed"
    return status


def verify_leantar_lock(repo: Path, leantar_ver: str) -> None:
    lock_dir = repo / "release/leantar" / leantar_ver
    if not (lock_dir / "Cargo.toml").is_file() or not (lock_dir / "Cargo.lock").is_file():
        raise Refused(
            f"release/leantar/{leantar_ver} lacks Cargo.toml/Cargo.lock: "
            f"fetch them from the leantar {leantar_ver} release named by stock Lean's CMakeLists.txt"
        )


def verify_stock_gnu_libraries(repo: Path, stock: Path, platform: str, version: str) -> None:
    """Verify stock's GNU files under lib/ match release/kit-sources/libraries.tsv for PLATFORM and VERSION."""
    old_tables = kit_sources.TABLES
    kit_sources.TABLES = repo / "release/kit-sources"
    try:
        known = kit_sources.libraries(platform, version)
    finally:
        kit_sources.TABLES = old_tables
    lib_dir = stock / "lib"
    if not lib_dir.is_dir():
        raise Refused(f"stock toolchain lacks {lib_dir}")
    found: dict[str, str] = {}
    for root, dirs, files in os.walk(lib_dir):
        root_p = Path(root)
        # Skip clang's own runtime tree (mirrors kit_sources.GNU regex).
        for name in sorted(dirs) + sorted(files):
            full = root_p / name
            rel = "lib/" + full.relative_to(lib_dir).as_posix()
            if not kit_sources.GNU.fullmatch(rel) and rel not in known:
                continue
            if full.is_symlink():
                found[rel] = f"-> {os.readlink(full)}"
            elif full.is_file():
                found[rel] = hashlib.sha256(full.read_bytes()).hexdigest()
    wrong = sorted(p for p in found.keys() | known.keys() if found.get(p) != known.get(p))
    if wrong:
        raise Refused(
            f"stock Lean {version} ({platform}) GNU libraries differ from release/kit-sources/libraries.tsv: "
            f"{', '.join(wrong)}"
        )


def fetch_recipe(url: str) -> bytes:
    with urllib.request.urlopen(url, timeout=60) as resp:
        return resp.read()


def update_kit_sources(
    repo: Path,
    new_version: str,
    fetcher=None,
    base_url: str = RECIPE_BASE_URL,
) -> list[str]:
    """Fetch NEW_VERSION's recipe files, update release/kit-sources/sources.tsv, and verify all platforms."""
    all_needed = set(kit_sources.RECIPES) | set(kit_sources.DARWIN_RECIPES)
    if set(RECIPE_PATHS) != all_needed:
        raise Refused(f"RECIPE_PATHS out of sync with kit_sources: {set(RECIPE_PATHS) ^ all_needed}")

    sources_path = repo / "release/kit-sources/sources.tsv"
    prefix = f"lean-{new_version}/"
    fetch = fetcher or fetch_recipe
    new_rows: list[str] = []
    for rel in RECIPE_PATHS:
        url = f"{base_url}/v{new_version}/{rel}"
        data = fetch(url)
        digest = hashlib.sha256(data).hexdigest()
        new_rows.append(f"{digest}\t{prefix}{rel}\t{url}\n")

    # Preserve existing rows for other versions; replace any existing rows for new_version in place or append.
    existing = sources_path.read_text().splitlines(keepends=True)
    kept = [
        line for line in existing
        if line.startswith("#") or not line.strip() or not line.split("\t")[1].startswith(prefix)
    ]
    if kept and not kept[-1].endswith("\n"):
        kept[-1] += "\n"
    sources_path.write_text("".join(kept) + "".join(new_rows))

    # Validate via kit_sources.rows for every supported platform (with TABLES pointed at repo).
    old_tables = kit_sources.TABLES
    kit_sources.TABLES = repo / "release/kit-sources"
    try:
        for plat in kit_sources.COMPONENTS:
            kit_sources.rows(plat, [new_version])
    finally:
        kit_sources.TABLES = old_tables
    return [f"{prefix}{rel}" for rel in RECIPE_PATHS]


def update_lean_drift(repo: Path, old_version: str, new_version: str) -> tuple[int, list[str]]:
    """Check Lean drift for vOLD->vNEW and any prior (from_v -> vOLD) pairs in bench/gate/lean-drift.tsv.

    Carries forward reviewed rows only when (kind, name, digest_from, digest_to, code_digest) match
    identically. Returns (carried_count, needs_review_rows).
    """
    old_tag = f"v{old_version}"
    new_tag = f"v{new_version}"
    old_stock = stock_toolchain_dir(old_version)
    if not (old_stock / "src/lean").is_dir():
        return 0, [f"# skipped lean-drift check: {old_stock}/src/lean is not installed"]

    drift_path = repo / DRIFT_TSV
    existing_lines = drift_path.read_text().splitlines(keepends=True) if drift_path.is_file() else []
    by_exact: dict[tuple[str, str, str, str], tuple[str, str, str, str]] = {}
    unresolved_by_old: dict[tuple[str, str], tuple[str, str, str, str]] = {}
    prior_from_versions: set[str] = set()
    for line in existing_lines:
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        cols = s.split("\t")
        if len(cols) < 8:
            continue
        fv, tv, kind, name, da, db, chash, note = cols[:8]
        by_exact[(fv, tv, kind, name)] = (da, db, chash, note)
        if tv == old_tag:
            prior_from_versions.add(fv)
            if kind == "unresolved":
                unresolved_by_old[(kind, name)] = (da, db, chash, note)

    drift_script = repo / "bench/gate/lean-drift.py"
    pairs_to_check: list[tuple[str, str]] = [(old_tag, new_tag)]
    for fv in sorted(prior_from_versions):
        fv_ver = fv.removeprefix("v")
        if fv != old_tag and (stock_toolchain_dir(fv_ver) / "src/lean").is_dir():
            pairs_to_check.append((fv, new_tag))

    added_rows: list[str] = []
    needs_review: list[str] = []
    for fv, tv in pairs_to_check:
        res = subprocess.run(
            [sys.executable, "-B", str(drift_script), "list", fv, tv, "--tsv"],
            cwd=repo,
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        for raw in res.stdout.splitlines():
            s = raw.strip()
            if not s or s.startswith("#"):
                continue
            cols = s.split("\t")
            _, _, kind, name, da, db, chash, _ = cols[:8]
            existing = by_exact.get((fv, tv, kind, name))
            if existing is not None and existing[:3] == (da, db, chash) and existing[3] and existing[3] != "TODO":
                continue
            carried_note: str | None = None
            if fv == old_tag and kind == "unresolved":
                prev = unresolved_by_old.get((kind, name))
                if prev is not None and prev[:3] == (da, db, chash) and prev[3] and prev[3] != "TODO":
                    carried_note = prev[3]
            elif fv != old_tag:
                prev = by_exact.get((fv, old_tag, kind, name))
                if prev is not None and prev[:3] == (da, db, chash) and prev[3] and prev[3] != "TODO":
                    carried_note = prev[3]
            if carried_note is not None:
                added_rows.append(f"{fv}\t{tv}\t{kind}\t{name}\t{da}\t{db}\t{chash}\t{carried_note}\n")
            else:
                needs_review.append(f"{fv}\t{tv}\t{kind}\t{name}\t{da}\t{db}\t{chash}\tTODO")

    if added_rows:
        if not existing_lines:
            existing_lines = ["# Reviewed Lean-version drift items (from\tto\tkind\titem\tdigest_from\tdigest_to\tcode_digest\tnote)\n"]
        elif not existing_lines[-1].endswith("\n"):
            existing_lines[-1] += "\n"
        drift_path.write_text("".join(existing_lines) + "".join(added_rows))
    return len(added_rows), needs_review


def cmd_bump(args: argparse.Namespace) -> int:
    repo = Path(args.repo).resolve()
    old_version = read_base_version(repo)
    new_version = args.new_version.removeprefix("v")
    old_maj, old_min, _, _ = parse_version(old_version)
    new_maj, new_min, _, _ = parse_version(new_version)
    if (old_maj, old_min) != (new_maj, new_min):
        raise Refused(
            f"bump_lean_version.py bumps within one Lean X.Y line; checkout is {old_version}, requested {new_version}"
        )
    if old_version == new_version:
        raise Refused(f"checkout is already at Lean {new_version}")

    stock = stock_toolchain_dir(new_version)
    githash, openssl_hex, leantar_ver = stock_metadata(stock, new_version)
    platform = host_platform()

    verify_leantar_lock(repo, leantar_ver)
    verify_stock_gnu_libraries(repo, stock, platform, new_version)

    updated_tc, kernel_notices = update_toolchains(repo, old_version, new_version)
    update_patches_tsv(repo, old_version, new_version, githash, openssl_hex)
    header_status = sync_sysroot_headers(repo, stock)
    added_recipes = update_kit_sources(repo, new_version)
    carried, needs_review = update_lean_drift(repo, old_version, new_version)

    print(f"Bumped Lean {old_version} -> {new_version} (githash={githash[:12]}, openssl={openssl_hex}, leantar={leantar_ver})")
    print(f"  lean-toolchain files updated ({len(updated_tc)}): {', '.join(updated_tc)}")
    print(f"  sysroot headers: {', '.join(f'{k}={v}' for k, v in header_status.items())}")
    if header_status.get("lean.h") == "changed" or header_status.get("mimalloc.h") == "changed":
        print("  WARNING: lean.h or mimalloc.h changed — inspect `git diff leap/lean-sysroot/include/lean/`!")
    print(f"  kit-sources recipes updated ({len(added_recipes)}) and verified for all 3 platforms; {platform} GNU libraries verified")
    print(f"  lean-drift.tsv: carried forward {carried} unchanged rows")
    for notice in kernel_notices:
        print(f"  KERNEL NOTICE: {notice}")
    if needs_review:
        print(f"  DRIFT ITEMS NEEDING REVIEW ({len(needs_review)}):", file=sys.stderr)
        for row in needs_review:
            print(f"    {row}", file=sys.stderr)
        return 2
    print("  Next: build new toolchain set, then run `release/bump_lean_version.py tables <SET>`.")
    return 0


def cmd_tables(args: argparse.Namespace) -> int:
    repo = Path(args.repo).resolve()
    version = read_base_version(repo)
    name = f"leanprover--lean4---v{version}"
    stock = stock_toolchain_dir(version)
    if not (stock / "bin/lean").is_file():
        raise Refused(f"stock Lean {version} is not installed at {stock}")
    toolchain_set = Path(args.toolchain_set).resolve()
    if not (toolchain_set / "modules.txt").is_file():
        raise Refused(f"{toolchain_set} is not a toolchain set (missing modules.txt)")
    leap_elab = Path(args.leap_elab).resolve() if args.leap_elab else repo / "leap/target/release/leap-elab"
    if not leap_elab.is_file():
        raise Refused(f"leap-elab binary not found at {leap_elab}")

    abi_path = repo / "release/executable-abi" / f"{name}.tsv"
    loaders_path = repo / "release/executable-loaders" / f"{name}.tsv"
    env = {**os.environ, "LEAP_TOOLCHAIN": str(toolchain_set)}
    res = subprocess.run(
        [str(leap_elab), "executable-abi", version, str(stock), str(loaders_path)],
        env=env,
        check=True,
        stdout=subprocess.PIPE,
        text=True,
    )
    abi_path.write_text(res.stdout)
    print(f"Wrote {abi_path.relative_to(repo)} and {loaders_path.relative_to(repo)}")

    # Diff against any prior RC/patch table on the same X.Y line for quick review.
    maj, minor, _, _ = parse_version(version)
    prefix = f"leanprover--lean4---v{maj}.{minor}."
    for kind, target in (("abi", abi_path), ("loaders", loaders_path)):
        peers = sorted(
            p for p in target.parent.glob(f"{prefix}*.tsv")
            if p.name != target.name and not p.is_symlink()
        )
        if peers:
            prev = peers[-1]
            diff = subprocess.run(["diff", "-u", str(prev), str(target)], stdout=subprocess.PIPE, text=True)
            if diff.returncode == 0:
                print(f"  executable-{kind}: identical to {prev.name}")
            else:
                changed = sum(1 for l in diff.stdout.splitlines() if l.startswith(("+", "-")) and not l.startswith(("+++", "---")))
                print(f"  executable-{kind}: differs from {prev.name} ({changed} changed lines; review required per release/README.md)")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Bump this checkout to a newer Lean version on the same X.Y line.")
    ap.add_argument("--repo", default=str(REPO), help=argparse.SUPPRESS)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_bump = sub.add_parser("bump", help="Update toolchains, patches table, sysroot headers, kit sources, and drift check")
    p_bump.add_argument("new_version", help="Target Lean version on the same X.Y line (e.g. 4.38.0)")
    p_bump.set_defaults(func=cmd_bump)

    p_tables = sub.add_parser("tables", help="Generate release/executable-{abi,loaders} for this checkout's Lean version")
    p_tables.add_argument("toolchain_set", help="Path to the built LEAP_TOOLCHAIN set for the new Lean version")
    p_tables.add_argument("leap_elab", nargs="?", default=None, help="Path to leap-elab binary (default: leap/target/release/leap-elab)")
    p_tables.set_defaults(func=cmd_tables)

    args = ap.parse_args(argv)
    try:
        return args.func(args)
    except Refused as e:
        print(f"bump_lean_version.py: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
