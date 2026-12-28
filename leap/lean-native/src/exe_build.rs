//! Build, cache, archive, and link standalone native executables through bundled LLVM (`opt`, `llc`,
//! `llvm-ar`, `rust-lld`) targeting stock Lean's runtime (`libleanrt.a` + `libleancpp.a`) or
//! an explicit custom runtime archive (`#![forbid(unsafe_code)]`).
#![forbid(unsafe_code)]

use crate::exe::emit_exe_module_units;
use crate::exe_meta::{ExeModuleInfo, ExeWorld};
use lean_rt::native::hex;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
const EXE_OPT: &[&str] = &["-O3", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64"];
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
const EXE_LLC: &[&str] = &[
    "-O3",
    "-mtriple=x86_64-unknown-linux-gnu",
    "-mcpu=x86-64",
    "-relocation-model=pic",
    "-function-sections",
    "-data-sections",
    "-filetype=obj",
];

#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
const EXE_OPT: &[&str] = &["-O3", "-mtriple=aarch64-unknown-linux-gnu", "-mcpu=generic"];
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
const EXE_LLC: &[&str] = &[
    "-O3",
    "-mtriple=aarch64-unknown-linux-gnu",
    "-mcpu=generic",
    "-relocation-model=pic",
    "-function-sections",
    "-data-sections",
    "-filetype=obj",
];

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
const EXE_OPT: &[&str] = &["-O3", "-mtriple=arm64-apple-macosx11.0", "-mcpu=apple-m1"];
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
const EXE_LLC: &[&str] = &[
    "-O3",
    "-mtriple=arm64-apple-macosx11.0",
    "-mcpu=apple-m1",
    "-relocation-model=pic",
    "-function-sections",
    "-data-sections",
    "-filetype=obj",
];

pub fn exe_compiler_id() -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(include_bytes!("exe.rs"));
    h.update(include_bytes!("exe_lean_h.rs"));
    h.update(include_bytes!("exe_build.rs"));
    h.update(include_bytes!("exe_meta.rs"));
    h.update(EXE_OPT.join(" ").as_bytes());
    h.update(EXE_LLC.join(" ").as_bytes());
    h.update(env!("LEAP_LLVM_VERSION").as_bytes());
    *h.finalize().as_bytes()
}

pub struct CompileStats {
    pub total_modules: usize,
    pub compiled_modules: usize,
    pub emit_ll_ms: u64,
    pub compile_o_ms: u64,
    pub total_ll_bytes: usize,
}

/// Emit and compile a batch of modules into cached `.o` files under `cache_dir/objects/`.
pub fn compile_exe_modules(
    modules: &[ExeModuleInfo<'_>],
    world: &ExeWorld,
    cache_dir: &Path,
) -> Result<(Vec<PathBuf>, CompileStats), String> {
    let objects_dir = cache_dir.join("objects");
    let work_dir = cache_dir.join("work");
    std::fs::create_dir_all(&objects_dir).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(&work_dir).map_err(|e| e.to_string())?;

    let id = exe_compiler_id();
    let bin = crate::tools();

    let t_emit = std::time::Instant::now();
    let mut objects = Vec::with_capacity(modules.len());
    let mut jobs: Vec<(String, PathBuf, PathBuf)> = Vec::new();
    let mut total_ll_bytes = 0usize;

    let mut world_abi_hasher = blake3::Hasher::new();
    world.hash_global_abi(&mut world_abi_hasher);
    let world_abi_hash = *world_abi_hasher.finalize().as_bytes();

    for m in modules {
        let units = emit_exe_module_units(m, world);
        for (suffix, ll) in units {
            total_ll_bytes += ll.len();
            let mut h = blake3::Hasher::new();
            h.update(&id);
            h.update(&world_abi_hash);
            m.hash_meta(&mut h);
            h.update(suffix.as_bytes());
            h.update(ll.as_bytes());
            let key = hex(&h.finalize().as_bytes()[..16]);
            let obj = objects_dir.join(format!("{key}.o"));
            if !crate::used(&obj) {
                let ll_path = work_dir.join(format!("{key}-{}.ll", std::process::id()));
                std::fs::write(&ll_path, &ll).map_err(|e| e.to_string())?;
                jobs.push((format!("{}{suffix}", m.module_name), ll_path, obj.clone()));
            }
            objects.push(obj);
        }
    }
    let emit_ll_ms = t_emit.elapsed().as_millis() as u64;

    let t_comp = std::time::Instant::now();
    let compiled_modules = jobs.len();
    let jobs = std::sync::Mutex::new(jobs);
    let failed = std::sync::Mutex::new(Vec::<String>::new());
    let workers = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .min(compiled_modules.max(1));

    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let Some((name, ll_path, obj_path)) = jobs.lock().unwrap().pop() else {
                    break;
                };
                if let Err(e) = compile_ll_to_o(&bin, &ll_path, &obj_path) {
                    failed.lock().unwrap().push(format!("{name}: {e}"));
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    if !failed.is_empty() {
        return Err(failed.join("\n"));
    }
    let compile_o_ms = t_comp.elapsed().as_millis() as u64;

    Ok((
        objects,
        CompileStats {
            total_modules: modules.len(),
            compiled_modules,
            emit_ll_ms,
            compile_o_ms,
            total_ll_bytes,
        },
    ))
}

/// Compile a raw LLVM IR string directly into an object file at `obj`.
pub fn compile_raw_ll(ll_text: &str, obj: &Path, work_dir: &Path) -> Result<(), String> {
    std::fs::create_dir_all(work_dir).map_err(|e| e.to_string())?;
    let ll = work_dir.join(format!("raw-{}.ll", std::process::id()));
    std::fs::write(&ll, ll_text).map_err(|e| e.to_string())?;
    let bin = crate::tools();
    compile_ll_to_o(&bin, &ll, obj)
}

fn compile_ll_to_o(bin: &Path, ll: &Path, obj: &Path) -> Result<(), String> {
    let bc = ll.with_extension("bc");
    let tmp = obj.with_extension(format!("o.tmp{}", std::process::id()));
    crate::run(Command::new(bin.join("opt")).args(EXE_OPT).arg(ll).arg("-o").arg(&bc))?;
    crate::run(Command::new(bin.join("llc")).args(EXE_LLC).arg(&bc).arg("-o").arg(&tmp))?;
    std::fs::rename(&tmp, obj).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&bc);
    let _ = std::fs::remove_file(ll);
    Ok(())
}

/// Archive `.o` files into a static library `.a` using bundled `llvm-ar` (or system `ar`).
pub fn archive_objects(objects: &[PathBuf], archive: &Path) -> Result<(), String> {
    let bin = crate::tools();
    let ar = if bin.join("llvm-ar").is_file() {
        bin.join("llvm-ar")
    } else {
        PathBuf::from("ar")
    };
    let tmp = archive.with_extension(format!("a.tmp{}", std::process::id()));
    let _ = std::fs::remove_file(&tmp);
    let rsp = archive.with_extension(format!("ar.rsp.{}", std::process::id()));
    let mut rsp_body = String::new();
    for o in objects {
        rsp_body.push_str(&o.to_string_lossy());
        rsp_body.push('\n');
    }
    std::fs::write(&rsp, rsp_body).map_err(|e| e.to_string())?;
    let res = crate::run(
        Command::new(&ar)
            .args(["rcs"])
            .arg(&tmp)
            .arg(format!("@{}", rsp.display())),
    );
    let _ = std::fs::remove_file(&rsp);
    res?;
    std::fs::rename(&tmp, archive).map_err(|e| e.to_string())?;
    Ok(())
}

fn cc_file(name: &str) -> Result<PathBuf, String> {
    let out = Command::new("cc")
        .arg(format!("-print-file-name={name}"))
        .output()
        .map_err(|e| format!("cc -print-file-name={name}: {e}"))?;
    if !out.status.success() {
        return Err(format!("cc -print-file-name={name} failed"));
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    let p = PathBuf::from(&s);
    if !p.is_file() {
        return Err(format!("could not locate {name} (got '{s}')"));
    }
    Ok(p)
}

#[cfg(target_os = "linux")]
fn self_pt_interp() -> Option<String> {
    let bytes = std::fs::read("/proc/self/exe").ok()?;
    if bytes.len() < 64 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 || bytes[5] != 1 {
        return None;
    }
    let phoff = u64::from_le_bytes(bytes[32..40].try_into().ok()?) as usize;
    let phentsize = u16::from_le_bytes(bytes[54..56].try_into().ok()?) as usize;
    let phnum = u16::from_le_bytes(bytes[56..58].try_into().ok()?) as usize;
    for i in 0..phnum {
        let off = phoff.checked_add(i.checked_mul(phentsize)?)?;
        if off + 40 > bytes.len() {
            break;
        }
        let p_type = u32::from_le_bytes(bytes[off..off + 4].try_into().ok()?);
        if p_type == 3 {
            let p_offset = u64::from_le_bytes(bytes[off + 8..off + 16].try_into().ok()?) as usize;
            let p_filesz = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().ok()?) as usize;
            let raw = bytes.get(p_offset..p_offset.checked_add(p_filesz)?)?;
            let nul = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
            return std::str::from_utf8(&raw[..nul]).ok().map(str::to_owned);
        }
    }
    None
}

#[cfg(target_os = "linux")]
fn linux_dyn_linker() -> String {
    #[cfg(target_arch = "x86_64")]
    let default = "/lib64/ld-linux-x86-64.so.2";
    #[cfg(target_arch = "aarch64")]
    let default = "/lib/ld-linux-aarch64.so.1";
    if Path::new(default).exists() {
        return default.to_owned();
    }
    self_pt_interp().unwrap_or_else(|| default.to_owned())
}

/// Link options for `link_executable`.
#[derive(Clone, Debug, Default)]
pub struct LinkOptions<'a> {
    pub sysroot: Option<&'a Path>,
    /// Export dynamic symbols (`--export-dynamic` / `-export_dynamic`) for `supportInterpreter`.
    pub export_dynamic: bool,
}

/// Collect stock runtime/support archive paths from a Lean toolchain or executable kit directory.
///
/// Order matches stock `Lean.Compiler.FFI.getBuiltinLinkerFlags (linkStatic := true)`, omitting
/// `libLean.a`, `libLake.a`, `libleancpp.a`, `libStd.a` unless requested.
pub fn stock_runtime_archives(
    stock_root: &Path,
    need_std: bool,
    need_lean: bool,
    need_lake: bool,
    include_stock_init: bool,
) -> Result<Vec<PathBuf>, String> {
    let lib = stock_root.join("lib");
    let lib_lean = lib.join("lean");
    let req = |p: PathBuf| -> Result<PathBuf, String> {
        if p.is_file() {
            Ok(p)
        } else {
            Err(format!("missing stock archive {}", p.display()))
        }
    };
    let mut out = Vec::new();
    if need_lake {
        out.push(req(lib_lean.join("libLake.a"))?);
    }
    if need_lean {
        out.push(req(lib_lean.join("libleancpp.a"))?);
        out.push(req(lib_lean.join("libLean.a"))?);
        let export_a = lib_lean.join("libLeanExport.a");
        if export_a.is_file() {
            out.push(export_a);
        }
    }
    if need_std || need_lean || need_lake {
        out.push(req(lib_lean.join("libStd.a"))?);
    }
    if include_stock_init {
        out.push(req(lib_lean.join("libInit.a"))?);
    }
    out.push(req(lib_lean.join("libleanrt.a"))?);
    for opt_name in ["libcadical.a"] {
        let p = lib_lean.join(opt_name);
        if p.is_file() {
            out.push(p);
        }
    }
    for name in ["libgmp.a", "libuv.a", "libssl.a", "libcrypto.a"] {
        let p = lib.join(name);
        if p.is_file() {
            out.push(p);
        }
    }
    #[cfg(target_os = "linux")]
    for name in ["libc++.a", "libc++abi.a", "libunwind.a"] {
        let p = lib.join(name);
        if p.is_file() {
            out.push(p);
        }
    }
    Ok(out)
}

#[cfg(target_os = "linux")]
fn find_sysroot_file(sr: &Path, name: &str) -> Option<PathBuf> {
    let direct = sr.join(name);
    if direct.is_file() {
        return Some(direct);
    }
    let clang_dir = sr.join("clang");
    if let Ok(vers) = std::fs::read_dir(&clang_dir) {
        for v in vers.flatten() {
            let lib_dir = v.path().join("lib");
            if let Ok(triples) = std::fs::read_dir(&lib_dir) {
                for t in triples.flatten() {
                    let cand = t.path().join(name);
                    if cand.is_file() {
                        return Some(cand);
                    }
                }
            }
        }
    }
    None
}

/// Link project `.o` files, core `.a` archives, runtime `.a` archives, and optional user `.o`/`.a`
/// into a standalone native executable using bundled `rust-lld`.
pub fn link_executable(
    project_objs: &[PathBuf],
    core_archives: &[PathBuf],
    runtime_libs: &[PathBuf],
    extra_inputs: &[PathBuf],
    opts: &LinkOptions<'_>,
    output: &Path,
) -> Result<(), String> {
    let bin = crate::tools();
    let lld = bin.join("rust-lld");
    let tmp = output.with_extension(format!("tmp.{}", std::process::id()));
    if let Some(parent) = output.parent() {
        std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }

    #[cfg(target_os = "linux")]
    {
        let dyn_linker = linux_dyn_linker();
        let mut cmd = Command::new(&lld);
        cmd.args([
            "-flavor",
            "gnu",
            "-pie",
            "--eh-frame-hdr",
            "--gc-sections",
            "-dynamic-linker",
            &dyn_linker,
        ]);
        if opts.export_dynamic {
            cmd.arg("--export-dynamic");
        }
        cmd.arg("-o").arg(&tmp);

        if let Some(sr) = opts.sysroot {
            let scrt1 = sr.join("Scrt1.o");
            let crti = sr.join("crti.o");
            let crtbegin = find_sysroot_file(sr, "clang_rt.crtbegin.o")
                .ok_or_else(|| format!("missing clang_rt.crtbegin.o under {}", sr.display()))?;
            let crtend = find_sysroot_file(sr, "clang_rt.crtend.o")
                .ok_or_else(|| format!("missing clang_rt.crtend.o under {}", sr.display()))?;
            let crtn = sr.join("crtn.o");
            let glibc = sr.join("glibc");
            let builtins = find_sysroot_file(sr, "libclang_rt.builtins.a");
            let unwind = sr.join("libunwind.a");
            let libc_nonshared = glibc.join("libc_nonshared.a");
            let libpthread_nonshared = glibc.join("libpthread_nonshared.a");
            cmd.arg(&scrt1)
                .arg(&crti)
                .arg(&crtbegin)
                .arg(format!("-L{}", glibc.display()))
                .arg(format!("-L{}", sr.display()))
                .args(project_objs)
                .args(extra_inputs)
                .arg("--start-group")
                .args(core_archives)
                .args(runtime_libs);
            if let Some(ref b) = builtins {
                cmd.arg(b);
            }
            if unwind.is_file() && !runtime_libs.contains(&unwind) {
                cmd.arg(&unwind);
            }
            cmd.arg("--end-group")
                .args(["-lm", "-lpthread", "-ldl", "-lrt", "-lc"]);
            if libc_nonshared.is_file() {
                cmd.arg(&libc_nonshared);
            }
            if glibc.join("ld.so").is_file() {
                cmd.args(["--as-needed", "-l:ld.so", "--no-as-needed"]);
            }
            if libpthread_nonshared.is_file() {
                cmd.arg(&libpthread_nonshared);
            }
            cmd.arg(&crtend).arg(&crtn);
        } else {
            let scrt1 = cc_file("Scrt1.o")?;
            let crti = cc_file("crti.o")?;
            let crtbegin = cc_file("crtbeginS.o")?;
            let crtend = cc_file("crtendS.o")?;
            let crtn = cc_file("crtn.o")?;
            let libgcc_dir = crtbegin
                .parent()
                .ok_or_else(|| "crtbeginS.o has no parent".to_owned())?;
            let syslib_dir = crti
                .parent()
                .ok_or_else(|| "crti.o has no parent".to_owned())?;
            cmd.arg(&scrt1)
                .arg(&crti)
                .arg(&crtbegin)
                .arg(format!("-L{}", libgcc_dir.display()))
                .arg(format!("-L{}", syslib_dir.display()))
                .args(project_objs)
                .args(extra_inputs)
                .arg("--start-group")
                .args(core_archives)
                .args(runtime_libs)
                .arg("--end-group")
                .args(["-lm", "-lpthread", "-ldl", "-lgcc_s", "-lc", "-lgcc_s"])
                .arg(&crtend)
                .arg(&crtn);
        }
        crate::run(&mut cmd)?;
    }

    #[cfg(target_os = "macos")]
    {
        let sdk = std::env::var("SDKROOT").unwrap_or_else(|_| {
            Command::new("xcrun")
                .args(["--sdk", "macosx", "--show-sdk-path"])
                .output()
                .ok()
                .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
                .unwrap_or_default()
        });
        let sdk_ver = Command::new("xcrun")
            .args(["--sdk", "macosx", "--show-sdk-version"])
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "14.0".to_owned());
        let mut cmd = Command::new(&lld);
        cmd.args([
            "-flavor",
            "darwin",
            "-arch",
            "arm64",
            "-platform_version",
            "macos",
            "11.0",
            &sdk_ver,
            "-dead_strip",
            "-syslibroot",
            &sdk,
        ]);
        if opts.export_dynamic {
            cmd.arg("-export_dynamic");
        }
        cmd.arg("-o")
            .arg(&tmp)
            .args(project_objs)
            .args(extra_inputs)
            .args(core_archives)
            .args(runtime_libs)
            .args(["-lc++", "-lSystem"]);
        crate::run(&mut cmd)?;
    }

    std::fs::rename(&tmp, output).map_err(|e| e.to_string())?;
    Ok(())
}
