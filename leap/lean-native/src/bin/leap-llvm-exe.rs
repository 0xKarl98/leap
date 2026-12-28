//! Standalone direct-LLVM executable builder (`leap-llvm-exe`).
//!
//! Reads `.ir`/`.olean` closures via `lean_rt::images::Images`, extracts per-module compiler
//! metadata (`ExeMeta`), compiles user modules (and optionally `Init`/`Std` core layers) directly
//! to LLVM IR via `lean_native::exe`, optimizes with bundled `opt -O3` + `llc -O3`, and links a
//! standalone native executable with bundled `rust-lld` against stock Lean's libraries (default
//! mode: `--stock-toolchain <DIR>`) or an explicit runtime archive (`--runtime <LIB>`).
#![forbid(unsafe_code)]

use lean_native::exe_build::{
    LinkOptions, archive_objects, compile_exe_modules, exe_compiler_id, link_executable,
    stock_runtime_archives,
};
use lean_native::exe_meta::{ExeModuleInfo, extract_exe_program};
use lean_rt::images::Images;
use lean_rt::native::hex;
use lean_rt::obj::Obj;
use lean_rt::views::Name;
use std::path::PathBuf;

#[derive(Clone, Copy, PartialEq, Eq)]
enum CoreLayer {
    Init,
    Std,
    Lean,
    Lake,
}

fn core_layer(name: &str) -> Option<CoreLayer> {
    if name == "Init" || name.starts_with("Init.") {
        Some(CoreLayer::Init)
    } else if name == "Std" || name.starts_with("Std.") {
        Some(CoreLayer::Std)
    } else if name == "Lean" || name.starts_with("Lean.") {
        Some(CoreLayer::Lean)
    } else if name == "Lake" || name.starts_with("Lake.") {
        Some(CoreLayer::Lake)
    } else {
        None
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut search: Vec<PathBuf> = Vec::new();
    let mut root_mod: Option<String> = None;
    let mut stock_toolchain: Option<PathBuf> = None;
    let mut runtime_lib: Option<PathBuf> = None;
    let mut compile_core_init = false;
    let mut compile_core_std = false;
    let mut cache_dir: Option<PathBuf> = None;
    let mut out_bin: Option<PathBuf> = None;
    let mut extra_inputs: Vec<PathBuf> = Vec::new();
    let mut sysroot: Option<PathBuf> = None;
    let mut force_ret_u32: Option<bool> = None;
    let mut support_interpreter = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--search" => {
                search.push(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--root" => {
                root_mod = Some(args[i + 1].clone());
                i += 2;
            }
            "--stock-toolchain" => {
                stock_toolchain = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--runtime" => {
                runtime_lib = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--compile-core" => {
                for tok in args[i + 1].split(',') {
                    match tok.trim() {
                        "" | "none" => {}
                        "init" => compile_core_init = true,
                        "std" => compile_core_std = true,
                        other => {
                            eprintln!("unsupported --compile-core layer: {other} (expected none, init, std)");
                            std::process::exit(2);
                        }
                    }
                }
                i += 2;
            }
            "--cache" => {
                cache_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--out" => {
                out_bin = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--extra" => {
                extra_inputs.push(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--sysroot" => {
                sysroot = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--ret-u32" => {
                force_ret_u32 = Some(true);
                i += 1;
            }
            "--support-interpreter" => {
                support_interpreter = true;
                i += 1;
            }
            other => {
                eprintln!("unknown argument: {other}");
                std::process::exit(2);
            }
        }
    }

    let root_mod = root_mod.expect("--root required");
    let cache_dir = cache_dir.expect("--cache required");
    let out_bin = out_bin.expect("--out required");
    if stock_toolchain.is_none() && runtime_lib.is_none() {
        eprintln!("either --stock-toolchain or --runtime is required");
        std::process::exit(2);
    }
    if runtime_lib.is_some() && stock_toolchain.is_none() {
        compile_core_init = true;
        compile_core_std = true;
    }

    let t_total = std::time::Instant::now();
    let root_name = Obj::<Name>::of_str(&root_mod).persist();
    let images = Images::imported(search.clone(), &[root_name], &mut |_| None)
        .unwrap_or_else(|e| panic!("Images::imported({root_mod}): {e}"));

    let (mut world, all_mods) = extract_exe_program(&images, &root_mod, force_ret_u32);
    world.support_interpreter = support_interpreter;

    let mut has_init = false;
    let mut has_std = false;
    let mut has_lean = false;
    let mut has_lake = false;
    let mut init_mods: Vec<ExeModuleInfo<'_>> = Vec::new();
    let mut std_mods: Vec<ExeModuleInfo<'_>> = Vec::new();
    let mut proj_mods: Vec<ExeModuleInfo<'_>> = Vec::new();

    for info in all_mods {
        if info.module_name == root_mod {
            proj_mods.push(info);
            continue;
        }
        match core_layer(&info.module_name) {
            Some(CoreLayer::Init) => {
                has_init = true;
                if compile_core_init {
                    init_mods.push(info);
                } else {
                    world.stock_core_modules.insert(info.module_name);
                }
            }
            Some(CoreLayer::Std) => {
                has_std = true;
                if compile_core_std {
                    std_mods.push(info);
                } else {
                    world.stock_core_modules.insert(info.module_name);
                }
            }
            Some(CoreLayer::Lean) => {
                has_lean = true;
                world.stock_core_modules.insert(info.module_name);
            }
            Some(CoreLayer::Lake) => {
                has_lake = true;
                world.stock_core_modules.insert(info.module_name);
            }
            None => proj_mods.push(info),
        }
    }

    if (has_lean || has_lake) && stock_toolchain.is_none() {
        eprintln!("programs importing Lean/Lake require --stock-toolchain");
        std::process::exit(2);
    }

    let compiler_id = exe_compiler_id();
    let t_core = std::time::Instant::now();
    let mut core_archives: Vec<PathBuf> = Vec::new();
    let mut core_modules_total = 0usize;
    let mut core_compiled = 0usize;

    for (label, mods) in [("Std", &std_mods), ("Init", &init_mods)] {
        if mods.is_empty() {
            continue;
        }
        core_modules_total += mods.len();
        let mut h = blake3::Hasher::new();
        h.update(&compiler_id);
        world.hash_global_abi(&mut h);
        h.update(label.as_bytes());
        for m in mods {
            m.hash_meta(&mut h);
        }
        let key = hex(&h.finalize().as_bytes()[..16]);
        let archive = cache_dir.join("core").join(format!("lib{label}-{key}.a"));
        if !lean_native::used(&archive) {
            std::fs::create_dir_all(archive.parent().unwrap()).unwrap();
            let (objs, cstats) = compile_exe_modules(mods, &world, &cache_dir)
                .unwrap_or_else(|e| panic!("compiling {label} modules: {e}"));
            core_compiled += cstats.compiled_modules;
            archive_objects(&objs, &archive)
                .unwrap_or_else(|e| panic!("archiving {label} modules: {e}"));
        }
        core_archives.push(archive);
    }
    let core_ms = t_core.elapsed().as_millis() as u64;

    let (proj_objs, pstats) = compile_exe_modules(&proj_mods, &world, &cache_dir)
        .unwrap_or_else(|e| panic!("compiling project modules: {e}"));

    let mut runtime_libs: Vec<PathBuf> = Vec::new();
    if let Some(ref rt) = runtime_lib {
        runtime_libs.push(rt.clone());
    } else if let Some(ref tc) = stock_toolchain {
        let libs = stock_runtime_archives(
            tc,
            has_std && !compile_core_std,
            has_lean,
            has_lake,
            has_init && !compile_core_init,
        )
        .unwrap_or_else(|e| panic!("stock runtime archives: {e}"));
        runtime_libs.extend(libs);
    }

    let auto_sysroot = sysroot.or_else(|| {
        stock_toolchain.as_ref().and_then(|tc| {
            let lib = tc.join("lib");
            (lib.join("glibc").is_dir() && lib.join("Scrt1.o").is_file()).then_some(lib)
        })
    });

    let t_link = std::time::Instant::now();
    let link_opts = LinkOptions {
        sysroot: auto_sysroot.as_deref(),
        export_dynamic: support_interpreter,
    };
    if let Err(e) = link_executable(
        &proj_objs,
        &core_archives,
        &runtime_libs,
        &extra_inputs,
        &link_opts,
        &out_bin,
    ) {
        eprintln!("linking {}: {e}", out_bin.display());
        std::process::exit(1);
    }
    let link_ms = t_link.elapsed().as_millis() as u64;
    let exe_bytes = std::fs::metadata(&out_bin).map_or(0, |m| m.len());
    let total_ms = t_total.elapsed().as_millis() as u64;

    println!(
        "{{\"root\":\"{root_mod}\",\"core_modules\":{core_modules_total},\"core_compiled\":{core_compiled},\"core_ms\":{core_ms},\"project_modules\":{},\"project_compiled\":{},\"emit_ll_ms\":{},\"compile_o_ms\":{},\"link_ms\":{link_ms},\"total_ms\":{total_ms},\"exe_bytes\":{exe_bytes}}}",
        pstats.total_modules,
        pstats.compiled_modules,
        pstats.emit_ll_ms,
        pstats.compile_o_ms,
    );
}
