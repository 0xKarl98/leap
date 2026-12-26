# Source code of the GNU libraries in leap's kits for native executables

The kits `leap-kit-TAG-PATCH-PLATFORM.tar.zst` of the release `TAG` contain GNU libraries that stock Lean's toolchain brings: the GNU C Library, GCC's libgcc_s and libatomic, and GNU MP. leap changes none of them. This archive has their complete source for one platform: the original source archives, the patches, and the recipes and scripts Lean's own release built and installed them with. All files are unmodified downloads. `sources.tsv` has the address and the SHA-256 of each one, and `libraries.tsv` the SHA-256 of each library file these are the source of.

| Library | Version | Files in the kit | Source | Recipe and patches in Nixpkgs |
|---|---|---|---|---|
| The GNU C Library | 2.26 on x86-64, 2.27 on aarch64 | `lib/glibc/`, `lib/*crt*.o` | `glibc-*.tar.xz` | `pkgs/development/libraries/glibc/` |
| GCC's libgcc_s and libatomic | 7.3.0 on x86-64, 7.4.0 on aarch64 | `lib/libgcc_s*`, `lib/libatomic*` | `gcc-*.tar.xz` | `pkgs/development/compilers/gcc/7/` |
| GNU MP | 6.3.0 | `lib/libgmp.a` | `gmp-6.3.0.tar.bz2` | `pkgs/development/libraries/gmp/6.x.nix`, with the changes in Lean's `flake.nix` (`gmpForDist`) |

- `nixpkgs-*/nixexprs.tar.xz` is the release of Nixpkgs with which Lean builds these libraries: 18.03 on x86-64 (`nixpkgs-older` in `flake.nix`) and 19.03 on aarch64 (`nixpkgs-old`). It has the build recipes, the compiler they use, and the patches. The one patch that a recipe of these libraries downloads, `locale-C.diff` for the GNU C Library on aarch64, is beside it.
- `lean-X.Y.Z/` has the files of Lean's repository, at the tag of each Lean version the release has a kit for: `flake.nix` with the choice of versions and Lean's changes, `flake.lock` with the exact Nixpkgs releases, and `script/prepare-llvm-linux.sh`, which strips the libraries and copies them into Lean's toolchain, from which the kit takes them.

Each library's license texts are in its source archive, and in the kit.
