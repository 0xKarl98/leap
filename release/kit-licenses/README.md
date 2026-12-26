# Third-party software in this kit

The kit has the C compiler, linker, headers and libraries with which leap builds native executables. They are stock Lean's, byte for byte, from its toolchain of the same version, but for `bin/llvm-nm`, which is Rust's. leap links none of them into itself.

| What | Files | License | License text |
|---|---|---|---|
| Lean, CaDiCaL | `include/lean`, `lib/lean` | Apache-2.0; MIT | `../LICENSE`, `../LICENSES` |
| LLVM, Clang, LLD, libc++, libunwind | `bin`, `include/clang`, `lib/clang`, `lib/libLLVM*`, `lib/libclang-cpp*`, `lib/libc++*`, `lib/libunwind*` | Apache-2.0 with LLVM exceptions | `../LICENSES` |
| GNU MP 6.3.0 | `lib/libgmp.a` | LGPL-3.0-or-later (or GPL-2.0-or-later) | `../LICENSES` (LGPL 3), `GPL-3.0.txt` |
| The GNU C Library, 2.26 on x86-64 and 2.27 on aarch64 | `lib/glibc`, `lib/*crt*.o` | LGPL-2.1-or-later and others | `../LICENSES` |
| GCC's libgcc_s and libatomic, 7.3.0 on x86-64 and 7.4.0 on aarch64 | `lib/libgcc_s*`, `lib/libatomic*` | GPL-3.0-or-later with the GCC Runtime Library Exception 3.1 | `GPL-3.0.txt`, `GCC-RUNTIME-LIBRARY-EXCEPTION.txt` |
| OpenSSL | `lib/libssl.a`, `lib/libcrypto.a` | Apache-2.0 | `OpenSSL.txt` |
| libuv | `lib/libuv.a` | MIT and others | `libuv/` |
| zlib 1.2.11 | `lib/libz*` | Zlib | `zlib.txt` |

An executable built with the kit contains parts of these libraries. The GCC Runtime Library Exception lets it be under any license. If it contains GNU MP, the LGPL applies to that part: whoever gets the executable must be able to link it again with a changed GNU MP.

## Source code of the GNU libraries

leap changes none of them. Their source code can be downloaded, at no charge, from:

- GNU MP: <https://gmplib.org/download/gmp/gmp-6.3.0.tar.xz>
- The GNU C Library: <https://ftp.gnu.org/gnu/glibc/glibc-2.26.tar.xz> (x86-64), <https://ftp.gnu.org/gnu/glibc/glibc-2.27.tar.xz> (aarch64)
- GCC: <https://ftp.gnu.org/gnu/gcc/gcc-7.3.0/gcc-7.3.0.tar.xz> (x86-64), <https://ftp.gnu.org/gnu/gcc/gcc-7.4.0/gcc-7.4.0.tar.xz> (aarch64)

Lean builds them by the recipes, with the patches, of Nixpkgs 18.03 (x86-64, <https://releases.nixos.org/nixos/18.03/nixos-18.03.133402.cb0e20d6db9/nixexprs.tar.xz>) and 19.03 (aarch64, <https://releases.nixos.org/nixos/19.03/nixos-19.03.173691.34c7eb7545d/nixexprs.tar.xz>), as `flake.nix` in <https://github.com/leanprover/lean4> says.
