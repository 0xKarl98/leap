//! Kernel-owned producer and loader for bootstrap dependency images and in-memory frozen bases.
//!
//! `write_bootstrap` records a committed module-artifact replay; `load_bootstrap_mapped`
//! validates and maps it back without per-object decoding at load time.
//! `freeze` and `thaw` keep the same base state in memory across sessions.
//! Images are trusted local state, not an untrusted input format.
use crate::{
    env::{Decl, Hints, Identity, Kind, NameKey, Rule},
    flat::{self, Image, *},
    parse::{
        Input,
        artifact::{
            Digest, decode_bootstrap_registry, encode_bootstrap_registry_head,
            stream_bootstrap_modules,
        },
    },
    storage::{PageRecord, StableHash, table},
    term::{Univ, level_record},
};
use num_bigint::BigUint;
use std::{
    fs::{self, File, OpenOptions},
    io::{self, BufWriter, Seek, Write},
    num::NonZeroUsize,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, PoisonError},
};

#[path = "snapshot/decode.rs"]
mod decode;
#[path = "snapshot/encode.rs"]
mod encode;
#[path = "snapshot/pages.rs"]
mod pages;
#[path = "snapshot/thaw.rs"]
mod thaw;
use encode::encode;
use thaw::from_image;
pub use thaw::{Frozen, freeze, thaw};
pub(crate) use thaw::refused;

/// The base file path for `export` keyed by this kernel build's ABI fingerprint,
/// so binaries of different kernel builds keep separate images.
pub fn path(export: &Path) -> PathBuf {
    let mut path = export.as_os_str().to_os_string();
    path.push(".kernelbase-");
    path.push(env!("KERNEL_BASE_ABI"));
    PathBuf::from(path)
}

/// Encode `input` into a fresh temporary file beside `destination`, synced to disk and not yet renamed into place.
fn write_staged(
    destination: &Path,
    input: &Input,
    bootstrap: &[u8],
    sections: &[(u32, Digest)],
    source: (u64, u64),
) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    #[cfg(test)]
    tests::on_staged_created();
    let file = match encode(input, bootstrap, sections, source, BufWriter::with_capacity(1 << 22, file)) {
        Ok(writer) => match writer.into_inner() {
            Ok(file) => file,
            Err(error) => return Err(staged.discard(error.into_error())),
        },
        Err(error) => return Err(staged.discard(error)),
    };
    if let Err(error) = file.sync_all() {
        return Err(staged.discard(error));
    }
    Ok(staged)
}

/// The temporary file of a base being written: renamed into place when the write succeeds, and on every error after
/// its creation an attempt removes it (`discard`), its result ignored. Any unwinding with the stage unsettled drops it,
/// which attempts the same removal.
struct Staged {
    path: PathBuf,
    /// Renamed into place or discarded.
    settled: bool,
}

impl Staged {
    /// A new temporary file beside `destination`, named for this process.
    fn create(destination: &Path) -> io::Result<(Staged, File)> {
        let mut temp = destination.as_os_str().to_os_string();
        temp.push(format!(".{}.tmp", std::process::id()));
        let path = PathBuf::from(temp);
        let file = OpenOptions::new().write(true).create_new(true).open(&path)?;
        Ok((Staged { path, settled: false }, file))
    }

    /// Rename the temporary file into place at `destination`, removing it if that fails.
    fn rename(mut self, destination: &Path) -> io::Result<()> {
        if let Err(error) = fs::rename(&self.path, destination) {
            return Err(self.discard(error));
        }
        self.settled = true;
        Ok(())
    }

    /// Attempt to remove the temporary file after `error`, which is returned whatever the removal gives.
    fn discard(mut self, error: io::Error) -> io::Error {
        let _ = fs::remove_file(&self.path);
        self.settled = true;
        error
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        if !self.settled {
            let _ = fs::remove_file(&self.path);
        }
    }
}

/// The bytes of a base file, for [`load_bootstrap_mapped`]: an 8-byte aligned mapping
/// of the image file that does not change while the input lives.
pub(crate) type Backing = flat::Backing;

const BOOTSTRAP_SOURCE: (u64, u64) = (0, 0);

/// Process-wide lock serializing the file-producing region of [`write_bootstrap`],
/// preventing another call in the same process from creating, writing, renaming, or removing
/// a path that aliases an active staging file.
static STAGING_LOCK: Mutex<()> = Mutex::new(());

/// Save the committed dependency replay at `destination`.
/// `input` is a fresh kernel populated by importing `sections` in order.
/// Each section is identified by its caller module index and content hash.
pub fn write_bootstrap(
    input: &Input,
    destination: &Path,
    sections: &[(u32, Digest)],
    toolchain: Digest,
) -> io::Result<()> {
    input.ensure_quiescent()?;
    let registry = match encode_bootstrap_registry_head(input, sections, toolchain) {
        Ok(registry) => registry,
        Err(error) => return Err(thaw::refused(&error.to_string())),
    };
    let guard = STAGING_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let result = match write_staged(destination, input, &registry, sections, BOOTSTRAP_SOURCE) {
        Ok(staged) => staged.rename(destination),
        Err(error) => Err(error),
    };
    crate::storage::page_cache::unlock(guard);
    result
}

/// An image's hash tables of its names, by their keys and by how they are shown (its sections `NAME_TABLE` and `DISPLAY_TABLE`), made of its
/// sections of names and of bytes (`NAMES`, `BYTES`), each given in two parts that follow each other: as [`write_bootstrap`] writes them, so that
/// an image can be sent without them. None for sections of no image, which a part cuts within a name or a string. They need not be those of an
/// image that was written here: the time is bounded by their size.
pub fn name_tables(names: [&[u8]; 2], bytes: [&[u8]; 2]) -> Option<[Vec<u64>; 2]> {
    // An image has each string once, for the record that has it.
    let mut left = bytes[0].len().checked_add(bytes[1].len())?;
    let mut part = |at: &[u32]| -> Option<&[u8]> {
        let (at, len) = (usize::try_from(u64::from(at[0]) | u64::from(at[1]) << 32).ok()?, at[2] as usize);
        left = left.checked_sub(len)?;
        match at.checked_sub(bytes[0].len()) {
            None => bytes[0].get(at..at.checked_add(len)?),
            Some(at) => bytes[1].get(at..at.checked_add(len)?),
        }
    };
    let count: usize = names.iter().map(|part| part.len() / 32).sum();
    let (mut keys, mut displays) = (Vec::with_capacity(count), Vec::with_capacity(count));
    for part_of in names {
        if part_of.len() % 32 != 0 { return None; }
        for record in part_of.chunks_exact(32) {
            let word = |i: usize| u32::from_le_bytes(record[4 * i..4 * i + 4].try_into().expect("4 bytes"));
            let words: [u32; 8] = std::array::from_fn(word);
            let component = part(&words[2..5])?;
            let key = match words[0] {
                0 => NameKey::Root,
                1 => NameKey::Str(words[1], std::str::from_utf8(component).ok()?.into()),
                2 => NameKey::Num(words[1], BigUint::from_bytes_le(component)),
                _ => return None,
            };
            keys.push(key.stable_hash());
            displays.push(std::str::from_utf8(part(&words[5..8])?).ok()?.stable_hash());
        }
    }
    // Half the slots are free: a name of a real image passes fewer than one taken slot on average.
    let probes = count.checked_mul(16)?.checked_add(1024)?;
    Some([crate::storage::table_within(&keys, probes)?, crate::storage::table_within(&displays, probes)?])
}

/// Load a recorded dependency replay from its immutable mapping and check its
/// registry against the expected ordered replay and toolchain.
pub fn load_bootstrap_mapped(
    backing: Backing,
    sections: &[(u32, Digest)],
    toolchain: Digest,
    threads: NonZeroUsize,
) -> io::Result<Input> {
    let image = Image::load(backing, BOOTSTRAP_SOURCE)?;
    let mut input = from_image(image.clone(), threads)?;
    if let Err(error) = decode_bootstrap_registry(&mut input, &image, sections, toolchain) {
        return Err(flat::bad(&error.to_string()));
    }
    if let Err(error) = input.check_quotient_members() {
        return Err(flat::bad(&error.to_string()));
    }
    Ok(input)
}

/// An import root's input ([`Input::new_root`]'s kind): the recorded dependency replay at its immutable mapping, as
/// [`load_bootstrap_mapped`] loads it, for the declarations a running Lean program adds to an environment of its own
/// imports. It publishes nothing.
pub fn load_bootstrap_mapped_root(
    backing: Backing,
    sections: &[(u32, Digest)],
    toolchain: Digest,
    threads: NonZeroUsize,
) -> io::Result<Input> {
    load_bootstrap_mapped(backing, sections, toolchain, threads).map(Input::into_root)
}

#[cfg(test)]
include!("../tests/unit/snapshot.rs");
