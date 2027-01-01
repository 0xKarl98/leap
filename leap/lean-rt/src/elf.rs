//! What an ELF library needs from others, read from its file.
#![forbid(unsafe_code)]

use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};

pub struct Library {
    /// The symbols that others have to define, but for weak ones.
    pub undefined: Vec<String>,
    /// The libraries it names by their paths, or that are in a directory it names (`DT_RUNPATH`, `DT_RPATH`).
    pub needed: Vec<PathBuf>,
}

fn number<const N: usize>(bytes: &[u8], at: usize) -> Option<u64> {
    let mut word = [0; 8];
    word[..N].copy_from_slice(bytes.get(at..at + N)?);
    Some(u64::from_le_bytes(word))
}

fn text(names: &[u8], at: u64) -> Option<String> {
    let name = names.get(usize::try_from(at).ok()?..)?.split(|&b| b == 0).next()?;
    Some(String::from_utf8_lossy(name).into_owned())
}

impl Library {
    /// None when `path` isn't a 64-bit little-endian ELF library with section headers.
    pub fn read(path: &Path) -> Option<Self> {
        const SYMBOLS: u64 = 11; // SHT_DYNSYM
        const DYNAMIC: u64 = 6; // SHT_DYNAMIC
        const WEAK: u8 = 2; // STB_WEAK
        let file = std::fs::File::open(path).ok()?;
        let size = file.metadata().ok()?.len();
        let read = |offset: u64, len: u64| {
            if offset.checked_add(len)? > size { return None; }
            let mut bytes = vec![0; usize::try_from(len).ok()?];
            file.read_exact_at(&mut bytes, offset).ok()?;
            Some(bytes)
        };
        let header = read(0, 64)?;
        if !header.starts_with(b"\x7fELF\x02\x01") { return None; }
        let (sections, entry, count) = (number::<8>(&header, 40)?, number::<2>(&header, 58)?, number::<2>(&header, 60)?);
        let table = read(sections, entry * count)?;
        let section = |k: u64| table.get(usize::try_from(k * entry).ok()?..)?.get(..64);
        let contents = |section: &[u8]| read(number::<8>(section, 24)?, number::<8>(section, 32)?);
        // A section's entries, and the names that they refer to.
        let named = |kind: u64| {
            let found = (0..count).filter_map(section).find(|s| number::<4>(s, 4) == Some(kind))?;
            Some((contents(found)?, contents(section(number::<4>(found, 40)?)?)?))
        };
        let (symbols, names) = named(SYMBOLS)?;
        let undefined = symbols.chunks_exact(24).filter(|s| s[6..8] == [0, 0] && s[4] >> 4 != WEAK)
            .filter_map(|s| text(&names, number::<4>(s, 0)?)).filter(|name| !name.is_empty()).collect();
        let (dynamic, names) = named(DYNAMIC)?;
        let tagged = |tags: &[u64]| -> Vec<String> {
            dynamic.chunks_exact(16).filter(|d| number::<8>(d, 0).is_some_and(|tag| tags.contains(&tag)))
                .filter_map(|d| text(&names, number::<8>(d, 8)?)).collect()
        };
        let origin = path.parent()?.to_string_lossy();
        let directories: Vec<String> = tagged(&[29, 15]).iter().flat_map(|list| list.split(':'))
            .map(|directory| directory.replace("$ORIGIN", &origin).replace("${ORIGIN}", &origin)).collect();
        let needed = tagged(&[1]).into_iter().filter_map(|name| {
            if name.contains('/') { return Some(PathBuf::from(name)); }
            directories.iter().map(|directory| Path::new(directory).join(&name)).find(|file| file.is_file())
        }).collect();
        Some(Self { undefined, needed })
    }
}
