//! The dynamic symbols of an ELF library, read from its file.
#![forbid(unsafe_code)]

use std::os::unix::fs::FileExt;

fn number<const N: usize>(bytes: &[u8], at: usize) -> Option<u64> {
    let mut word = [0; 8];
    word[..N].copy_from_slice(bytes.get(at..at + N)?);
    Some(u64::from_le_bytes(word))
}

/// The symbols that the 64-bit little-endian library `path` needs from others, but for weak ones; none when it isn't such a
/// file.
pub fn undefined_symbols(path: &std::path::Path) -> Option<Vec<String>> {
    const SYMBOLS: u64 = 11; // SHT_DYNSYM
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
    let dynamic = (0..count).filter_map(section).find(|s| number::<4>(s, 4) == Some(SYMBOLS))?;
    let (symbols, names) = (contents(dynamic)?, contents(section(number::<4>(dynamic, 40)?)?)?);
    Some(symbols.chunks_exact(24).filter(|s| s[6..8] == [0, 0] && s[4] >> 4 != WEAK).filter_map(|s| {
        let name = names.get(usize::try_from(number::<4>(s, 0)?).ok()?..)?.split(|&b| b == 0).next()?;
        (!name.is_empty()).then(|| String::from_utf8_lossy(name).into_owned())
    }).collect())
}
