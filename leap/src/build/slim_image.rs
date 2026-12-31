//! A kernel image as a pack carries it (`kernel.slim`): each section without the prefix it shares with the same section
//! of a base image, the toolchain set's kernel image, which a consumer of the same binary has, and the rest of each
//! section byte-transposed by its records where that compresses better, the registry by its columns
//! ([`super::columns::encode_registry`]) and the terms by theirs ([`super::columns::encode_terms`]); the hash tables of the names not at all, as
//! they are made again of the names ([`leap_kernel::snapshot::name_tables`]); the bytes outside the sections (the header and
//! the sections' padding) as they are. [`rebuild`] makes the image again over the same base, which its BLAKE3 names, and
//! checks the image's BLAKE3.
//!
//! The file, little-endian: `MAGIC`, the base's and the image's BLAKE3, the image's length, the number of sections,
//! then per section its offset in the image, its length, its record width, its offset in the base, the length of the
//! prefix taken from there, the form of the rest and its length in the file; then the bytes outside the sections in order, then each
//! section's rest in order.

use std::io::Write;
use std::path::Path;

const MAGIC: &[u8; 16] = b"leap-slim-image3";
/// A flat kernel image's envelope (`kernel/src/flat.rs`): its magic, then its version, hash name, fingerprint, length,
/// stamp, declaration count, section count and file length, then a directory of `(id, width, count, offset)` words.
const IMAGE_MAGIC: &[u8; 8] = b"leapbase";
const DIRECTORY: usize = 88;
const SECTION_COUNT: usize = 72;
/// The forms of a section's rest: as it is, byte-transposed, the registry's or the terms' columns, or nothing, a table of the names.
const PLAIN: usize = 0;
const TRANSPOSED: usize = 1;
const REGISTRY: usize = 2;
const TERMS: usize = 3;
const TABLE: usize = 4;
/// The places in the directory of the registry and the terms (`BOOTSTRAP` and `PACKED_NODES` in `kernel/src/flat.rs`,
/// counted from 0), and the size of a term's row; of the names and the bytes that theirs are among (`NAMES`, `BYTES`), and of the names' tables, by
/// their keys and as they are shown (`NAME_TABLE`, `DISPLAY_TABLE`).
const REGISTRY_SECTION: usize = 19;
const TERMS_SECTION: usize = 0;
const TERM: usize = 16;
const NAMES_SECTION: usize = 7;
const BYTES_SECTION: usize = 10;
const TABLE_SECTIONS: [usize; 2] = [14, 15];
/// The size of a name's row, and the most names of an image whose tables are made here: Mathlib's has a million.
const NAME: usize = 32;
const MOST_NAMES: usize = 1 << 24;
/// The most sections and the most bytes of an image that a pack has, which are fewer than the kernel's format allows: a small slim form can name a
/// large image.
const MOST_SECTIONS: usize = 64;
const MOST_BYTES: usize = 16 << 30;
/// The bytes a section's rest is written out in.
const CHUNK: usize = 1 << 20;

/// A section of an image: its offset, length and record width.
#[derive(Clone, Copy)]
struct Section {
    offset: usize,
    len: usize,
    width: usize,
}

/// The sections of the flat kernel image `image`, in the order of its directory, each inside it after its directory.
fn sections(image: &[u8]) -> Result<Vec<Section>, String> {
    let word = |at: usize| -> Result<u64, String> {
        image.get(at..at + 8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes"))).ok_or_else(|| "a truncated header".to_string())
    };
    if image.get(..8) != Some(IMAGE_MAGIC.as_slice()) { return Err("not a flat kernel image".into()); }
    let count = usize::try_from(word(SECTION_COUNT)?).map_err(|_| "a section count out of range".to_string())?;
    let directory_end = count.checked_mul(32).and_then(|n| n.checked_add(DIRECTORY)).ok_or("a section count out of range")?;
    let mut out = Vec::with_capacity(count);
    for k in 0..count {
        let at = DIRECTORY + 32 * k;
        let (width, n, offset) = (word(at + 8)?, word(at + 16)?, word(at + 24)?);
        let len = width.checked_mul(n).ok_or("a section size out of range")?;
        let (offset, len, width) = (usize::try_from(offset), usize::try_from(len), usize::try_from(width));
        let (Ok(offset), Ok(len), Ok(width)) = (offset, len, width) else { return Err("a section out of range".into()) };
        if width == 0 || offset < directory_end || offset.checked_add(len).is_none_or(|end| end > image.len()) {
            return Err(format!("section {}: out of the image", k + 1));
        }
        out.push(Section { offset, len, width });
    }
    let mut sorted = out.clone();
    sorted.sort_by_key(|s| s.offset);
    if sorted.windows(2).any(|w| w[0].offset + w[0].len > w[1].offset) { return Err("overlapping sections".into()); }
    Ok(out)
}

/// The records of `bytes` (of `width` bytes each) byte-transposed: every record's first byte, then every second byte, ...
fn transpose(bytes: &[u8], width: usize) -> Vec<u8> {
    let n = bytes.len() / width;
    let mut out = Vec::with_capacity(bytes.len());
    for j in 0..width {
        out.extend((0..n).map(|r| bytes[r * width + j]));
    }
    out
}

/// The size of `bytes` compressed as a pack's zstd would at a fast level: what decides whether a section's rest is
/// transposed.
fn compressed_size(bytes: &[u8]) -> Result<u64, String> {
    struct Count(u64);
    impl Write for Count {
        fn write(&mut self, b: &[u8]) -> std::io::Result<usize> { self.0 += b.len() as u64; Ok(b.len()) }
        fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
    }
    let mut encoder = zstd::stream::write::Encoder::new(Count(0), 3).map_err(|e| e.to_string())?;
    encoder.window_log(super::dependency_cache::WINDOW_LOG).map_err(|e| e.to_string())?;
    encoder.write_all(bytes).map_err(|e| e.to_string())?;
    Ok(encoder.finish().map_err(|e| e.to_string())?.0)
}

/// The records of `width` bytes whose transposed bytes are `rest` ([`transpose`]), given to `put` piece after piece.
fn transposed_back(rest: &[u8], width: usize, mut put: impl FnMut(&[u8]) -> Result<(), String>) -> Result<(), String> {
    if width == 0 || rest.len() % width != 0 { return Err("a transposed section of partial records".into()); }
    let n = rest.len() / width;
    let mut buf = Vec::with_capacity(CHUNK);
    for r in 0..n {
        buf.extend((0..width).map(|j| rest[j * n + r]));
        if buf.len() >= CHUNK { put(&buf)?; buf.clear(); }
    }
    put(&buf)
}

fn le_bytes(words: &[u64]) -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() }

/// Write the slim form of the flat kernel image `image` over the base image `base` to `out`.
pub(crate) fn write(image: &[u8], base: &[u8], out: &mut impl Write) -> Result<(), String> {
    let own = sections(image)?;
    let theirs = sections(base)?;
    if image.len() > MOST_BYTES || own.len() > MOST_SECTIONS { return Err(format!("an image of {} bytes in {} sections, more than a pack takes", image.len(), own.len())); }
    if own.len() != theirs.len() { return Err("the image and the toolchain image have different sections".into()); }
    let mut entries = Vec::with_capacity(own.len());
    let mut rests = Vec::with_capacity(own.len());
    let of = |k: usize| own.get(k).map(|s| [&image[s.offset..s.offset + s.len], &[]]);
    let tables = of(NAMES_SECTION).zip(of(BYTES_SECTION)).and_then(|(names, bytes)| leap_kernel::snapshot::name_tables(names, bytes)).map(|tables| tables.map(|t| le_bytes(&t)));
    for (k, (s, b)) in own.iter().zip(&theirs).enumerate() {
        let (mine, from) = (&image[s.offset..s.offset + s.len], &base[b.offset..b.offset + b.len]);
        if let Some(i) = TABLE_SECTIONS.iter().position(|&t| t == k) && tables.as_ref().is_some_and(|tables| tables[i] == mine) {
            entries.push([s.offset, s.len, s.width, b.offset, 0, TABLE, 0]);
            rests.push(Vec::new());
            continue;
        }
        if let Some(columns) = (k == REGISTRY_SECTION).then(|| super::columns::encode_registry(mine)).flatten() {
            entries.push([s.offset, s.len, s.width, b.offset, 0, REGISTRY, columns.len()]);
            rests.push(columns);
            continue;
        }
        let common = mine.iter().zip(from).take_while(|(x, y)| x == y).count();
        let shared = if s.width == b.width { common - common % s.width } else { 0 };
        let rest = &mine[shared..];
        let terms = (k == TERMS_SECTION && s.width == TERM).then(|| u32::try_from(shared / TERM).ok()).flatten()
            .and_then(|first| super::columns::encode_terms(mine, first));
        if let Some(columns) = terms {
            entries.push([s.offset, s.len, s.width, b.offset, shared, TERMS, columns.len()]);
            rests.push(columns);
            continue;
        }
        let transposed = s.width > 1 && !rest.is_empty() && {
            let t = transpose(rest, s.width);
            let better = compressed_size(&t)? < compressed_size(rest)?;
            if better { rests.push(t); }
            better
        };
        if !transposed { rests.push(rest.to_vec()); }
        entries.push([s.offset, s.len, s.width, b.offset, shared, if transposed { TRANSPOSED } else { PLAIN }, rest.len()]);
    }
    let mut by_offset: Vec<Section> = own.clone();
    by_offset.sort_by_key(|s| s.offset);
    let mut outside = Vec::new();
    let mut at = 0;
    for s in &by_offset {
        outside.extend_from_slice(&image[at..s.offset]);
        at = s.offset + s.len;
    }
    outside.extend_from_slice(&image[at..]);
    let w = |out: &mut dyn Write, b: &[u8]| out.write_all(b).map_err(|e| e.to_string());
    w(out, MAGIC)?;
    w(out, blake3::hash(base).as_bytes())?;
    w(out, blake3::hash(image).as_bytes())?;
    w(out, &(image.len() as u64).to_le_bytes())?;
    w(out, &(entries.len() as u64).to_le_bytes())?;
    for e in &entries {
        for v in e { w(out, &(*v as u64).to_le_bytes())?; }
    }
    w(out, &outside)?;
    for r in &rests { w(out, r)?; }
    Ok(())
}

/// The image whose slim form is `slim` ([`write`]), made over the base image `base`, into `out`: refused when `base` is
/// not the base it was made over or the result is not the image it was made of.
pub(crate) fn rebuild(slim: &[u8], base: &[u8], out: &mut impl Write) -> Result<(), String> {
    let mut at = 0usize;
    let mut take = |n: usize| -> Result<&[u8], String> {
        let b = slim.get(at..at.checked_add(n).ok_or("out of range")?).ok_or("a truncated slim image")?;
        at += n;
        Ok(b)
    };
    if take(MAGIC.len())? != MAGIC { return Err("not a slim kernel image".into()); }
    if take(32)? != blake3::hash(base).as_bytes() { return Err("made over another toolchain image than this binary's".into()); }
    let digest: [u8; 32] = take(32)?.try_into().expect("32 bytes");
    let word = |b: &[u8]| usize::try_from(u64::from_le_bytes(b.try_into().expect("8 bytes"))).map_err(|_| "a size out of range".to_string());
    let len = word(take(8)?)?;
    let count = word(take(8)?)?;
    if len > MOST_BYTES || count > MOST_SECTIONS { return Err(format!("an image of {len} bytes in {count} sections")); }
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        let mut e = [0usize; 7];
        for v in &mut e { *v = word(take(8)?)?; }
        entries.push(e);
    }
    let covered = entries.iter().try_fold(0usize, |sum, e| sum.checked_add(e[1])).ok_or("a size out of range")?;
    let outside = take(len.checked_sub(covered).ok_or("sections longer than the image")?)?;
    // Each part of the base is a prefix of one section's: together they are no more than it.
    if entries.iter().try_fold(0usize, |sum, e| sum.checked_add(e[4])).is_none_or(|shared| shared > base.len()) { return Err("more from the toolchain image than it has".into()); }
    let mut order: Vec<usize> = (0..entries.len()).collect();
    order.sort_by_key(|&k| entries[k][0]);
    let mut rests = Vec::with_capacity(entries.len());
    for (k, e) in entries.iter().enumerate() {
        let [_, size, _, _, shared, form, len] = *e;
        let rest = size.checked_sub(shared).ok_or("a prefix longer than its section")?;
        let fits = match form {
            PLAIN | TRANSPOSED => rest == len,
            REGISTRY => k == REGISTRY_SECTION && shared == 0,
            TERMS => k == TERMS_SECTION && shared % TERM == 0,
            TABLE => TABLE_SECTIONS.contains(&k) && shared == 0 && len == 0,
            _ => return Err("an unknown section form".into()),
        };
        if !fits { return Err("a rest of another length or form than its section's".into()); }
        rests.push(take(len)?);
    }
    if at != slim.len() { return Err("trailing bytes".into()); }
    // The names' tables, of the sections of names and bytes.
    let mut tables = None;
    if entries.iter().any(|e| e[5] == TABLE) {
        let section = |k: usize| -> Result<(&[u8], std::borrow::Cow<'_, [u8]>), String> {
            let [_, _, width, base_offset, shared, form, _] = *entries.get(k).ok_or("tables of names without the names")?;
            let shared = base.get(base_offset..base_offset.checked_add(shared).ok_or("out of range")?).ok_or("a prefix outside the toolchain image")?;
            Ok((shared, match form {
                PLAIN => rests[k].into(),
                TRANSPOSED => { let mut rows = Vec::with_capacity(rests[k].len()); transposed_back(rests[k], width, |b| { rows.extend_from_slice(b); Ok(()) })?; rows.into() }
                _ => return Err("names in another form than a slim image has".into()),
            }))
        };
        // Two slots of 8 bytes for each name, up to a power of two: known before anything of their size is made.
        let names = entries.get(NAMES_SECTION).ok_or("tables of names without the names")?[1];
        if names % NAME != 0 || names / NAME > MOST_NAMES { return Err(format!("names of {names} bytes")); }
        let table = 8 * (2 * (names / NAME)).next_power_of_two().max(16);
        if TABLE_SECTIONS.iter().any(|&k| entries.get(k).is_some_and(|e| e[5] == TABLE && e[1] != table)) {
            return Err("tables of names of another size than the names'".into());
        }
        let (names, bytes) = (section(NAMES_SECTION)?, section(BYTES_SECTION)?);
        tables = Some(leap_kernel::snapshot::name_tables([names.0, &names.1], [bytes.0, &bytes.1]).ok_or("names of no image")?);
    }
    let mut hasher = blake3::Hasher::new();
    let mut put = |b: &[u8]| -> Result<(), String> {
        hasher.update(b);
        out.write_all(b).map_err(|e| e.to_string())
    };
    let (mut written, mut from_outside) = (0usize, 0usize);
    for k in order {
        let [offset, size, width, base_offset, shared, form, _] = entries[k];
        let gap = offset.checked_sub(written).ok_or("overlapping sections")?;
        put(outside.get(from_outside..).and_then(|rest| rest.get(..gap)).ok_or("a truncated slim image")?)?;
        from_outside += gap;
        put(base.get(base_offset..base_offset.checked_add(shared).ok_or("out of range")?).ok_or("a prefix outside the toolchain image")?)?;
        let rest = rests[k];
        let mut made = shared;
        let mut put = |b: &[u8]| -> Result<(), String> {
            if b.len() > size - made { return Err("a section past its size".into()); }
            made += b.len();
            put(b)
        };
        match form {
            PLAIN => put(rest)?,
            TRANSPOSED => transposed_back(rest, width, &mut put)?,
            TABLE => {
                let i = TABLE_SECTIONS.iter().position(|&t| t == k).expect("a table's section");
                for some in tables.as_ref().expect("the names' tables")[i].chunks(CHUNK / 8) { put(&le_bytes(some))?; }
            }
            REGISTRY => super::columns::decode_registry(rest, size, &mut put)?,
            TERMS => super::columns::decode_terms(rest, u32::try_from(shared / TERM).map_err(|_| "a term out of range")?, &mut put)?,
            _ => unreachable!("a form of those above"),
        }
        if made != size { return Err("a section short of its size".into()); }
        written = offset.checked_add(size).ok_or("a size out of range")?;
    }
    put(&outside[from_outside..])?;
    if written.checked_add(outside.len() - from_outside) != Some(len) { return Err("not the image's length".into()); }
    if hasher.finalize().as_bytes() != &digest { return Err("not the image it was made of".into()); }
    Ok(())
}

/// [`rebuild`] of the file `slim` over the image file `base` into the new file `out`.
pub(crate) fn rebuild_file(slim: &Path, base: &Path, out: &Path) -> Result<(), String> {
    let map = |p: &Path| std::fs::File::open(p).and_then(|f| crate::artifact::map_immutable(&f)).map_err(|e| format!("{}: {e}", p.display()));
    let (slim, base) = (map(slim)?, map(base)?);
    let file = std::fs::File::create_new(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut writer = std::io::BufWriter::with_capacity(CHUNK, file);
    rebuild(&slim, &base, &mut writer)?;
    writer.into_inner().map_err(|e| e.to_string())?.sync_all().map_err(|e| format!("{}: {e}", out.display()))
}

/// [`write`] of the image file `image` over the image file `base` into the new file `out`, once that rebuilds to `image`.
pub(crate) fn write_file(image: &Path, base: &Path, out: &Path) -> Result<(), String> {
    let map = |p: &Path| std::fs::File::open(p).and_then(|f| crate::artifact::map_immutable(&f)).map_err(|e| format!("{}: {e}", p.display()));
    let (image, base) = (map(image)?, map(base)?);
    let file = std::fs::File::create_new(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut writer = std::io::BufWriter::with_capacity(CHUNK, file);
    write(&image, &base, &mut writer)?;
    writer.into_inner().map_err(|e| e.to_string())?.sync_all().map_err(|e| format!("{}: {e}", out.display()))?;
    rebuild(&map(out)?, &base, &mut std::io::sink()).map_err(|e| format!("{}: the image does not come back: {e}", out.display()))
}

/// A flat image of `sections` (width, bytes), each 8-aligned after the directory with zero padding.
#[cfg(test)]
pub(crate) fn fixture_image(sections: &[(usize, Vec<u8>)]) -> Vec<u8> {
    let mut out = vec![0u8; DIRECTORY + 32 * sections.len()];
    out[..8].copy_from_slice(IMAGE_MAGIC);
    out[SECTION_COUNT..SECTION_COUNT + 8].copy_from_slice(&(sections.len() as u64).to_le_bytes());
    for (k, (width, bytes)) in sections.iter().enumerate() {
        while out.len() % 8 != 0 { out.push(0); }
        let at = DIRECTORY + 32 * k;
        for (i, v) in [k as u64 + 1, *width as u64, (bytes.len() / width) as u64, out.len() as u64].into_iter().enumerate() {
            out[at + 8 * i..at + 8 * i + 8].copy_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(bytes);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::fixture_image as image;

    fn records(width: usize, n: usize, seed: u8) -> Vec<u8> {
        (0..width * n).map(|i| ((i / width) as u8).wrapping_mul(7).wrapping_add((i % width) as u8 ^ seed)).collect()
    }

    #[test]
    fn a_slim_image_rebuilds_over_its_base_alone() {
        let base = image(&[(16, records(16, 40, 1)), (1, b"abc".to_vec()), (4, records(4, 9, 3))]);
        let mut grown = records(16, 40, 1);
        grown.extend(records(16, 300, 5));
        let mut changed = records(4, 9, 3);
        changed[0] ^= 1;
        changed.extend(records(4, 50, 9));
        let full = image(&[(16, grown), (1, b"abcdefgh".to_vec()), (4, changed)]);
        let mut slim = Vec::new();
        super::write(&full, &base, &mut slim).unwrap();
        assert!(slim.len() < full.len());
        let mut again = Vec::new();
        super::rebuild(&slim, &base, &mut again).unwrap();
        assert_eq!(again, full);
        // Over another base, or damaged, it is refused.
        let other = image(&[(16, records(16, 40, 2)), (1, b"abc".to_vec()), (4, records(4, 9, 3))]);
        assert!(super::rebuild(&slim, &other, &mut Vec::new()).unwrap_err().contains("another toolchain image"));
        let mut damaged = slim.clone();
        *damaged.last_mut().unwrap() ^= 1;
        assert!(super::rebuild(&damaged, &base, &mut Vec::new()).unwrap_err().contains("not the image"));
        assert!(super::rebuild(&slim[..slim.len() - 1], &base, &mut Vec::new()).is_err());
    }

    /// The tables of an image's names are not in its slim form, and come back; an image with other tables has them.
    #[test]
    fn the_tables_of_names_are_made_again() {
        let names = |n: usize| -> (Vec<u8>, Vec<u8>) {
            let (mut names, mut bytes) = (Vec::new(), Vec::new());
            for i in 0..n as u32 {
                let text = format!("name{i}");
                let at = bytes.len() as u32;
                for word in [1, i / 2, at, 0, text.len() as u32, at + text.len() as u32, 0, text.len() as u32] { names.extend(word.to_le_bytes()); }
                bytes.extend(text.repeat(2).into_bytes());
            }
            (names, bytes)
        };
        let of = |n: usize, table: &dyn Fn(Vec<u8>) -> Vec<u8>| {
            let (names, bytes) = names(n);
            let tables = leap_kernel::snapshot::name_tables([&names, &[]], [&bytes, &[]]).unwrap().map(|t| table(super::le_bytes(&t)));
            let mut sections = vec![(4, Vec::new()); 16];
            sections[super::NAMES_SECTION] = (32, names);
            sections[super::BYTES_SECTION] = (1, bytes);
            for (k, t) in super::TABLE_SECTIONS.into_iter().zip(tables) { sections[k] = (8, t); }
            image(&sections)
        };
        let (base, full) = (of(300, &|t| t), of(5000, &|t| t));
        let mut slim = Vec::new();
        super::write(&full, &base, &mut slim).unwrap();
        // Each table has two slots of 8 bytes or more for a name.
        assert!(slim.len() + 2 * 2 * 8 * 5000 < full.len(), "{} of {} bytes", slim.len(), full.len());
        let mut again = Vec::new();
        super::rebuild(&slim, &base, &mut again).unwrap();
        assert!(again == full);
        let other = of(5000, &|mut t| { t[0] ^= 1; t });
        let mut slim = Vec::new();
        super::write(&other, &base, &mut slim).unwrap();
        let mut again = Vec::new();
        super::rebuild(&slim, &base, &mut again).unwrap();
        assert!(again == other);
    }

    /// A small slim form of a large image is refused before anything is written: more sections or bytes than any image has, more of the base
    /// than there is, a registry or terms in another section's place.
    #[test]
    fn a_slim_image_larger_than_any_is_refused() {
        let base = image(&[(1, vec![7; 5000])]);
        let slim = |len: usize, entries: &[[usize; 7]]| {
            let mut slim = super::MAGIC.to_vec();
            slim.extend(blake3::hash(&base).as_bytes());
            slim.extend([0; 32]);
            for word in [len, entries.len()].into_iter().chain(entries.iter().flatten().copied()) { slim.extend((word as u64).to_le_bytes()); }
            slim
        };
        let refused = |slim: &[u8], why: &str| {
            let mut out = Vec::new();
            let e = super::rebuild(slim, &base, &mut out).unwrap_err();
            assert!(e.contains(why) && out.is_empty(), "{e}, {} bytes", out.len());
        };
        let n = base.len();
        let copies = |k: usize| (0..k).map(|i| [i * n, n, 1, 0, n, super::PLAIN, 0]).collect::<Vec<_>>();
        refused(&slim(65 * n, &copies(65)), "in 65 sections");
        refused(&slim(2 * n, &copies(2)), "more from the toolchain image");
        refused(&slim(super::MOST_BYTES + 1, &[]), "bytes in 0 sections");
        refused(&slim(n - 1, &[[0, n - 1, 1, 0, n, super::PLAIN, 0]]), "a prefix longer than its section");
        for form in [super::REGISTRY, super::TERMS, super::TABLE] {
            let entries = [[0, 0, 1, 0, 0, super::PLAIN, 0], [0, n, 16, 0, 0, form, 0]];
            refused(&slim(n, &entries), "form than its section's");
        }
        refused(&slim(n, &[[0, n, 1, 0, 0, 9, 0]]), "an unknown section form");
        // Tables of a gigabyte for no names.
        let mut entries = vec![[0, 0, 1, 0, 0, super::PLAIN, 0]; 16];
        entries[super::TABLE_SECTIONS[0]] = [0, 1 << 30, 8, 0, 0, super::TABLE, 0];
        refused(&slim(1 << 30, &entries), "another size than the names'");
        // One copy is written, and is not the image that it says.
        assert!(super::rebuild(&slim(n, &copies(1)), &base, &mut Vec::new()).unwrap_err().contains("not the image"));
    }

    /// An image whose registry and terms are told by their columns rebuilds; with bytes changed or missing it is refused, whatever they are, or
    /// still the image, when they say nothing of it.
    #[test]
    fn a_damaged_slim_image_is_refused() {
        use super::super::columns::tests::{Dice, image_registry, image_terms};
        let mut dice = Dice(5);
        let terms = image_terms(&mut dice, 3000);
        let mut sections = vec![(16, terms[..16 * 700].to_vec())];
        sections.extend((1..super::REGISTRY_SECTION).map(|k| (4, records(4, 5 + k, k as u8))));
        sections.push((1, image_registry(&mut dice)));
        let base = image(&sections);
        sections[0].1 = terms;
        sections[super::REGISTRY_SECTION].1 = image_registry(&mut dice);
        sections[3].1.extend(records(4, 200, 8));
        let full = image(&sections);
        let mut slim = Vec::new();
        super::write(&full, &base, &mut slim).unwrap();
        let forms: Vec<u64> = (0..sections.len()).map(|k| u64::from_le_bytes(slim[96 + 56 * k + 40..][..8].try_into().unwrap())).collect();
        assert_eq!((forms[super::TERMS_SECTION], forms[super::REGISTRY_SECTION]), (super::TERMS as u64, super::REGISTRY as u64));
        let rebuilt = |slim: &[u8]| { let mut out = Vec::new(); (super::rebuild(slim, &base, &mut out).is_ok(), out) };
        assert!(rebuilt(&slim) == (true, full.clone()));
        for n in 0..4000 {
            let mut damaged = slim.clone();
            // Half of them in what says where the sections are.
            let at = if n % 2 == 0 { dice.below(96 + 56 * sections.len()) } else { dice.below(slim.len()) };
            damaged[at] = dice.below(256) as u8;
            let (is, out) = rebuilt(&damaged);
            assert!(!is || out == full, "{at}: another image");
            assert!(is || out.len() <= 4 * full.len() || at < 96 + 56 * sections.len(), "{at}: {}", out.len());
        }
        for n in (0..slim.len()).step_by(41) { assert!(!rebuilt(&slim[..n]).0, "{n}"); }
    }

    #[test]
    fn only_a_flat_image_slims() {
        let base = image(&[(8, records(8, 4, 0))]);
        assert!(super::write(b"leapbasX-not-an-image", &base, &mut Vec::new()).is_err());
        let two = image(&[(8, records(8, 4, 0)), (8, records(8, 4, 0))]);
        assert!(super::write(&two, &base, &mut Vec::new()).unwrap_err().contains("different sections"));
    }
}
