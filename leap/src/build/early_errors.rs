//! The first errors of a module whose build goes on, for those who wait for it. A command further down can take long, and
//! the module's messages come only with its end.
//!
//! The process that builds the module keeps them in a file beside the records of the kernel's checks
//! ([`crate::kernel::running`]) until the module ends. The terminal is told of those that are [`LATE`] old by then.
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// How old an error is when the terminal is told of it.
const LATE: Duration = Duration::from_secs(5);
/// How many errors of a module are kept: those after the first few often follow from them.
pub(super) const KEPT: usize = 3;

#[derive(serde::Serialize, serde::Deserialize)]
struct Record { module: String, errors: Vec<String> }

/// The first errors of the module that this process builds, kept until this is dropped.
pub(super) struct Errors { file: Option<PathBuf>, record: Record }

impl Errors {
    pub(super) fn of(module: &str) -> Self {
        let file = crate::kernel::running::directory().map(|dir| dir.join(format!("{}.errors", std::process::id())));
        Self { file, record: Record { module: module.to_owned(), errors: Vec::new() } }
    }

    /// Whether errors that are found now are kept.
    pub(super) fn wants(&self) -> bool { self.file.is_some() && self.record.errors.len() < KEPT }

    /// The module has `errors` by now, some of which are kept already. A build doesn't fail for want of the file.
    pub(super) fn found(&mut self, errors: Vec<String>) {
        let before = self.record.errors.len();
        for error in errors {
            if self.wants() && !self.record.errors.contains(&error) { self.record.errors.push(error); }
        }
        let Some(file) = self.file.as_ref().filter(|_| self.record.errors.len() > before) else { return };
        let new = file.with_extension("new");
        let bytes = serde_json::to_vec(&self.record).expect("a module's errors");
        let _ = std::fs::create_dir_all(file.parent().expect("a file in a directory")).and_then(|()| std::fs::write(&new, bytes)).and_then(|()| std::fs::rename(&new, file));
    }
}

impl Drop for Errors {
    fn drop(&mut self) {
        if let Some(file) = self.file.as_ref().filter(|_| !self.record.errors.is_empty()) { let _ = std::fs::remove_file(file); }
    }
}

/// Which errors of the modules that are built now were seen, since when, and whether the terminal was told.
#[derive(Default)]
pub(crate) struct Seen(BTreeMap<(String, String), (Instant, bool)>);

impl Seen {
    /// What to tell at `now` of the errors kept in `dir`.
    pub(crate) fn late(&mut self, dir: &Path, now: Instant) -> Vec<String> {
        let records = records(dir);
        self.0.retain(|(module, _), _| records.iter().any(|r| r.module == *module));
        let mut late = Vec::new();
        for Record { module, errors } in records {
            for error in errors {
                let (since, told) = self.0.entry((module.clone(), error.clone())).or_insert((now, false));
                if !*told && now.saturating_duration_since(*since) >= LATE {
                    *told = true;
                    late.push(shown(&module, &error));
                }
            }
        }
        late
    }

    /// The errors kept in `dir` that the terminal wasn't told of, for a build that is interrupted.
    pub(crate) fn untold(&self, dir: &Path) -> Vec<String> {
        records(dir).into_iter().flat_map(|Record { module, errors }| errors.into_iter().map(move |error| (module.clone(), error)))
            .filter(|key| !self.0.get(key).is_some_and(|&(_, told)| told)).map(|(module, error)| shown(&module, &error)).collect()
    }
}

fn shown(module: &str, error: &str) -> String { format!("{module}, whose build goes on: {error}") }

fn records(dir: &Path) -> Vec<Record> {
    let Ok(files) = std::fs::read_dir(dir) else { return Vec::new() };
    let mut records: Vec<Record> = files.flatten().filter(|file| file.path().extension().is_some_and(|e| e == "errors"))
        .filter_map(|file| serde_json::from_slice(&std::fs::read(file.path()).ok()?).ok()).collect();
    records.sort_by(|a, b| a.module.cmp(&b.module));
    records
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_error_is_told_once_when_its_module_goes_on() {
        let dir = std::env::temp_dir().join(format!("leap-early-errors-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let mut errors = Errors { file: Some(dir.join("1.errors")), record: Record { module: "A".into(), errors: Vec::new() } };
        let (mut seen, start) = (Seen::default(), Instant::now());
        let error = |i: usize| format!("{i}:0: error: wrong");
        assert_eq!(seen.late(&dir, start), Vec::<String>::new());
        errors.found(vec![error(1)]);
        assert_eq!(seen.late(&dir, start), Vec::<String>::new());
        assert_eq!(seen.untold(&dir), ["A, whose build goes on: 1:0: error: wrong"]);
        errors.found(vec![error(1), error(2)]);
        assert_eq!(seen.late(&dir, start + LATE), ["A, whose build goes on: 1:0: error: wrong"]);
        assert_eq!(seen.untold(&dir), ["A, whose build goes on: 2:0: error: wrong"]);
        assert_eq!(seen.late(&dir, start + 2 * LATE), ["A, whose build goes on: 2:0: error: wrong"]);
        assert_eq!(seen.late(&dir, start + 3 * LATE), Vec::<String>::new());
        errors.found((1..9).map(error).collect());
        assert!(!errors.wants());
        assert_eq!(records(&dir)[0].errors.len(), KEPT);
        drop(errors);
        assert_eq!(seen.late(&dir, start + 9 * LATE), Vec::<String>::new());
        assert!(seen.0.is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
