//! The scopes open in the module's environment, which the parser and Lean's scoped extensions see. A command opens and
//! closes them with its own scopes (`pushScope`, `popScope`). A command that Lean code runs on a command state of its
//! own (`liftCommandElabM`'s) opens and closes them in the environment of the code that runs it, whose command has no
//! scope for them. Each change is in the layer of the environments that contain it.
use super::local_entries::LocalEntries;
use crate::record::RecordLayer;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Copy)]
enum Change {
    /// The scope opened (`OuterScope::opening`).
    Open(u64),
    /// The scope closed, or none for the innermost one.
    Close(Option<u64>),
}

/// When a change was made, among all of them.
fn now() -> u64 {
    static CLOCK: AtomicU64 = AtomicU64::new(1);
    CLOCK.fetch_add(1, Ordering::Relaxed)
}

/// A scope that Lean code opened in an environment itself (`Lean.pushScope`), or the innermost one closed
/// (`Lean.popScope`). It belongs to the environment's extension states (`env::scope_changes`), not to a layer.
#[derive(Clone, Copy)]
pub(super) struct LeanChange {
    at: u64,
    opened: Option<u64>,
}

impl LeanChange {
    pub(super) fn open(opening: u64) -> Self { Self { at: now(), opened: Some(opening) } }
    pub(super) fn close() -> Self { Self { at: now(), opened: None } }
}

/// The scopes open in an environment.
#[derive(Clone, Default)]
struct Openings {
    /// Which they are, outermost first (`OuterScope::opening`), without the one that is open at the start of a file.
    open: Vec<u64>,
    /// How many of them no scope of the command corresponds to, negative when commands on states of their own closed more
    /// than they opened.
    lifted: isize,
}

#[derive(Clone, Default)]
pub struct EnvironmentScopes {
    /// The scopes open as the command started, and when that was.
    start: std::sync::Arc<Openings>,
    started: u64,
    /// The changes since, each with when it was made and whether a command on a state of its own made it.
    changes: LocalEntries<(Change, u64, bool)>,
    /// Whether the commands that Lean code runs now are on a command state of its own.
    pub(super) on_own_state: bool,
}

impl EnvironmentScopes {
    pub(super) fn push(&mut self, opening: u64, layer: RecordLayer) {
        self.changes.push((Change::Open(opening), now(), self.on_own_state), layer);
    }

    /// The scope `opening` closes, or the innermost one.
    pub(super) fn pop(&mut self, opening: Option<u64>, layer: RecordLayer) {
        self.changes.push((Change::Close(opening), now(), self.on_own_state), layer);
    }

    /// The scopes open in an environment that sees the layers for which `sees` holds (none: as the selected one does)
    /// and that Lean code made the changes `lean` in, outermost first, without the one open at the start of a file.
    pub(super) fn open(&self, sees: &dyn Fn(RecordLayer) -> Option<bool>, lean: &[LeanChange]) -> Vec<u64> {
        self.openings(sees, lean).open
    }

    fn openings(&self, sees: &dyn Fn(RecordLayer) -> Option<bool>, lean: &[LeanChange]) -> Openings {
        let mut now = (*self.start).clone();
        let mut opened = rustc_hash::FxHashSet::default();
        let mut lean = lean.iter().filter(|change| change.at > self.started).peekable();
        let mut take_lean = |now: &mut Openings, opened: &mut rustc_hash::FxHashSet<u64>, before: u64| {
            while let Some(change) = lean.next_if(|change| change.at < before) {
                match change.opened {
                    Some(opening) => { opened.insert(opening); now.open.push(opening); }
                    None => { now.open.pop(); }
                }
            }
        };
        for ((change, at, lifted), layer, visible) in self.changes.all() {
            take_lean(&mut now, &mut opened, at);
            if let Change::Open(opening) = change { opened.insert(opening); }
            if !sees(layer).unwrap_or(visible) { continue; }
            match change {
                Change::Open(opening) => {
                    now.open.push(opening);
                    now.lifted += isize::from(lifted);
                }
                // One that Lean code opened itself, whose changes `lean` lacks.
                Change::Close(Some(opening)) if !opened.contains(&opening) && !self.start.open.contains(&opening) => {}
                // `popScope` leaves an extension its last state.
                Change::Close(_) => {
                    if now.open.pop().is_some() { now.lifted -= isize::from(lifted); }
                }
            }
        }
        take_lean(&mut now, &mut opened, u64::MAX);
        now
    }

    /// Whether the command has opened or closed no scope.
    pub(super) fn is_unchanged(&self) -> bool {
        self.changes.mark() == 0
    }

    /// How many scopes that commands opened are open in an environment that sees the layers for which `sees` holds, and
    /// how many are when the command has `len`.
    pub(super) fn now_and_for(&self, len: usize, sees: &dyn Fn(RecordLayer) -> Option<bool>) -> (usize, usize) {
        let now = self.openings(sees, &[]);
        (now.open.len(), len.saturating_add_signed(now.lifted))
    }

    /// The position of the next change, for `since` and `truncate`.
    pub(super) fn mark(&self) -> usize {
        self.changes.mark()
    }

    pub(super) fn since(&self, mark: usize) -> ScopeChanges {
        ScopeChanges(self.changes.since(mark))
    }

    pub(super) fn extend(&mut self, changes: &ScopeChanges) {
        self.changes.append(&changes.0);
    }

    /// Discard the changes from `mark` on, whose environment is dropped.
    pub(super) fn truncate(&mut self, mark: usize) {
        self.changes.truncate(mark);
    }

    pub(super) fn select_layers(&mut self, visibility: &dyn Fn(RecordLayer) -> Option<bool>) {
        self.changes.select_layers(visibility);
    }

    /// The command ended: its changes are the module's.
    pub(super) fn settle(&mut self) {
        self.start = std::sync::Arc::new(self.openings(&|_| None, &[]));
        self.started = now();
        self.changes = LocalEntries::default();
    }
}

/// Changes that an overloaded alternative made (`EnvironmentScopes::since`).
#[derive(Clone)]
pub(super) struct ScopeChanges(LocalEntries<(Change, u64, bool)>);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::record::MODULE_LAYER;

    #[test]
    fn scopes_go_with_the_environment_that_opened_them() {
        let mut s = EnvironmentScopes::default();
        s.push(1, MODULE_LAYER);
        s.settle();
        s.on_own_state = true;
        s.push(2, 3);
        assert_eq!(s.now_and_for(1, &|_| None), (2, 2));
        s.select_layers(&|l| (l == 3).then_some(false));
        assert_eq!(s.now_and_for(1, &|_| None), (1, 1));
        s.select_layers(&|l| (l == 3).then_some(true));
        assert_eq!(s.now_and_for(1, &|_| None), (2, 2));
        let mark = s.mark();
        s.push(3, 4);
        s.truncate(mark);
        assert_eq!(s.now_and_for(1, &|_| None), (2, 2));
        for _ in 0..4 { s.pop(None, MODULE_LAYER); }
        assert_eq!(s.now_and_for(1, &|_| None), (0, 0));
    }

    #[test]
    fn an_environment_has_its_own_section_at_a_depth() {
        let mut s = EnvironmentScopes::default();
        s.push(1, MODULE_LAYER);
        s.settle();
        // Layer 2 closes section 1 and layer 3 opens section 5 in its place.
        s.pop(Some(1), 2);
        s.push(5, 3);
        let open = |s: &EnvironmentScopes, seen: u32| s.open(&|l| (l >= 2).then_some(l <= seen as RecordLayer), &[]);
        assert_eq!([open(&s, 1), open(&s, 2), open(&s, 3)], [vec![1], vec![], vec![5]]);
        // The end of a section that Lean code opened itself closes none of those on record.
        s.pop(Some(9), 4);
        assert_eq!(open(&s, 4), [5]);
    }

    #[test]
    fn scopes_of_lean_code_are_among_those_of_commands() {
        let mut s = EnvironmentScopes::default();
        s.push(1, MODULE_LAYER);
        let before = LeanChange::open(8);
        s.settle();
        // Lean code opens 9, and layer 2 opens section 3 in it and closes it.
        let lean = [before, LeanChange::open(9)];
        s.push(3, 2);
        let sees = |seen: RecordLayer| move |l: RecordLayer| (l >= 2).then_some(l <= seen);
        assert_eq!(s.open(&sees(2), &lean), [1, 9, 3]);
        assert_eq!(s.open(&sees(1), &lean), [1, 9]);
        s.pop(Some(3), 3);
        assert_eq!(s.open(&sees(3), &lean), [1, 9]);
        // Another one opened in its place, in an environment that has the same layers.
        assert_eq!(s.open(&sees(3), &[before, LeanChange::open(10)]), [1, 10]);
        // A command closes the scope that Lean code opened. Only that environment has it.
        s.pop(Some(9), 4);
        assert_eq!(s.open(&sees(4), &lean), [1]);
        assert_eq!(s.now_and_for(1, &sees(4)), (1, 1));
        assert_eq!(s.open(&sees(3), &[before, lean[1], LeanChange::close(), LeanChange::close()]), [] as [u64; 0]);
    }
}
