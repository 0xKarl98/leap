//! The universe names of an elaboration (`Term.State.levelNames`), and the two ways to change them: a name declared,
//! which stays until the scope it is declared in ends, and a scope with a list of its own (`withLevelNames`).
//!
//! The list can't be made or replaced outside this module, so no elaboration keeps the names of one that ended.
use super::Elab;
use crate::core::Core;
use crate::name::Name;

/// The universe names in force, oldest first (Lean's list has the newest first).
#[derive(Debug, Default)]
pub struct LevelNames(Vec<Name>);

impl std::ops::Deref for LevelNames {
    type Target = [Name];
    fn deref(&self) -> &[Name] { &self.0 }
}

impl LevelNames {
    pub(super) fn declare(&mut self, name: Name) { self.0.push(name); }

    /// The list for a task of the elaboration, which goes on by itself.
    pub(super) fn fork(&self) -> Self { Self(self.0.clone()) }

    /// Back to the first `len` names, those in force at a point of the same scope.
    pub(super) fn rewind(&mut self, len: usize) { self.0.truncate(len); }

    /// Back to the first `len` names; the others, for [`Self::replay`].
    pub(super) fn split_off(&mut self, len: usize) -> Vec<Name> { self.0.split_off(len) }

    pub(super) fn replay(&mut self, names: Vec<Name>) { self.0.extend(names); }

    /// The list that the elaboration goes on with, `names`, after a part of it ran elsewhere: as Lean code left them, as they
    /// were on the branch that is taken up again, or as they were when a proof was handed to another thread.
    pub(super) fn continue_with(&mut self, names: Vec<Name>) { self.0 = names; }
}

/// The universe names of a declaration's header (`allUserLevelNames`): first those there were before its own `.{…}`,
/// the scope's and the section variables' (`scopeLevelNames`).
#[derive(Clone, Debug, Default)]
pub(super) struct HeaderLevelNames { names: Vec<Name>, scope: usize }

impl HeaderLevelNames {
    pub fn scope(&self) -> &[Name] { &self.names[..self.scope] }
    pub fn all(&self) -> &[Name] { &self.names }
}

impl<C: Core> Elab<C> {
    /// `runTermElabM`'s universe names, the scope's: the term elaboration that starts has no others.
    pub(super) fn start_level_names(&mut self) { self.level_names = LevelNames(self.command.scope.univs.clone()); }

    /// `withLevelNames names f`.
    pub(super) fn with_level_names<T>(&mut self, names: &[Name], f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.enter_level_names(names.to_vec());
        let result = f(self);
        self.leave_level_names(outer);
        result
    }

    /// [`Self::with_level_names`] for a caller that runs Lean code in between; the names go to [`Self::leave_level_names`].
    #[must_use]
    pub(super) fn enter_level_names(&mut self, names: Vec<Name>) -> LevelNames { std::mem::replace(&mut self.level_names, LevelNames(names)) }

    pub(super) fn leave_level_names(&mut self, outer: LevelNames) { self.level_names = outer; }

    /// `f` as a term elaboration of its own (`runTermElabM`), under the scope's universe names.
    pub(super) fn with_scope_level_names<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let names = self.command.scope.univs.clone();
        self.with_level_names(&names, f)
    }

    /// `f` as a term elaboration that starts inside another one's `MetaM` (`TermElabM.run'`): it knows no universe names, the
    /// scope's neither, and the names it declares are its own.
    pub(super) fn with_no_level_names<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T { self.with_level_names(&[], f) }

    /// The names of a header whose elaboration, in the scope of this call, began with `scope` names.
    pub(super) fn header_level_names(&self, scope: usize) -> HeaderLevelNames {
        HeaderLevelNames { names: self.level_names.to_vec(), scope }
    }
}
