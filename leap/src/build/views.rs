//! What a module has of the modules below it: which ones, in which order and how, as Lean's `importModules` puts them together
//! ([`Modules::effective_imports`]). An importer with the same view of two closures gets the same modules in both, and only what
//! is in them can differ. The headers alone don't show it: a module in between can stop passing one on, or import one more that
//! its own importers never get.
use super::changes::{Build, Level};
use crate::artifact::{DirectImport, Hash, Header};
use crate::modules::{EffectiveImport, Modules};
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;

/// A module of a closure, after all that it imports: its header, and whether it is in the module system.
pub(crate) struct Node<'a> {
    pub(crate) header: &'a Header,
    pub(crate) is_module: bool,
}

/// How an importer has a module: Lean's flags of the import, all paths to it taken together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Flags { import_all: bool, is_exported: bool, is_meta: bool, ir_phases: crate::modules::IrPhases, has_data: bool, needs_ir_trans: bool }

/// The modules that an importer has, in Lean's order.
#[derive(PartialEq, Eq, Debug)]
pub(crate) struct View {
    /// The toolchain, whose modules are not in the closure's list but as they are imported.
    base: Hash,
    modules: Vec<(String, Flags)>,
}

impl View {
    /// That of the last of `closure`, which has each module after those it imports. A module that is only imported is the toolchain's.
    pub(crate) fn of(closure: &[Node]) -> View {
        struct Graph<'a> { names: Names, modules: Modules, at: FxHashMap<&'a str, u32>, texts: Vec<&'a str> }
        impl<'a> Graph<'a> {
            fn add(&mut self, module: &'a str, imports: &[(u32, bool, bool, bool)], is_module: bool) -> u32 {
                let name = crate::name::module_parts(module).fold(Name::ANON, |prefix, part| self.names.str(prefix, part));
                let index = self.modules.add_module(name, imports, is_module);
                self.texts.push(module);
                self.at.insert(module, index);
                index
            }
        }
        let mut graph = Graph { names: Names::new(), modules: Modules::without_constants(), at: FxHashMap::default(), texts: Vec::new() };
        for node in closure {
            let imports: Vec<(u32, bool, bool, bool)> = node.header.direct.iter().map(|DirectImport { module, public, all, meta }| {
                let index = graph.at.get(module.as_str()).copied();
                (index.unwrap_or_else(|| graph.add(module, &[], true)), *public, *all, *meta)
            }).collect();
            graph.add(&node.header.module, &imports, node.is_module);
        }
        let importer = closure.last().expect("an importer");
        let modules = graph.modules.effective_imports(graph.at[importer.header.module.as_str()]).into_iter()
            .map(|EffectiveImport { module, import_all, is_exported, is_meta, ir_phases, has_data, needs_ir_trans }|
                (graph.texts[module as usize].to_owned(), Flags { import_all, is_exported, is_meta, ir_phases, has_data, needs_ir_trans })).collect();
        View { base: importer.header.base, modules }
    }

    /// The modules with the level at which the importer has each.
    pub(crate) fn levels(&self) -> impl Iterator<Item = (&str, Level)> {
        self.modules.iter().map(|(module, flags)| (module.as_str(), if flags.import_all { Level::All } else { Level::Exported }))
    }

    /// In what `new` differs from this one, if it does.
    pub(crate) fn difference(&self, new: &View) -> Option<String> {
        if self == new { return None; }
        if self.base != new.base { return Some("another toolchain".into()); }
        let flags = |view: &View| view.modules.iter().cloned().collect::<FxHashMap<String, Flags>>();
        let (had, has) = (flags(self), flags(new));
        if let Some((module, _)) = self.modules.iter().find(|(m, _)| !has.contains_key(m)) { return Some(format!("{module} is not there any more")); }
        if let Some((module, _)) = new.modules.iter().find(|(m, _)| !had.contains_key(m)) { return Some(format!("{module} is new")); }
        if let Some((module, _)) = self.modules.iter().find(|(m, f)| has[m] != *f) { return Some(format!("{module} is imported otherwise")); }
        Some("the order".into())
    }
}

/// `import-changes`: for each line `OLD NEW` of the input, two artifacts of a module, each beside those of all it imports, a line of JSON:
/// in what its two views differ, if they do, or else of each module below it that is another artifact now, its level and what
/// [`super::changes`] says of it there.
pub(crate) fn command() {
    let closure = |path: &std::path::Path| {
        let importer = Build::open(path).expect("an artifact");
        let dir = path.parent().expect("a directory");
        let below: Vec<(Hash, Build)> = importer.imports().expect("a manifest").into_iter()
            .map(|import| (import.hash, Build::open(&crate::artifact::path(dir, &import.hash)).expect("an artifact"))).collect();
        (importer, below)
    };
    for pair in std::io::stdin().lines().map(|l| l.expect("a line")) {
        let (old, new) = pair.split_once(' ').expect("two artifacts");
        let [(old, old_below), (new, new_below)] = [old, new].map(|path| closure(std::path::Path::new(path)));
        let view = |importer: &Build, below: &[(Hash, Build)]| {
            let nodes: Vec<Node> = below.iter().map(|(_, build)| build).chain([importer]).map(|build| Node { header: build.header(), is_module: build.is_module() }).collect();
            View::of(&nodes)
        };
        let (old_view, new_view) = (view(&old, &old_below), view(&new, &new_below));
        if let Some(difference) = old_view.difference(&new_view) { println!("{}", serde_json::json!({"view": difference})); continue; }
        let find = |below: &'_ [(Hash, Build)], module: &str| below.iter().position(|(_, build)| build.header().module == module);
        let changed: serde_json::Map<String, serde_json::Value> = old_view.levels().filter_map(|(module, level)| {
            // One of the toolchain's is in neither.
            let ((old_hash, old), (new_hash, new)) = (&old_below[find(&old_below, module)?], &new_below[find(&new_below, module)?]);
            (old_hash != new_hash).then(|| (module.to_owned(), super::changes::shown(old, new, level)))
        }).collect();
        println!("{}", serde_json::json!({"below": changed}));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The view that the last module has of a closure, written `Name: import, import` with the words of an import before its name. A name with
    /// `!` is of a file outside the module system.
    fn view(closure: &str) -> View {
        let read: Vec<(Header, bool)> = closure.lines().map(str::trim).filter(|l| !l.is_empty()).map(|line| {
            let (module, imports) = line.split_once(':').expect("a module");
            let direct = imports.split(',').map(str::trim).filter(|i| !i.is_empty()).map(|import| {
                let words: Vec<&str> = import.split(' ').collect();
                let has = |word| words.contains(&word);
                DirectImport { module: words.last().unwrap().to_string(), public: has("public"), all: has("all"), meta: has("meta") }
            }).collect();
            (Header { module: module.trim_end_matches('!').into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct }, !module.ends_with('!'))
        }).collect();
        View::of(&read.iter().map(|(header, is_module)| Node { header, is_module: *is_module }).collect::<Vec<_>>())
    }

    fn difference(old: &str, new: &str) -> Option<String> { view(old).difference(&view(new)) }

    #[test]
    fn a_private_import_below_changes_the_view_of_importers_that_get_it() {
        let with = |mid: &str, top: &str| format!("Dep:\nNew:\nMid: public Dep{mid}\nTop: {top}");
        // A plain importer never gets it, nor does one above the first importer that has it.
        assert_eq!(difference(&with("", "public Mid"), &with(", New", "public Mid")), None);
        assert_eq!(difference(&with("", "public Mid"), &with(", public New", "public Mid")).as_deref(), Some("New is new"));
        assert_eq!(difference(&with("", "all Mid"), &with(", New", "all Mid")).as_deref(), Some("New is new"));
        assert_eq!(difference(&with("", "public Mid").replace("Top", "Top!"), &with(", New", "public Mid").replace("Top", "Top!")).as_deref(), Some("New is new"));
    }

    #[test]
    fn a_view_is_of_all_paths_and_in_order() {
        let base = "A:\nB:\nMid: public A, public B\nTop: Mid";
        assert_eq!(difference(base, "A:\nB:\nMid: public B, public A\nTop: Mid").as_deref(), Some("the order"));
        assert_eq!(difference(base, "A:\nB:\nMid: public A, public meta B\nTop: Mid").as_deref(), Some("B is imported otherwise"));
        assert_eq!(difference(base, "A:\nB:\nMid: public A, public B\nTop: Mid, all A").as_deref(), Some("A is imported otherwise"));
        assert_eq!(difference(base, "A:\nB:\nMid: public A\nTop: Mid").as_deref(), Some("B is not there any more"));
        // One that comes by another path as well stays, and where it is listed counts.
        assert_eq!(difference("A:\nMid: public A\nTop: A, Mid", "A:\nMid:\nTop: A, Mid"), None);
    }

    #[test]
    fn the_toolchains_modules_are_part_of_it() {
        assert_eq!(difference("Mid: public Init\nTop: Mid", "Mid: public Init, public Lean\nTop: Mid").as_deref(), Some("Lean is new"));
        assert_eq!(difference("Mid: public Init\nTop: Mid", "Mid: public Init, Lean\nTop: Mid"), None);
        assert_eq!(difference("Mid: public Init\nTop: Mid", "Mid: public meta Init\nTop: Mid").as_deref(), Some("Init is imported otherwise"));
    }

    #[test]
    fn levels_follow_import_all() {
        let view = view("Low:\nA: public Low\nB: all A\nC: public A\nTop: all B, C");
        let level = |module: &str| view.levels().find(|(m, _)| *m == module).map(|(_, level)| level);
        assert_eq!([level("A"), level("B"), level("C"), level("Low")], [Some(Level::All), Some(Level::All), Some(Level::Exported), Some(Level::Exported)]);
    }
}
