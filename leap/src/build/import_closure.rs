//! What each module of a set was built over ([`Imports`]), made from the modules themselves: for who has a set of modules and asks whether
//! they fit together. A build asks [`super::artifacts::Artifacts`], which knows its own modules.
#![forbid(unsafe_code)]
use crate::artifact::{DirectImport, Hash, Import, ImportRef, Imports};
use rustc_hash::FxHashMap;

/// A module as its artifact names it, with that artifact.
#[derive(Clone, Copy)]
pub(crate) struct Node<'a> {
    pub module: &'a str,
    pub hash: Hash,
    /// Whether the artifact is a stand-in's.
    pub stand_in: bool,
    pub direct: &'a [DirectImport],
}

/// The import closures among some modules, outside the toolchain.
pub(crate) struct Closures<'a> {
    /// By name.
    nodes: Vec<Node<'a>>,
    at: FxHashMap<&'a str, usize>,
    /// Of each, the modules below it, a bit each.
    below: Vec<Box<[u64]>>,
}

impl<'a> Closures<'a> {
    /// Those among `nodes`, every module of which imports only others of them and those that `in_toolchain` names. An error names the module
    /// that is given twice, the import that is missing, or a module that imports itself through others.
    pub fn of(mut nodes: Vec<Node<'a>>, in_toolchain: impl Fn(&str) -> bool) -> Result<Self, String> {
        nodes.sort_unstable_by_key(|n| n.module);
        if let Some(pair) = nodes.windows(2).find(|p| p[0].module == p[1].module) { return Err(format!("`{}` is given twice", pair[0].module)); }
        let at: FxHashMap<&str, usize> = nodes.iter().enumerate().map(|(k, n)| (n.module, k)).collect();
        let words = nodes.len().div_ceil(64);
        let mut below: Vec<Option<Box<[u64]>>> = vec![None; nodes.len()];
        let mut entered = vec![false; nodes.len()];
        let mut stack: Vec<(usize, bool)> = Vec::new();
        for root in 0..nodes.len() {
            stack.push((root, false));
            while let Some((k, done)) = stack.pop() {
                if below[k].is_some() { continue; }
                let imports = nodes[k].direct.iter().filter(|d| !in_toolchain(&d.module))
                    .map(|d| at.get(d.module.as_str()).copied().ok_or_else(|| format!("`{}` imports `{}`, which is missing", nodes[k].module, d.module)));
                if done {
                    let mut bits = vec![0u64; words].into_boxed_slice();
                    for j in imports {
                        let j = j?;
                        // Entered before `k` and not done: `k` is below it.
                        let theirs = below[j].as_deref().ok_or_else(|| format!("`{}` imports itself through others", nodes[j].module))?;
                        for (dst, src) in bits.iter_mut().zip(theirs) { *dst |= src; }
                        bits[j / 64] |= 1 << (j % 64);
                    }
                    below[k] = Some(bits);
                } else if !std::mem::replace(&mut entered[k], true) {
                    stack.push((k, true));
                    for j in imports {
                        let j = j?;
                        if below[j].is_none() { stack.push((j, false)); }
                    }
                }
            }
        }
        Ok(Closures { nodes, at, below: below.into_iter().map(|b| b.expect("a module's closure")).collect() })
    }

    /// What the module `module` of them is built over when it is over these.
    pub fn imports(&self, module: &str) -> Option<Imports> {
        let k = *self.at.get(module)?;
        let closure: Vec<ImportRef<'_>> = ones(&self.below[k]).map(|j| {
            let n = &self.nodes[j];
            ImportRef { module: n.module, hash: n.hash, stand_in: n.stand_in }
        }).collect();
        Some(Imports::over(self.nodes[k].direct, closure.into_iter()))
    }

    /// The direct import by which `had`, of the module `module`, differs from these, if one does.
    pub fn other_direct<'b>(&self, module: &str, had: &'b Imports) -> Option<&'b Import> {
        let is = self.imports(module)?;
        had.direct().iter().find(|i| !is.direct().contains(i))
    }
}

/// The places of the ones among `bits`, in order.
pub(crate) fn ones(bits: &[u64]) -> impl Iterator<Item = usize> + '_ {
    bits.iter().enumerate().flat_map(|(w, &word)| {
        let mut left = word;
        std::iter::from_fn(move || {
            if left == 0 { return None; }
            let b = left.trailing_zeros() as usize;
            left &= left - 1;
            Some(w * 64 + b)
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn direct(names: &[&str]) -> Vec<DirectImport> {
        names.iter().map(|n| DirectImport { module: n.to_string(), public: true, all: false, meta: false }).collect()
    }

    /// The answer of an artifact that lists its whole import closure beside [`Imports`]', for one change at a time at every place of a graph.
    #[test]
    fn imports_answer_as_the_whole_list_does() {
        // Bottom to top, with two ways to `A`, a module that no other sees, and imports of the toolchain.
        let graph: [(&str, &[&str]); 7] = [("Z", &["Init"]), ("A", &["Lean", "Z"]), ("M.B", &["A"]), ("M", &["A", "Z", "A"]), ("K", &["M.B", "M"]), ("Alone", &[]), ("Top", &["K", "Init"])];
        let directs: Vec<Vec<DirectImport>> = graph.iter().map(|(_, d)| direct(d)).collect();
        let nodes = |hashes: &[(Hash, bool)]| -> Vec<Node<'_>> { graph.iter().zip(&directs).zip(hashes).map(|(((module, _), direct), &(hash, stand_in))| Node { module, hash, stand_in, direct }).collect() };
        let toolchain = |m: &str| ["Init", "Lean"].contains(&m);
        let base: Vec<(Hash, bool)> = (0..7u8).map(|i| ([i; 32], i == 5)).collect();
        // A list as the artifacts had it: the closure, each module with its artifact and mark.
        let list = |hashes: &[(Hash, bool)], top: &str| -> Vec<(String, Hash, bool)> {
            let c = Closures::of(nodes(hashes), toolchain).unwrap();
            ones(&c.below[c.at[top]]).map(|j| (c.nodes[j].module.to_owned(), c.nodes[j].hash, c.nodes[j].stand_in)).collect()
        };
        assert_eq!(list(&base, "Top").iter().map(|i| i.0.as_str()).collect::<Vec<_>>(), ["A", "K", "M", "M.B", "Z"]);
        for (changed, _) in graph.iter().enumerate() {
            for kind in 0..2 {
                let mut other = base.clone();
                if kind == 0 { other[changed].0[31] ^= 1 } else { other[changed].1 ^= true }
                for (top, _) in graph {
                    let same_list = list(&base, top) == list(&other, top);
                    let [was, is] = [&base, &other].map(|h| Closures::of(nodes(h), toolchain).unwrap().imports(top).unwrap());
                    assert_eq!(was == is, same_list, "{top} over another {}", graph[changed].0);
                    let c = Closures::of(nodes(&other), toolchain).unwrap();
                    assert_eq!(c.other_direct(top, &was).map(|i| i.module.as_str()), directs[graph.iter().position(|g| g.0 == top).unwrap()].iter()
                        .find(|d| d.module == graph[changed].0).map(|d| d.module.as_str()));
                }
            }
        }
        assert!(!Closures::of(nodes(&base), toolchain).unwrap().imports("Top").unwrap().stand_ins());
    }

    #[test]
    fn modules_that_do_not_make_a_set_are_named() {
        let [a, b, c] = [direct(&["B"]), direct(&["C"]), direct(&["A"])];
        let node = |module, direct| Node { module, hash: [0; 32], stand_in: false, direct };
        let of = |nodes: Vec<Node<'_>>| Closures::of(nodes, |_| false).err().expect("no set");
        assert_eq!(of(vec![node("A", &a), node("B", &b)]), "`B` imports `C`, which is missing");
        assert!(of(vec![node("A", &a), node("B", &b), node("C", &c)]).ends_with("imports itself through others"));
        assert_eq!(of(vec![node("A", &[]), node("A", &[])]), "`A` is given twice");
        let own = direct(&["A"]);
        assert_eq!(of(vec![node("A", &own)]), "`A` imports itself through others");
    }
}
