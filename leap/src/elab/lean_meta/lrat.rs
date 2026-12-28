//! Native implementations of LRAT/CNF/process hot paths for `bv_decide`:
//! - `Std.Tactic.BVDecide.LRAT.parseLRATProof` and `lratProofToString` (`Std/Tactic/BVDecide/LRAT/Parser.lean`),
//! - `Std.Tactic.BVDecide.LRAT.Internal.check` (`Std/Tactic/BVDecide/LRAT/Internal/{Checker,Rup,Rat,Basic,Assignment,Add,Delete,Empty}.lean`),
//! - `Std.Tactic.BVDecide.Reflect.verifyCert` (`Std/Tactic/BVDecide/Reflect.lean`), streaming single-pass flat `u32`
//!   parse+check without materializing intermediate Lean `IntAction` objects,
//! - `Lean.Meta.Tactic.BVDecide.LRAT.trim` (`Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean`),
//! - `Lean.Meta.Tactic.BVDecide.LratCert.ofFile` (`Lean/Meta/Tactic/BVDecide/LRAT/Cert.lean`), fusing read+parse+trim+format
//!   in flat Rust arrays when `trace.Meta.Tactic.sat` is disabled,
//! - `Lean.Meta.Tactic.BVDecide.External.runInterruptible` (`Lean/Meta/Tactic/BVDecide/External.lean`), awaiting child exit
//!   directly on its condition variable instead of exponential `IO.sleep` polling,
//! - `Std.Sat.CNF.dimacs` (`Std/Sat/CNF/Dimacs.lean`).
#![forbid(unsafe_code)]

use super::MetaHost;
use crate::core::Core;
use lean_rt::containers::Int;
use lean_rt::interp::Rt;
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::prims::io::{InterruptibleOutcome, run_interruptible_process};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, Nat, Prod, Str};
use lean_rt::views::{
    BvTimedOut, CnfClause, CoreContext, CoreState, EstOut, EstOutView, Except, IoProcessOutput,
    IoSpawnArgs, IoStdioConfig, LratAction, LratActionView,
};
use num_bigint::{BigInt, BigUint, Sign};
use rustc_hash::{FxHashMap, FxHashSet};
use std::time::Duration;

type Action = LratAction<Array<Any>, Nat>;
type Ids = Array<Nat>;
type Resolution = Prod<Nat, Ids>;
type Proof = Array<Action>;
type Cnf = Array<CnfClause<Nat>>;
type Parsed<T> = Result<T, std::borrow::Cow<'static, str>>;

// ---------------------------------------------------------------------------
// 1. LRAT parser and serializer (Lean `Obj` and flat Rust representations)
// ---------------------------------------------------------------------------

fn add(id: Obj<Nat>, clause: Obj<Array<Any>>, rup: Obj<Ids>, rat: Obj<Array<Resolution>>) -> Parsed<Obj<Action>> {
    let Some(first) = clause.borrow().get(0) else {
        if !rat.borrow().is_empty() {
            return Err("There cannot be any ratHints for adding the empty clause".into());
        }
        return Ok(Obj::add_empty(id, rup));
    };
    if rat.borrow().is_empty() && !rup.borrow().is_empty() {
        return Ok(Obj::add_rup(id, clause, rup));
    }
    // A nonempty clause without hints is a RAT step with no resolution candidates.
    let first = first.downcast::<Int>().expect("a parsed literal");
    let (magnitude, positive) = if let Some(n) = first.small() {
        (Obj::of_u64(n.unsigned_abs()), n > 0)
    } else {
        let n = first.big();
        let (sign, magnitude) = n.into_parts();
        (Obj::of_big(magnitude.into()), sign == Sign::Plus)
    };
    let pivot = Obj::pair(magnitude, Obj::bool_of(positive).erase());
    Ok(Obj::add_rat(id, clause, pivot, rup, rat))
}

// The lists in an action are usually short, but a certificate can keep millions of them alive.
// Reuse the temporary storage and give each Lean array exactly as many slots as it needs.
#[derive(Default)]
struct Lists {
    clause: Vec<Obj<Any>>,
    ids: Vec<Obj<Nat>>,
    rat: Vec<Obj<Resolution>>,
}

fn finish<T>(items: &mut Vec<Obj<T>>) -> Obj<Array<T>> {
    if items.is_empty() { Obj::empty() } else { Obj::array_of(items.drain(..)) }
}

/// Arbitrary-precision nonnegative integer (`Nat`), compact for the common `usize` case.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Atom {
    Small(usize),
    Big(Box<BigUint>),
}

impl Atom {
    #[inline]
    fn from_nat(n: Ref<'_, Nat>) -> Self {
        if let Some(x) = n.small() {
            Atom::Small(x)
        } else {
            let b = n.big();
            let (_, mag) = b.into_parts();
            if let Ok(x) = usize::try_from(&mag) {
                Atom::Small(x)
            } else {
                Atom::Big(Box::new(mag))
            }
        }
    }

    #[inline]
    fn from_u64(x: u64) -> Self {
        Atom::Small(x as usize)
    }

    #[inline]
    fn from_big_uint(mag: BigUint) -> Self {
        if let Ok(x) = usize::try_from(&mag) {
            Atom::Small(x)
        } else {
            Atom::Big(Box::new(mag))
        }
    }

    /// Lean `Nat` subtraction by 1 (`0 - 1 = 0`).
    #[inline]
    fn pred(&self) -> Self {
        match self {
            Atom::Small(x) => Atom::Small(x.saturating_sub(1)),
            Atom::Big(b) => {
                let p: BigUint = b.as_ref() - 1u8;
                Atom::from_big_uint(p)
            }
        }
    }

    #[inline]
    fn as_small(&self) -> Option<usize> {
        match self {
            Atom::Small(x) => Some(*x),
            Atom::Big(_) => None,
        }
    }
}

/// Signed literal `(atom_0_based, polarity)` after `convertClause` (`int.natAbs - 1`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Lit {
    atom: Atom,
    pol: bool,
}

impl Lit {
    #[inline]
    fn negate(&self) -> Self {
        Lit { atom: self.atom.clone(), pol: !self.pol }
    }
}

/// Flat Rust representation of a parsed LRAT action for fused `verifyCert` (avoids allocating Lean heap objects).
enum RawAction {
    AddEmpty {
        rup: Vec<Atom>,
    },
    AddRup {
        clause: Vec<Lit>,
        rup: Vec<Atom>,
    },
    AddRat {
        clause: Vec<Lit>,
        pivot: Lit,
        rup: Vec<Atom>,
        rat: Vec<(Atom, Vec<Atom>)>,
    },
    Del {
        ids: Vec<Atom>,
    },
}

/// Signed literal as parsed from text/binary LRAT (1-based magnitude, nonzero unless `0` appears in `Int`).
#[derive(Clone)]
enum SignedLit {
    Small(i64),
    Big(Box<BigInt>),
}

impl SignedLit {
    fn to_lit(&self) -> Option<Lit> {
        match self {
            SignedLit::Small(n) if *n > 0 => Some(Lit { atom: Atom::Small((n.unsigned_abs() as usize).saturating_sub(1)), pol: true }),
            SignedLit::Small(n) if *n < 0 => Some(Lit { atom: Atom::Small((n.unsigned_abs() as usize).saturating_sub(1)), pol: false }),
            SignedLit::Small(_) => None,
            SignedLit::Big(b) => match b.sign() {
                Sign::Plus => {
                    let (_, mag) = b.as_ref().clone().into_parts();
                    Some(Lit { atom: Atom::from_big_uint(mag).pred(), pol: true })
                }
                Sign::Minus => {
                    let (_, mag) = b.as_ref().clone().into_parts();
                    Some(Lit { atom: Atom::from_big_uint(mag).pred(), pol: false })
                }
                Sign::NoSign => None,
            },
        }
    }

    fn pivot_lit(&self) -> Lit {
        match self {
            SignedLit::Small(n) => Lit {
                atom: Atom::Small((n.unsigned_abs() as usize).saturating_sub(1)),
                pol: *n > 0,
            },
            SignedLit::Big(b) => {
                let (sign, mag) = b.as_ref().clone().into_parts();
                Lit {
                    atom: Atom::from_big_uint(mag).pred(),
                    pol: sign == Sign::Plus,
                }
            }
        }
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Parser<'_> {
    #[inline]
    fn peek(&self) -> Parsed<u8> {
        self.bytes.get(self.pos).copied().ok_or_else(|| "unexpected end of input".into())
    }

    #[inline]
    fn take(&mut self) -> Parsed<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Ok(b)
    }

    #[inline]
    fn skip(&mut self, b: u8) -> Parsed<()> {
        if self.peek()? != b {
            return Err(format!("expected: '{b}'").into());
        }
        self.pos += 1;
        Ok(())
    }

    fn actions(&mut self) -> Parsed<Obj<Proof>> {
        let binary = matches!(self.peek()?, b'a' | b'd');
        let mut lists = Lists::default();
        let mut actions = Obj::<Array<_>>::empty();
        while self.pos < self.bytes.len() {
            if binary {
                actions = actions.push(self.binary_action(&mut lists)?);
                continue;
            }
            if self.peek()? == b'c' {
                while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b'\r' | b'\n') {
                    self.pos += 1;
                }
            } else {
                actions = actions.push(self.text_action(&mut lists)?);
            }
            self.skip_newline()?;
        }
        Ok(actions)
    }

    #[inline]
    fn skip_newline(&mut self) -> Parsed<()> {
        // skipByteChar LF <|> skipString CRLF reports the second alternative's mismatch.
        if self.peek()? == b'\n' {
            self.pos += 1;
            Ok(())
        } else {
            for want in [b'\r', b'\n'] {
                let got = self.peek()?;
                if got != want {
                    return Err(format!("expected byte {want}, got {got}").into());
                }
                self.pos += 1;
            }
            Ok(())
        }
    }

    fn binary_lit(&mut self) -> Parsed<i64> {
        let mut n = 0u32;
        let mut shift = 0;
        loop {
            let b = self.take()?;
            if shift == 28 && b > 15 {
                return Err("Excessive literal".into());
            }
            if b == 0 {
                return Err("Invalid zero byte in literal".into());
            }
            n |= u32::from(b & 127) << shift;
            if b < 128 {
                let magnitude = i64::from(n >> 1);
                return Ok(if n & 1 == 0 { magnitude } else { -magnitude });
            }
            shift += 7;
        }
    }

    fn binary_pos(&mut self) -> Parsed<Obj<Nat>> {
        let n = self.binary_lit()?;
        if n <= 0 {
            return Err("parsed non positive lit where positive was expected".into());
        }
        Ok(Obj::small(n as usize))
    }

    fn binary_pos_raw(&mut self) -> Parsed<Atom> {
        let n = self.binary_lit()?;
        if n <= 0 {
            return Err("parsed non positive lit where positive was expected".into());
        }
        Ok(Atom::Small(n as usize))
    }

    fn binary_ids(&mut self, ids: &mut Vec<Obj<Nat>>) -> Parsed<Obj<Ids>> {
        loop {
            let b = self.peek()?;
            if b == 0 || b & 1 != 0 {
                return Ok(finish(ids));
            }
            ids.push(self.binary_pos()?);
        }
    }

    fn binary_ids_raw(&mut self) -> Parsed<Vec<Atom>> {
        let mut ids = Vec::new();
        loop {
            let b = self.peek()?;
            if b == 0 || b & 1 != 0 {
                return Ok(ids);
            }
            ids.push(self.binary_pos_raw()?);
        }
    }

    fn binary_action(&mut self, lists: &mut Lists) -> Parsed<Obj<Action>> {
        match self.take()? {
            b'd' => {
                let ids = self.binary_ids(&mut lists.ids)?;
                self.skip(0)?;
                Ok(Obj::<Action>::del(ids))
            }
            b'a' => {
                let id = self.binary_pos()?;
                while self.peek()? != 0 {
                    lists.clause.push(Obj::of_i64(self.binary_lit()?).erase());
                }
                self.skip(0)?;
                let rup = self.binary_ids(&mut lists.ids)?;
                while self.peek()? != 0 {
                    let n = self.binary_lit()?;
                    if n >= 0 {
                        return Err("parsed non negative lit where negative was expected".into());
                    }
                    lists.rat.push(Obj::pair(Obj::small((-n) as usize), self.binary_ids(&mut lists.ids)?));
                }
                self.skip(0)?;
                add(id, finish(&mut lists.clause), rup, finish(&mut lists.rat))
            }
            b => Err(format!("Expected a or d got: {b}").into()),
        }
    }

    fn positive(&mut self) -> Parsed<Obj<Nat>> {
        let start = self.pos;
        let mut n = Some(0u64);
        while let Some(&b @ b'0'..=b'9') = self.bytes.get(self.pos) {
            n = n.and_then(|x| x.checked_mul(10)?.checked_add(u64::from(b - b'0')));
            self.pos += 1;
        }
        if self.pos == start {
            self.peek()?;
            return Err("digit expected".into());
        }
        match n {
            Some(0) => Err("id was 0".into()),
            Some(x) => Ok(Obj::of_u64(x)),
            None => Ok(Obj::of_big(BigInt::parse_bytes(&self.bytes[start..self.pos], 10).expect("decimal digits"))),
        }
    }

    #[inline]
    fn positive_raw(&mut self) -> Parsed<Atom> {
        let start = self.pos;
        let mut n = Some(0u64);
        while let Some(&b @ b'0'..=b'9') = self.bytes.get(self.pos) {
            n = n.and_then(|x| x.checked_mul(10)?.checked_add(u64::from(b - b'0')));
            self.pos += 1;
        }
        if self.pos == start {
            self.peek()?;
            return Err("digit expected".into());
        }
        match n {
            Some(0) => Err("id was 0".into()),
            Some(x) => Ok(Atom::from_u64(x)),
            None => Ok(Atom::from_big_uint(BigUint::parse_bytes(&self.bytes[start..self.pos], 10).expect("decimal digits"))),
        }
    }

    fn text_lit(&mut self) -> Parsed<Obj<Any>> {
        let negative = self.peek()? == b'-';
        if negative {
            self.pos += 1;
        }
        let n = self.positive()?;
        let lit = if let Some(x) = n.borrow().small() {
            Obj::of_i64(if negative { -(x as i64) } else { x as i64 })
        } else {
            let x = n.borrow().big();
            Obj::<Int>::of_int(if negative { -x } else { x })
        };
        Ok(lit.erase())
    }

    #[inline]
    fn text_lit_raw(&mut self) -> Parsed<SignedLit> {
        let negative = self.peek()? == b'-';
        if negative {
            self.pos += 1;
        }
        let n = self.positive_raw()?;
        Ok(match n {
            Atom::Small(x) if x <= i64::MAX as usize => {
                let v = x as i64;
                SignedLit::Small(if negative { -v } else { v })
            }
            Atom::Small(x) => {
                let bi = BigInt::from(x);
                SignedLit::Big(Box::new(if negative { -bi } else { bi }))
            }
            Atom::Big(mag) => SignedLit::Big(Box::new(BigInt::from_biguint(if negative { Sign::Minus } else { Sign::Plus }, *mag))),
        })
    }

    // many (attempt p). A failed attempt leaves the iterator at the start of the item.
    #[inline]
    fn attempt<T>(&mut self, p: impl FnOnce(&mut Self) -> Parsed<T>) -> Option<T> {
        let pos = self.pos;
        match p(self) {
            Ok(x) => Some(x),
            Err(_) => {
                self.pos = pos;
                None
            }
        }
    }

    fn text_list<T>(&mut self, items: &mut Vec<Obj<T>>, item: fn(&mut Self) -> Parsed<Obj<T>>) -> Parsed<Obj<Array<T>>> {
        while let Some(x) = self.attempt(item) {
            // The trailing space is outside the attempt, so its failure commits.
            self.skip(b' ')?;
            items.push(x);
        }
        Ok(finish(items))
    }

    fn text_list_raw<T>(&mut self, item: fn(&mut Self) -> Parsed<T>) -> Parsed<Vec<T>> {
        let mut items = Vec::new();
        while let Some(x) = self.attempt(item) {
            self.skip(b' ')?;
            items.push(x);
        }
        Ok(items)
    }

    fn resolution(&mut self, ids: &mut Vec<Obj<Nat>>) -> Parsed<Obj<Resolution>> {
        self.skip(b'-')?;
        let id = self.positive()?;
        self.skip(b' ')?;
        Ok(Obj::pair(id, self.text_list(ids, Self::positive)?))
    }

    fn resolution_raw(&mut self) -> Parsed<(Atom, Vec<Atom>)> {
        self.skip(b'-')?;
        let id = self.positive_raw()?;
        self.skip(b' ')?;
        Ok((id, self.text_list_raw(Self::positive_raw)?))
    }

    fn text_action(&mut self, lists: &mut Lists) -> Parsed<Obj<Action>> {
        let id = self.positive()?;
        self.skip(b' ')?;
        if self.peek()? == b'd' {
            self.pos += 1;
            self.skip(b' ')?;
            let ids = self.text_list(&mut lists.ids, Self::positive)?;
            self.skip(b'0')?;
            return Ok(Obj::<Action>::del(ids));
        }
        let clause = self.text_list(&mut lists.clause, Self::text_lit)?;
        self.skip(b'0')?;
        self.skip(b' ')?;
        let rup = self.text_list(&mut lists.ids, Self::positive)?;
        while self.bytes.get(self.pos) == Some(&b'-') {
            let Some(hint) = self.attempt(|p| p.resolution(&mut lists.ids)) else { break };
            lists.rat.push(hint);
        }
        self.skip(b'0')?;
        add(id, clause, rup, finish(&mut lists.rat))
    }

    fn add_raw(clause_signed: Vec<SignedLit>, rup: Vec<Atom>, rat: Vec<(Atom, Vec<Atom>)>) -> Parsed<RawAction> {
        let Some(first) = clause_signed.first() else {
            if !rat.is_empty() {
                return Err("There cannot be any ratHints for adding the empty clause".into());
            }
            return Ok(RawAction::AddEmpty { rup });
        };
        let clause: Vec<Lit> = clause_signed.iter().filter_map(SignedLit::to_lit).collect();
        if rat.is_empty() && !rup.is_empty() {
            return Ok(RawAction::AddRup { clause, rup });
        }
        let pivot = first.pivot_lit();
        Ok(RawAction::AddRat { clause, pivot, rup, rat })
    }

    fn binary_action_raw(&mut self) -> Parsed<RawAction> {
        match self.take()? {
            b'd' => {
                let ids = self.binary_ids_raw()?;
                self.skip(0)?;
                Ok(RawAction::Del { ids })
            }
            b'a' => {
                let _id = self.binary_pos_raw()?;
                let mut clause = Vec::new();
                while self.peek()? != 0 {
                    clause.push(SignedLit::Small(self.binary_lit()?));
                }
                self.skip(0)?;
                let rup = self.binary_ids_raw()?;
                let mut rat = Vec::new();
                while self.peek()? != 0 {
                    let n = self.binary_lit()?;
                    if n >= 0 {
                        return Err("parsed non negative lit where negative was expected".into());
                    }
                    rat.push((Atom::Small((-n) as usize), self.binary_ids_raw()?));
                }
                self.skip(0)?;
                Self::add_raw(clause, rup, rat)
            }
            b => Err(format!("Expected a or d got: {b}").into()),
        }
    }

    fn text_action_raw(&mut self) -> Parsed<RawAction> {
        let _id = self.positive_raw()?;
        self.skip(b' ')?;
        if self.peek()? == b'd' {
            self.pos += 1;
            self.skip(b' ')?;
            let ids = self.text_list_raw(Self::positive_raw)?;
            self.skip(b'0')?;
            return Ok(RawAction::Del { ids });
        }
        let clause = self.text_list_raw(Self::text_lit_raw)?;
        self.skip(b'0')?;
        self.skip(b' ')?;
        let rup = self.text_list_raw(Self::positive_raw)?;
        let mut rat = Vec::new();
        while self.bytes.get(self.pos) == Some(&b'-') {
            let Some(hint) = self.attempt(Self::resolution_raw) else { break };
            rat.push(hint);
        }
        self.skip(b'0')?;
        Self::add_raw(clause, rup, rat)
    }

    fn actions_raw(&mut self) -> Parsed<Vec<RawAction>> {
        let binary = matches!(self.peek()?, b'a' | b'd');
        let mut actions = Vec::new();
        while self.pos < self.bytes.len() {
            if binary {
                actions.push(self.binary_action_raw()?);
                continue;
            }
            if self.peek()? == b'c' {
                while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b'\r' | b'\n') {
                    self.pos += 1;
                }
            } else {
                actions.push(self.text_action_raw()?);
            }
            self.skip_newline()?;
        }
        Ok(actions)
    }
}

fn id(out: &mut impl FnMut(&str), n: Ref<Nat>) {
    if let Some(n) = n.small() {
        out(itoa::Buffer::new().format(n));
    } else {
        out(&n.big().to_string());
    }
    out(" ");
}

fn ids(out: &mut impl FnMut(&str), list: Ref<Ids>) {
    for n in list.iter() {
        id(out, n);
    }
}

fn clause(out: &mut impl FnMut(&str), lits: Ref<Array<Any>>) {
    for lit in lits.iter() {
        let n = lit.downcast::<Int>().expect("a clause literal");
        if let Some(n) = n.small() {
            out(itoa::Buffer::new().format(n));
        } else {
            out(&n.big().to_string());
        }
        out(" ");
    }
    out("0 ");
}

fn print_actions(actions: Ref<Proof>, out: &mut impl FnMut(&str)) {
    for action in actions.iter() {
        match action.view() {
            LratActionView::AddEmpty(a) => {
                id(out, a.id_());
                out("0 ");
                ids(out, a.rup_hints());
            }
            LratActionView::AddRup(a) => {
                id(out, a.id_());
                clause(out, a.c());
                ids(out, a.rup_hints());
            }
            LratActionView::AddRat(a) => {
                id(out, a.id_());
                clause(out, a.c());
                ids(out, a.rup_hints());
                for hint in a.rat_hints().iter() {
                    out("-");
                    id(out, hint.fst());
                    ids(out, hint.snd());
                }
            }
            LratActionView::Del(a) => {
                out("1 d ");
                ids(out, a.ids());
            }
        }
        out("0\n");
    }
}

fn serialize(actions: Ref<Proof>) -> Obj<Str> {
    let mut buf = Vec::with_capacity(actions.len().saturating_mul(24));
    print_actions(actions, &mut |s| buf.extend_from_slice(s.as_bytes()));
    Obj::string_of_ascii(&buf)
}

// ---------------------------------------------------------------------------
// 2. Native LRAT checker (`Std.Tactic.BVDecide.LRAT.Internal.check` & `Reflect.verifyCert`)
// ---------------------------------------------------------------------------

/// Dense threshold for flat `Vec<u8>` assignment array; larger atoms spill to `overflow` map.
const DENSE_LIMIT: usize = 16_777_216;

/// Trail-backed assignment for O(touched) rollback between LRAT steps.
/// Encoding in `dense`: `0` = unassigned, `1` = false, `2` = true.
struct Assign {
    dense: Vec<u8>,
    dense_trail: Vec<usize>,
    overflow: FxHashMap<Atom, bool>,
    overflow_trail: Vec<Atom>,
}

impl Assign {
    fn new(initial_vars: usize) -> Self {
        Self {
            dense: vec![0u8; initial_vars.min(DENSE_LIMIT)],
            dense_trail: Vec::with_capacity(64),
            overflow: FxHashMap::default(),
            overflow_trail: Vec::new(),
        }
    }

    #[inline]
    fn checkpoint(&self) -> (usize, usize) {
        (self.dense_trail.len(), self.overflow_trail.len())
    }

    #[inline]
    fn rollback(&mut self, mark: (usize, usize)) {
        while self.dense_trail.len() > mark.0 {
            let v = self.dense_trail.pop().unwrap();
            self.dense[v] = 0;
        }
        while self.overflow_trail.len() > mark.1 {
            let k = self.overflow_trail.pop().unwrap();
            self.overflow.remove(&k);
        }
    }

    #[inline]
    fn get(&self, atom: &Atom) -> Option<bool> {
        match atom {
            Atom::Small(v) if *v < DENSE_LIMIT => match self.dense.get(*v).copied().unwrap_or(0) {
                0 => None,
                1 => Some(false),
                _ => Some(true),
            },
            _ => self.overflow.get(atom).copied(),
        }
    }

    #[inline]
    fn insert(&mut self, atom: &Atom, val: bool) {
        match atom {
            Atom::Small(v) if *v < DENSE_LIMIT => {
                if *v >= self.dense.len() {
                    self.dense.resize(v + 1, 0);
                }
                if self.dense[*v] == 0 {
                    self.dense_trail.push(*v);
                }
                self.dense[*v] = if val { 2 } else { 1 };
            }
            _ => {
                if !self.overflow.contains_key(atom) {
                    self.overflow_trail.push(atom.clone());
                }
                self.overflow.insert(atom.clone(), val);
            }
        }
    }

    /// `Assignment.ofClause`: falsify every literal of `clause`; returns `false` if tautological (`none`).
    #[inline]
    fn load_negated_clause(&mut self, clause: &[Lit]) -> bool {
        for lit in clause {
            if let Some(value) = self.get(&lit.atom) {
                if value == lit.pol {
                    return false;
                }
            } else {
                self.insert(&lit.atom, !lit.pol);
            }
        }
        true
    }

    /// `Assignment.extendOfClauseWithout`: falsify every literal of `clause` except `skip`; returns `false` if `none`.
    #[inline]
    fn extend_negated_without(&mut self, clause: &[Lit], skip: &Lit) -> bool {
        for lit in clause {
            if lit == skip {
                continue;
            }
            if let Some(value) = self.get(&lit.atom) {
                if value == lit.pol {
                    return false;
                }
            } else {
                self.insert(&lit.atom, !lit.pol);
            }
        }
        true
    }
}

#[derive(PartialEq, Eq)]
enum PropagateResult {
    Conflict,
    Extended,
    Error,
}

struct CheckState {
    formula: Vec<Option<Vec<Lit>>>,
    assign: Assign,
}

impl CheckState {
    fn from_cnf(cnf: Ref<'_, Cnf>) -> Self {
        let mut formula = Vec::with_capacity(cnf.len() + 64);
        let mut max_var = 0usize;
        for c in cnf.iter() {
            let atoms = c.atoms();
            let pols = c.polarities();
            let pol_bytes = pols.as_slice();
            let n = atoms.len();
            let mut lits = Vec::with_capacity(n);
            for i in 0..n {
                let atom = Atom::from_nat(atoms.get(i).expect("clause atom"));
                if let Atom::Small(v) = atom
                    && v < DENSE_LIMIT
                    && v >= max_var
                {
                    max_var = v + 1;
                }
                let pol = pol_bytes.get(i).copied().unwrap_or(0) != 0;
                lits.push(Lit { atom, pol });
            }
            formula.push(Some(lits));
        }
        Self { formula, assign: Assign::new(max_var) }
    }

    #[inline]
    fn get_clause(&self, idx: &Atom) -> Option<&[Lit]> {
        let i = idx.as_small()?.saturating_sub(1);
        self.formula.get(i)?.as_deref()
    }

    #[inline]
    fn delete_one(&mut self, idx: &Atom) {
        if let Some(i) = idx.as_small().map(|x| x.saturating_sub(1))
            && let Some(slot) = self.formula.get_mut(i)
        {
            *slot = None;
        }
    }

    /// Exact port of `Std.Tactic.BVDecide.LRAT.Internal.State.propagateHints` (`Rup.lean:27-57`).
    fn propagate_hints(&mut self, hints: &[Atom]) -> PropagateResult {
        for hint_idx in hints {
            let Some(i) = hint_idx.as_small().map(|x| x.saturating_sub(1)) else {
                return PropagateResult::Error;
            };
            let Some(Some(hint_clause)) = self.formula.get(i) else {
                return PropagateResult::Error;
            };
            let mut unit: Option<Atom> = None;
            for lit in hint_clause {
                match self.assign.get(&lit.atom) {
                    Some(value) => {
                        if value == lit.pol {
                            match &unit {
                                Some(u) if *u == lit.atom => continue,
                                Some(_) => return PropagateResult::Error,
                                None => unit = Some(lit.atom.clone()),
                            }
                        } else if unit.as_ref() == Some(&lit.atom) {
                            return PropagateResult::Error;
                        }
                    }
                    None => {
                        if unit.is_none() {
                            unit = Some(lit.atom.clone());
                            self.assign.insert(&lit.atom, lit.pol);
                        } else {
                            return PropagateResult::Error;
                        }
                    }
                }
            }
            if unit.is_none() {
                return PropagateResult::Conflict;
            }
        }
        PropagateResult::Extended
    }

    fn check_rup(&mut self, clause: &[Lit], rup_hints: &[Atom]) -> bool {
        let mark = self.assign.checkpoint();
        let ok = if !self.assign.load_negated_clause(clause) {
            true
        } else {
            self.propagate_hints(rup_hints) == PropagateResult::Conflict
        };
        self.assign.rollback(mark);
        ok
    }

    /// Exact port of `Std.Tactic.BVDecide.LRAT.Internal.State.checkRat` (`Rat.lean:22-47`).
    fn check_rat(&mut self, clause: &[Lit], pivot: &Lit, rup_hints: &[Atom], rat_hints: &[(Atom, Vec<Atom>)]) -> bool {
        if !clause.contains(pivot) {
            return false;
        }
        let mark = self.assign.checkpoint();
        if !self.assign.load_negated_clause(clause) {
            self.assign.rollback(mark);
            return true;
        }
        match self.propagate_hints(rup_hints) {
            PropagateResult::Conflict => {
                self.assign.rollback(mark);
                return true;
            }
            PropagateResult::Error => {
                self.assign.rollback(mark);
                return false;
            }
            PropagateResult::Extended => {}
        }
        let neg_pivot = pivot.negate();
        // `checkRatHintsExhaustive`: every live clause containing `neg_pivot` must appear in `rat_hints`.
        let set: FxHashSet<&Atom> = rat_hints.iter().map(|(id, _)| id).collect();
        for (i, slot) in self.formula.iter().enumerate() {
            if let Some(c) = slot
                && c.contains(&neg_pivot)
                && !set.contains(&Atom::Small(i + 1))
            {
                self.assign.rollback(mark);
                return false;
            }
        }
        for (idx, hints) in rat_hints {
            let Some(c) = self.get_clause(idx) else {
                self.assign.rollback(mark);
                return false;
            };
            let c_owned = c.to_vec();
            let inner = self.assign.checkpoint();
            let ok = if !self.assign.extend_negated_without(&c_owned, &neg_pivot) {
                true
            } else {
                self.propagate_hints(hints) == PropagateResult::Conflict
            };
            self.assign.rollback(inner);
            if !ok {
                self.assign.rollback(mark);
                return false;
            }
        }
        self.assign.rollback(mark);
        true
    }

    fn check_raw_actions(&mut self, actions: &[RawAction]) -> bool {
        for action in actions {
            match action {
                RawAction::AddEmpty { rup } => {
                    return self.check_rup(&[], rup);
                }
                RawAction::AddRup { clause, rup } => {
                    if !self.check_rup(clause, rup) {
                        return false;
                    }
                    self.formula.push(Some(clause.clone()));
                }
                RawAction::AddRat { clause, pivot, rup, rat } => {
                    if !self.check_rat(clause, pivot, rup, rat) {
                        return false;
                    }
                    self.formula.push(Some(clause.clone()));
                }
                RawAction::Del { ids } => {
                    for idx in ids {
                        self.delete_one(idx);
                    }
                }
            }
        }
        false
    }

    fn check_lean_actions(&mut self, actions: Ref<'_, Proof>) -> bool {
        let mut hints_buf: Vec<Atom> = Vec::new();
        for action in actions.iter() {
            match action.view() {
                LratActionView::AddEmpty(a) => {
                    hints_buf.clear();
                    hints_buf.extend(a.rup_hints().iter().map(Atom::from_nat));
                    return self.check_rup(&[], &hints_buf);
                }
                LratActionView::AddRup(a) => {
                    let clause = convert_lean_clause(a.c());
                    hints_buf.clear();
                    hints_buf.extend(a.rup_hints().iter().map(Atom::from_nat));
                    if !self.check_rup(&clause, &hints_buf) {
                        return false;
                    }
                    self.formula.push(Some(clause));
                }
                LratActionView::AddRat(a) => {
                    let clause = convert_lean_clause(a.c());
                    let p = a.pivot();
                    let pivot = Lit {
                        atom: Atom::from_nat(p.fst()).pred(),
                        pol: p.snd().downcast::<lean_rt::view::Bool>().expect("pivot polarity").get(),
                    };
                    hints_buf.clear();
                    hints_buf.extend(a.rup_hints().iter().map(Atom::from_nat));
                    let rat: Vec<(Atom, Vec<Atom>)> = a
                        .rat_hints()
                        .iter()
                        .map(|h| (Atom::from_nat(h.fst()), h.snd().iter().map(Atom::from_nat).collect()))
                        .collect();
                    if !self.check_rat(&clause, &pivot, &hints_buf, &rat) {
                        return false;
                    }
                    self.formula.push(Some(clause));
                }
                LratActionView::Del(a) => {
                    for idx in a.ids().iter() {
                        self.delete_one(&Atom::from_nat(idx));
                    }
                }
            }
        }
        false
    }
}

fn convert_lean_clause(clause: Ref<'_, Array<Any>>) -> Vec<Lit> {
    let mut out = Vec::with_capacity(clause.len());
    for lit in clause.iter() {
        let n = lit.downcast::<Int>().expect("a clause literal");
        if let Some(x) = n.small() {
            if x > 0 {
                out.push(Lit { atom: Atom::Small((x as usize) - 1), pol: true });
            } else if x < 0 {
                out.push(Lit { atom: Atom::Small((x.unsigned_abs() as usize) - 1), pol: false });
            }
        } else {
            let b = n.big();
            match b.sign() {
                Sign::Plus => {
                    let (_, mag) = b.into_parts();
                    out.push(Lit { atom: Atom::from_big_uint(mag).pred(), pol: true });
                }
                Sign::Minus => {
                    let (_, mag) = b.into_parts();
                    out.push(Lit { atom: Atom::from_big_uint(mag).pred(), pol: false });
                }
                Sign::NoSign => {}
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// 3. Native LRAT trimmer (`Lean.Meta.Tactic.BVDecide.LRAT.trim`)
// ---------------------------------------------------------------------------

/// Exact port of `Lean.Meta.Tactic.BVDecide.LRAT.trim` (`Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean`).
fn trim_lean_proof(proof: Ref<'_, Proof>) -> Result<Obj<Proof>, &'static str> {
    let n = proof.len();
    let mut initial_id: Option<usize> = None;
    for i in 0..n {
        let act = proof.get(i).unwrap();
        match act.view() {
            LratActionView::AddEmpty(a) => { initial_id = Some(a.id_().small().expect("LRAT step id fits usize")); break; }
            LratActionView::AddRup(a) => { initial_id = Some(a.id_().small().expect("LRAT step id fits usize")); break; }
            LratActionView::AddRat(a) => { initial_id = Some(a.id_().small().expect("LRAT step id fits usize")); break; }
            LratActionView::Del(_) => {}
        }
    }
    let initial_id = initial_id.ok_or("LRAT proof doesn't contain a proper first proof step.")?;

    let mut empty_id: Option<usize> = None;
    for i in (0..n).rev() {
        if let LratActionView::AddEmpty(a) = proof.get(i).unwrap().view() {
            empty_id = Some(a.id_().small().expect("LRAT empty id fits usize"));
            break;
        }
    }
    let empty_id = empty_id.ok_or("LRAT proof doesn't contain the empty clause.")?;

    // Build `id -> index in proof` map (later overwrites earlier, matching `HashMap.insert`).
    let mut by_id: FxHashMap<usize, usize> = FxHashMap::with_capacity_and_hasher(n, Default::default());
    for i in 0..n {
        let act = proof.get(i).unwrap();
        let step_id = match act.view() {
            LratActionView::AddEmpty(a) => Some(a.id_().small().expect("LRAT step id")),
            LratActionView::AddRup(a) => Some(a.id_().small().expect("LRAT step id")),
            LratActionView::AddRat(a) => Some(a.id_().small().expect("LRAT step id")),
            LratActionView::Del(_) => None,
        };
        if let Some(sid) = step_id {
            by_id.insert(sid, i);
        }
    }
    let proof_count = by_id.len();
    let mut used = vec![false; proof_count];
    let mut last_use = vec![-1i64; initial_id.saturating_add(proof_count)];
    let mut mapped = vec![0usize; proof_count];

    let update_last_use = |last_use: &mut [i64], hint: usize, user: usize| {
        if let Some(slot) = last_use.get_mut(hint) {
            let u = user as i64;
            if u > *slot {
                *slot = u;
            }
        }
    };

    // DFS use-def analysis from `empty_id`.
    let mut worklist = vec![empty_id];
    while let Some(cur_id) = worklist.pop() {
        let idx = cur_id.saturating_sub(initial_id);
        if used.get(idx).copied().unwrap_or(false) {
            continue;
        }
        if cur_id >= initial_id
            && let Some(slot) = used.get_mut(idx)
        {
            *slot = true;
        }
        let Some(&pos) = by_id.get(&cur_id) else {
            continue;
        };
        match proof.get(pos).unwrap().view() {
            LratActionView::AddEmpty(a) => {
                for h in a.rup_hints().iter() {
                    let hv = h.small().expect("hint id");
                    update_last_use(&mut last_use, hv, cur_id);
                    worklist.push(hv);
                }
            }
            LratActionView::AddRup(a) => {
                for h in a.rup_hints().iter() {
                    let hv = h.small().expect("hint id");
                    update_last_use(&mut last_use, hv, cur_id);
                    worklist.push(hv);
                }
            }
            LratActionView::AddRat(a) => {
                let mut rat_flat = Vec::new();
                for h in a.rup_hints().iter() {
                    let hv = h.small().expect("hint id");
                    update_last_use(&mut last_use, hv, cur_id);
                }
                for rh in a.rat_hints().iter() {
                    let a_id = rh.fst().small().expect("rat hint id");
                    update_last_use(&mut last_use, a_id, cur_id);
                    rat_flat.push(a_id);
                    for h in rh.snd().iter() {
                        let hv = h.small().expect("rat subhint id");
                        update_last_use(&mut last_use, hv, cur_id);
                        rat_flat.push(hv);
                    }
                }
                worklist.extend(rat_flat);
                for h in a.rup_hints().iter() {
                    worklist.push(h.small().expect("hint id"));
                }
            }
            LratActionView::Del(_) => {}
        }
    }

    let map_ident = |mapped: &[usize], ident: usize| -> usize {
        if ident < initial_id {
            ident
        } else {
            mapped.get(ident - initial_id).copied().unwrap_or(0)
        }
    };

    let mut next_mapped = initial_id;
    let mut new_proof: Vec<Obj<Action>> = Vec::new();
    let mut del_buf: Vec<Obj<Nat>> = Vec::new();
    let mut rup_buf: Vec<Obj<Nat>> = Vec::new();
    let mut rat_buf: Vec<Obj<Resolution>> = Vec::new();

    for cur_id in initial_id..=empty_id {
        let idx = cur_id - initial_id;
        if !used.get(idx).copied().unwrap_or(false) {
            continue;
        }
        if let Some(slot) = mapped.get_mut(idx) {
            *slot = next_mapped;
        }
        let pos = by_id.remove(&cur_id).expect("used step exists in proof map");
        let step = proof.get(pos).unwrap();
        del_buf.clear();
        let new_step = match step.view() {
            LratActionView::AddEmpty(a) => {
                rup_buf.clear();
                for h in a.rup_hints().iter() {
                    let hv = h.small().expect("hint id");
                    rup_buf.push(Obj::small(map_ident(&mapped, hv)));
                }
                Obj::add_empty(Obj::small(next_mapped), finish(&mut rup_buf))
            }
            LratActionView::AddRup(a) => {
                rup_buf.clear();
                for h in a.rup_hints().iter() {
                    let hv = h.small().expect("hint id");
                    if cur_id != empty_id && last_use.get(hv).copied().unwrap_or(-1) == cur_id as i64 {
                        del_buf.push(Obj::small(map_ident(&mapped, hv)));
                    }
                    rup_buf.push(Obj::small(map_ident(&mapped, hv)));
                }
                Obj::add_rup(Obj::small(next_mapped), a.c().to_owned(), finish(&mut rup_buf))
            }
            LratActionView::AddRat(a) => {
                rup_buf.clear();
                for h in a.rup_hints().iter() {
                    let hv = h.small().expect("hint id");
                    if cur_id != empty_id && last_use.get(hv).copied().unwrap_or(-1) == cur_id as i64 {
                        del_buf.push(Obj::small(map_ident(&mapped, hv)));
                    }
                    rup_buf.push(Obj::small(map_ident(&mapped, hv)));
                }
                let rup_arr = finish(&mut rup_buf);
                rat_buf.clear();
                for rh in a.rat_hints().iter() {
                    let a_id = rh.fst().small().expect("rat hint id");
                    if cur_id != empty_id && last_use.get(a_id).copied().unwrap_or(-1) == cur_id as i64 {
                        del_buf.push(Obj::small(map_ident(&mapped, a_id)));
                    }
                    rup_buf.clear();
                    for h in rh.snd().iter() {
                        let hv = h.small().expect("rat subhint id");
                        if cur_id != empty_id && last_use.get(hv).copied().unwrap_or(-1) == cur_id as i64 {
                            del_buf.push(Obj::small(map_ident(&mapped, hv)));
                        }
                        rup_buf.push(Obj::small(map_ident(&mapped, hv)));
                    }
                    rat_buf.push(Obj::pair(Obj::small(map_ident(&mapped, a_id)), finish(&mut rup_buf)));
                }
                Obj::add_rat(
                    Obj::small(next_mapped),
                    a.c().to_owned(),
                    a.pivot().to_owned(),
                    rup_arr,
                    finish(&mut rat_buf),
                )
            }
            LratActionView::Del(_) => unreachable!(),
        };
        new_proof.push(new_step);
        if !del_buf.is_empty() {
            new_proof.push(Obj::<Action>::del(finish(&mut del_buf)));
        }
        next_mapped += 1;
    }
    Ok(finish(&mut new_proof))
}

// ---------------------------------------------------------------------------
// 4. Native DIMACS formatter (`Std.Sat.CNF.dimacs`)
// ---------------------------------------------------------------------------

fn print_dimacs_body(cnf: Ref<'_, Cnf>, out: &mut impl FnMut(&str)) -> Atom {
    let mut max_lit = Atom::Small(0);
    let mut buf = itoa::Buffer::new();
    for c in cnf.iter() {
        let atoms = c.atoms();
        let pols = c.polarities();
        let pol_bytes = pols.as_slice();
        let n = atoms.len();
        for i in 0..n {
            let nat = atoms.get(i).expect("clause atom");
            let pol = pol_bytes.get(i).copied().unwrap_or(0) != 0;
            if let Some(x) = nat.small() {
                if let Atom::Small(m) = max_lit {
                    if x > m {
                        max_lit = Atom::Small(x);
                    }
                }
                if !pol {
                    out("-");
                }
                if let Some(xp1) = x.checked_add(1) {
                    out(buf.format(xp1));
                } else {
                    let big = BigUint::from(x) + 1u8;
                    out(&big.to_string());
                }
            } else {
                let (_, mag) = nat.big().into_parts();
                let cur = Atom::from_big_uint(mag.clone());
                if cur > max_lit {
                    max_lit = cur;
                }
                if !pol {
                    out("-");
                }
                let big = mag + 1u8;
                out(&big.to_string());
            }
            out(" ");
        }
        out("0\n");
    }
    max_lit
}

fn cnf_dimacs(cnf: Ref<'_, Cnf>) -> Obj<Str> {
    let mut body = Vec::with_capacity(cnf.len().saturating_mul(16));
    let max_lit = print_dimacs_body(cnf, &mut |s| body.extend_from_slice(s.as_bytes()));
    let num_vars = match max_lit {
        Atom::Small(x) => match x.checked_add(1) {
            Some(v) => v.to_string(),
            None => (BigUint::from(x) + 1u8).to_string(),
        },
        Atom::Big(b) => (b.as_ref() + 1u8).to_string(),
    };
    let header = format!("p cnf {num_vars} {}\n", cnf.len());
    let total = header.len().checked_add(body.len()).expect("DIMACS total size");
    let body_str = std::str::from_utf8(&body).expect("DIMACS body is ASCII");
    Obj::string_from_parts(total, |mut out| {
        out(&header);
        out(body_str);
    })
}

// ---------------------------------------------------------------------------
// 4b. Streaming flat u32 LRAT checker (`verifyCert` fast path)
// ---------------------------------------------------------------------------

/// Maximum atom index handled by the packed `u32` fast checker (`(atom << 1) | pol` fits in `u32`).
const MAX_FAST_ATOM: u32 = (DENSE_LIMIT as u32) - 1;
const DELETED_CLAUSE: u32 = u32::MAX;

#[inline]
fn pack_lit(atom: u32, pol: bool) -> u32 {
    (atom << 1) | (pol as u32)
}

#[inline]
fn lit_atom(lit: u32) -> usize {
    (lit >> 1) as usize
}

#[inline]
fn lit_pol(lit: u32) -> bool {
    (lit & 1) != 0
}

#[inline]
fn lit_neg(lit: u32) -> u32 {
    lit ^ 1
}

struct FastChecker {
    lits: Vec<u32>,
    clauses: Vec<(u32, u32)>,
    dense: Vec<u8>,
    trail: Vec<u32>,
    clause_buf: Vec<u32>,
    rup_buf: Vec<u32>,
    rat_pairs: Vec<(u32, u32, u32)>,
    rat_hints: Vec<u32>,
}

enum FastStep {
    Eof,
    Ok,
    Done(bool),
    Err,
    Overflow,
}

impl FastChecker {
    fn reset_from_cnf(&mut self, cnf: Ref<'_, Cnf>) -> Option<()> {
        self.lits.clear();
        self.clauses.clear();
        self.trail.clear();
        self.clause_buf.clear();
        self.rup_buf.clear();
        self.rat_pairs.clear();
        self.rat_hints.clear();
        let n_clauses = cnf.len();
        self.lits.reserve(n_clauses.saturating_mul(4));
        self.clauses.reserve(n_clauses + 64);
        let mut max_var: usize = 0;
        for c in cnf.iter() {
            let atoms = c.atoms();
            let pol_bytes = c.polarities().as_slice();
            let n = atoms.len();
            let off = u32::try_from(self.lits.len()).ok()?;
            let len = u32::try_from(n).ok()?;
            if len == DELETED_CLAUSE {
                return None;
            }
            for i in 0..n {
                let v = atoms.get(i)?.small()?;
                if v > MAX_FAST_ATOM as usize {
                    return None;
                }
                if v >= max_var {
                    max_var = v + 1;
                }
                let pol = pol_bytes.get(i).copied().unwrap_or(0) != 0;
                self.lits.push(pack_lit(v as u32, pol));
            }
            self.clauses.push((off, len));
        }
        if self.dense.len() < max_var {
            self.dense.resize(max_var, 0);
        }
        Some(())
    }

    #[cfg(test)]
    fn from_cnf(cnf: Ref<'_, Cnf>) -> Option<Self> {
        let mut me = Self {
            lits: Vec::new(),
            clauses: Vec::new(),
            dense: Vec::new(),
            trail: Vec::with_capacity(64),
            clause_buf: Vec::with_capacity(32),
            rup_buf: Vec::with_capacity(64),
            rat_pairs: Vec::new(),
            rat_hints: Vec::new(),
        };
        me.reset_from_cnf(cnf)?;
        Some(me)
    }

    /// Release oversized scratch allocations after an outlier proof so resident memory stays bounded.
    fn trim_excess_capacity(&mut self) {
        const MAX_KEEP_LITS: usize = 8 * 1024 * 1024; // 32 MiB
        const MAX_KEEP_CLAUSES: usize = 2 * 1024 * 1024; // 16 MiB
        const MAX_KEEP_DENSE: usize = 4 * 1024 * 1024; // 4 MiB
        self.rollback(0);
        if self.lits.capacity() > MAX_KEEP_LITS {
            self.lits = Vec::new();
        }
        if self.clauses.capacity() > MAX_KEEP_CLAUSES {
            self.clauses = Vec::new();
        }
        if self.dense.capacity() > MAX_KEEP_DENSE {
            self.dense = Vec::new();
        }
    }

    #[inline]
    fn ensure_var(&mut self, atom: usize) -> bool {
        if atom < self.dense.len() {
            return true;
        }
        if atom >= DENSE_LIMIT {
            return false;
        }
        self.dense.resize(atom + 1, 0);
        true
    }

    #[inline]
    fn rollback(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let v = self.trail.pop().unwrap() as usize;
            self.dense[v] = 0;
        }
    }

    #[inline]
    fn assign_val(&mut self, atom: usize, val: bool) {
        if self.dense[atom] == 0 {
            self.trail.push(atom as u32);
        }
        self.dense[atom] = if val { 2 } else { 1 };
    }

    #[inline]
    fn load_negated_clause(&mut self, clause: &[u32]) -> bool {
        for &lit in clause {
            let atom = lit_atom(lit);
            let pol = lit_pol(lit);
            let cur = self.dense[atom];
            if cur != 0 {
                if (cur == 2) == pol {
                    return false;
                }
            } else {
                self.assign_val(atom, !pol);
            }
        }
        true
    }

    #[inline]
    fn extend_negated_without(&mut self, off: u32, len: u32, skip: u32) -> bool {
        let start = off as usize;
        let end = start + len as usize;
        for i in start..end {
            let lit = self.lits[i];
            if lit == skip {
                continue;
            }
            let atom = lit_atom(lit);
            let pol = lit_pol(lit);
            let cur = self.dense[atom];
            if cur != 0 {
                if (cur == 2) == pol {
                    return false;
                }
            } else {
                self.assign_val(atom, !pol);
            }
        }
        true
    }

    #[inline]
    fn propagate_hints_slice(&mut self, hints: &[u32]) -> PropagateResult {
        for &hint_idx in hints {
            let i = hint_idx.saturating_sub(1) as usize;
            let Some(&(off, len)) = self.clauses.get(i) else {
                return PropagateResult::Error;
            };
            if len == DELETED_CLAUSE {
                return PropagateResult::Error;
            }
            let start = off as usize;
            let end = start + len as usize;
            let mut unit: u32 = u32::MAX;
            for j in start..end {
                let lit = self.lits[j];
                let atom = lit_atom(lit);
                let pol = lit_pol(lit);
                let cur = self.dense[atom];
                if cur != 0 {
                    if (cur == 2) == pol {
                        if unit == u32::MAX {
                            unit = atom as u32;
                        } else if unit != atom as u32 {
                            return PropagateResult::Error;
                        }
                    } else if unit == atom as u32 {
                        return PropagateResult::Error;
                    }
                } else if unit == u32::MAX {
                    unit = atom as u32;
                    self.dense[atom] = if pol { 2 } else { 1 };
                    self.trail.push(atom as u32);
                } else {
                    return PropagateResult::Error;
                }
            }
            if unit == u32::MAX {
                return PropagateResult::Conflict;
            }
        }
        PropagateResult::Extended
    }

    #[inline]
    fn check_rup_buf(&mut self) -> bool {
        let mark = self.trail.len();
        // Borrow disjoint fields via local swap-less iteration over `clause_buf` / `rup_buf`.
        let mut taut = false;
        for idx in 0..self.clause_buf.len() {
            let lit = self.clause_buf[idx];
            let atom = lit_atom(lit);
            let pol = lit_pol(lit);
            let cur = self.dense[atom];
            if cur != 0 {
                if (cur == 2) == pol {
                    taut = true;
                    break;
                }
            } else {
                self.dense[atom] = if !pol { 2 } else { 1 };
                self.trail.push(atom as u32);
            }
        }
        let ok = if taut {
            true
        } else {
            let hints = std::mem::take(&mut self.rup_buf);
            let res = self.propagate_hints_slice(&hints);
            self.rup_buf = hints;
            res == PropagateResult::Conflict
        };
        self.rollback(mark);
        ok
    }

    fn check_rat_buf(&mut self, pivot: u32) -> bool {
        if !self.clause_buf.contains(&pivot) {
            return false;
        }
        let mark = self.trail.len();
        let clause = std::mem::take(&mut self.clause_buf);
        let ok_load = self.load_negated_clause(&clause);
        self.clause_buf = clause;
        if !ok_load {
            self.rollback(mark);
            return true;
        }
        let rup = std::mem::take(&mut self.rup_buf);
        let prop = self.propagate_hints_slice(&rup);
        self.rup_buf = rup;
        match prop {
            PropagateResult::Conflict => {
                self.rollback(mark);
                return true;
            }
            PropagateResult::Error => {
                self.rollback(mark);
                return false;
            }
            PropagateResult::Extended => {}
        }
        let neg_pivot = lit_neg(pivot);
        let set: FxHashSet<u32> = self.rat_pairs.iter().map(|&(id, _, _)| id).collect();
        for (i, &(off, len)) in self.clauses.iter().enumerate() {
            if len == DELETED_CLAUSE {
                continue;
            }
            let slice = &self.lits[off as usize..off as usize + len as usize];
            if slice.contains(&neg_pivot) && !set.contains(&((i + 1) as u32)) {
                self.rollback(mark);
                return false;
            }
        }
        let rat_pairs = std::mem::take(&mut self.rat_pairs);
        let rat_hints = std::mem::take(&mut self.rat_hints);
        let mut all_ok = true;
        for &(idx, hoff, hlen) in &rat_pairs {
            let ci = idx.saturating_sub(1) as usize;
            let Some(&(coff, clen)) = self.clauses.get(ci) else {
                all_ok = false;
                break;
            };
            if clen == DELETED_CLAUSE {
                all_ok = false;
                break;
            }
            let inner = self.trail.len();
            let ok = if !self.extend_negated_without(coff, clen, neg_pivot) {
                true
            } else {
                let hslice = &rat_hints[hoff as usize..hoff as usize + hlen as usize];
                self.propagate_hints_slice(hslice) == PropagateResult::Conflict
            };
            self.rollback(inner);
            if !ok {
                all_ok = false;
                break;
            }
        }
        self.rat_pairs = rat_pairs;
        self.rat_hints = rat_hints;
        self.rollback(mark);
        all_ok
    }

    #[inline]
    fn push_clause_buf(&mut self) -> bool {
        let Some(off) = u32::try_from(self.lits.len()).ok() else {
            return false;
        };
        let Some(len) = u32::try_from(self.clause_buf.len()).ok() else {
            return false;
        };
        if len == DELETED_CLAUSE {
            return false;
        }
        self.lits.extend_from_slice(&self.clause_buf);
        self.clauses.push((off, len));
        true
    }

    fn verify_text(&mut self, bytes: &[u8]) -> Option<bool> {
        let mut pos = 0usize;
        let len = bytes.len();
        loop {
            // Skip comments (`c ... \r?\n`)
            while pos < len && bytes[pos] == b'c' {
                pos += 1;
                while pos < len && bytes[pos] != b'\n' {
                    pos += 1;
                }
                if pos >= len {
                    return Some(false);
                }
                pos += 1;
            }
            if pos >= len {
                return Some(false);
            }
            match self.step_text(bytes, &mut pos) {
                FastStep::Eof => return Some(false),
                FastStep::Ok => {}
                FastStep::Done(ok) => {
                    if !ok {
                        return Some(false);
                    }
                    // Parse-first semantics: validate remaining bytes to EOF.
                    return validate_text_tail(bytes, pos);
                }
                FastStep::Err => return Some(false),
                FastStep::Overflow => return None,
            }
        }
    }

    fn step_text(&mut self, bytes: &[u8], pos: &mut usize) -> FastStep {
        let len = bytes.len();
        // Parse leading positive step ID (ignored by checker, validated for grammar).
        let Some(_id) = parse_text_u32_pos(bytes, pos) else {
            return if *pos < len && matches!(bytes[*pos], b'1'..=b'9') {
                FastStep::Overflow
            } else {
                FastStep::Err
            };
        };
        if *pos >= len || bytes[*pos] != b' ' {
            return FastStep::Err;
        }
        *pos += 1;
        if *pos < len && bytes[*pos] == b'd' {
            *pos += 1;
            if *pos >= len || bytes[*pos] != b' ' {
                return FastStep::Err;
            }
            *pos += 1;
            loop {
                if *pos < len && bytes[*pos] == b'0' {
                    *pos += 1;
                    break;
                }
                let Some(del_id) = parse_text_u32_pos(bytes, pos) else {
                    return if *pos < len && matches!(bytes[*pos], b'1'..=b'9') {
                        FastStep::Overflow
                    } else {
                        FastStep::Err
                    };
                };
                if *pos >= len || bytes[*pos] != b' ' {
                    return FastStep::Err;
                }
                *pos += 1;
                let ci = del_id.saturating_sub(1) as usize;
                if let Some(slot) = self.clauses.get_mut(ci) {
                    slot.1 = DELETED_CLAUSE;
                }
            }
            if !eat_eol(bytes, pos) {
                return FastStep::Err;
            }
            return FastStep::Ok;
        }

        // Parse clause literals until `0`
        self.clause_buf.clear();
        loop {
            if *pos < len && bytes[*pos] == b'0' {
                *pos += 1;
                break;
            }
            let neg = if *pos < len && bytes[*pos] == b'-' {
                *pos += 1;
                true
            } else {
                false
            };
            let Some(mag) = parse_text_u32_pos(bytes, pos) else {
                return if *pos < len && matches!(bytes[*pos], b'1'..=b'9') {
                    FastStep::Overflow
                } else {
                    FastStep::Err
                };
            };
            let atom = mag - 1;
            if atom > MAX_FAST_ATOM || !self.ensure_var(atom as usize) {
                return FastStep::Overflow;
            }
            if *pos >= len || bytes[*pos] != b' ' {
                return FastStep::Err;
            }
            *pos += 1;
            self.clause_buf.push(pack_lit(atom, !neg));
        }
        if *pos >= len || bytes[*pos] != b' ' {
            return FastStep::Err;
        }
        *pos += 1;

        // Parse RUP hints (positive) until `0` or `-id`
        self.rup_buf.clear();
        while *pos < len && matches!(bytes[*pos], b'1'..=b'9') {
            let Some(h) = parse_text_u32_pos(bytes, pos) else {
                return FastStep::Overflow;
            };
            if *pos >= len || bytes[*pos] != b' ' {
                return FastStep::Err;
            }
            *pos += 1;
            self.rup_buf.push(h);
        }

        // Parse optional RAT hints (`-id h1 h2 ...`)
        self.rat_pairs.clear();
        self.rat_hints.clear();
        while *pos < len && bytes[*pos] == b'-' {
            *pos += 1;
            let Some(neg_id) = parse_text_u32_pos(bytes, pos) else {
                return if *pos < len && matches!(bytes[*pos], b'1'..=b'9') {
                    FastStep::Overflow
                } else {
                    FastStep::Err
                };
            };
            if *pos >= len || bytes[*pos] != b' ' {
                return FastStep::Err;
            }
            *pos += 1;
            let hoff = self.rat_hints.len() as u32;
            while *pos < len && matches!(bytes[*pos], b'1'..=b'9') {
                let Some(h) = parse_text_u32_pos(bytes, pos) else {
                    return FastStep::Overflow;
                };
                if *pos >= len || bytes[*pos] != b' ' {
                    return FastStep::Err;
                }
                *pos += 1;
                self.rat_hints.push(h);
            }
            let hlen = (self.rat_hints.len() as u32) - hoff;
            self.rat_pairs.push((neg_id, hoff, hlen));
        }
        if *pos >= len || bytes[*pos] != b'0' {
            return FastStep::Err;
        }
        *pos += 1;
        if !eat_eol(bytes, pos) {
            return FastStep::Err;
        }

        if self.clause_buf.is_empty() {
            if !self.rat_pairs.is_empty() {
                return FastStep::Err;
            }
            let ok = self.check_rup_buf();
            return FastStep::Done(ok);
        }
        if self.rat_pairs.is_empty() && !self.rup_buf.is_empty() {
            if !self.check_rup_buf() {
                return FastStep::Done(false);
            }
            if !self.push_clause_buf() {
                return FastStep::Overflow;
            }
            return FastStep::Ok;
        }
        let pivot = self.clause_buf[0];
        if !self.check_rat_buf(pivot) {
            return FastStep::Done(false);
        }
        if !self.push_clause_buf() {
            return FastStep::Overflow;
        }
        FastStep::Ok
    }
}

#[inline]
fn eat_eol(bytes: &[u8], pos: &mut usize) -> bool {
    if *pos < bytes.len() && bytes[*pos] == b'\r' {
        *pos += 1;
    }
    if *pos < bytes.len() && bytes[*pos] == b'\n' {
        *pos += 1;
        true
    } else {
        false
    }
}

#[inline]
fn parse_text_u32_pos(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let start = *pos;
    if start >= bytes.len() || !matches!(bytes[start], b'1'..=b'9') {
        return None;
    }
    let mut v: u32 = (bytes[start] - b'0') as u32;
    let mut i = start + 1;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        v = v.checked_mul(10)?.checked_add((bytes[i] - b'0') as u32)?;
        i += 1;
    }
    *pos = i;
    Some(v)
}

/// Syntax-validate remaining text LRAT actions after `AddEmpty` (returns `None` on u32 overflow so caller falls back).
fn validate_text_tail(bytes: &[u8], mut pos: usize) -> Option<bool> {
    let len = bytes.len();
    loop {
        while pos < len && bytes[pos] == b'c' {
            pos += 1;
            while pos < len && bytes[pos] != b'\n' {
                pos += 1;
            }
            if pos >= len {
                return Some(false);
            }
            pos += 1;
        }
        if pos >= len {
            return Some(true);
        }
        // Validate any remaining actions using the full arbitrary-precision parser so big integers don't falsely reject.
        let mut p = Parser { bytes: &bytes[pos..], pos: 0 };
        return Some(p.actions_raw().is_ok());
    }
}

// ---------------------------------------------------------------------------
// 4c. Flat u32 fused `LratCert.ofFile` (zero intermediate Lean `IntAction` objs)
// ---------------------------------------------------------------------------

enum FlatStep {
    AddEmpty { id: u32, rup: (u32, u32) },
    AddRup { id: u32, clause: (u32, u32), rup: (u32, u32) },
    AddRat { id: u32, clause: (u32, u32), rup: (u32, u32), rat: (u32, u32) },
    Del { ids: (u32, u32) },
}

struct FlatProof {
    steps: Vec<FlatStep>,
    lits: Vec<i32>,
    hints: Vec<u32>,
    rat_pairs: Vec<(u32, u32, u32)>,
}

impl FlatProof {
    fn parse(bytes: &[u8]) -> Option<Self> {
        let mut out = FlatProof {
            steps: Vec::with_capacity(bytes.len() / 16 + 16),
            lits: Vec::with_capacity(bytes.len() / 8 + 16),
            hints: Vec::with_capacity(bytes.len() / 4 + 16),
            rat_pairs: Vec::new(),
        };
        if bytes.is_empty() {
            return Some(out);
        }
        if matches!(bytes[0], b'a' | b'd') {
            out.parse_binary(bytes)?;
        } else {
            out.parse_text(bytes)?;
        }
        Some(out)
    }

    fn parse_binary(&mut self, bytes: &[u8]) -> Option<()> {
        let mut pos = 0usize;
        let len = bytes.len();
        let read_u32 = |pos: &mut usize| -> Option<u32> {
            let mut acc: u64 = 0;
            let mut shift = 0u32;
            loop {
                if *pos >= len || shift >= 35 {
                    return None;
                }
                let b = bytes[*pos];
                *pos += 1;
                acc |= ((b & 0x7f) as u64) << shift;
                if b < 0x80 {
                    break;
                }
                shift += 7;
            }
            if acc == 0 || acc > u32::MAX as u64 {
                return None;
            }
            Some(acc as u32)
        };
        let read_lit = |pos: &mut usize| -> Option<Option<i32>> {
            if *pos < len && bytes[*pos] == 0 {
                *pos += 1;
                return Some(None);
            }
            let raw = read_u32(pos)?;
            let mag = (raw >> 1) as i64;
            if mag == 0 || mag > i32::MAX as i64 {
                return None;
            }
            let signed = if (raw & 1) != 0 { -mag } else { mag };
            Some(Some(signed as i32))
        };
        while pos < len {
            let kind = bytes[pos];
            pos += 1;
            if kind == b'd' {
                let off = u32::try_from(self.hints.len()).ok()?;
                loop {
                    let Some(v) = read_lit(&mut pos)? else { break };
                    if v <= 0 {
                        return None;
                    }
                    self.hints.push(v as u32);
                }
                let count = (self.hints.len() as u32) - off;
                self.steps.push(FlatStep::Del { ids: (off, count) });
            } else if kind == b'a' {
                let raw_id = read_u32(&mut pos)?;
                if (raw_id & 1) != 0 {
                    return None;
                }
                let id = raw_id >> 1;
                if id == 0 {
                    return None;
                }
                let coff = u32::try_from(self.lits.len()).ok()?;
                loop {
                    let Some(lit) = read_lit(&mut pos)? else { break };
                    self.lits.push(lit);
                }
                let clen = (self.lits.len() as u32) - coff;

                let roff = u32::try_from(self.hints.len()).ok()?;
                let rat_off = u32::try_from(self.rat_pairs.len()).ok()?;
                let mut cur_rat_neg: Option<u32> = None;
                let mut cur_rat_hoff = 0u32;
                let mut rup_len = 0u32;
                loop {
                    let Some(v) = read_lit(&mut pos)? else { break };
                    if v > 0 {
                        self.hints.push(v as u32);
                        if cur_rat_neg.is_none() {
                            rup_len += 1;
                        }
                    } else {
                        if let Some(prev_neg) = cur_rat_neg {
                            let hlen = (self.hints.len() as u32) - cur_rat_hoff;
                            self.rat_pairs.push((prev_neg, cur_rat_hoff, hlen));
                        }
                        cur_rat_neg = Some(v.unsigned_abs());
                        cur_rat_hoff = u32::try_from(self.hints.len()).ok()?;
                    }
                }
                if let Some(prev_neg) = cur_rat_neg {
                    let hlen = (self.hints.len() as u32) - cur_rat_hoff;
                    self.rat_pairs.push((prev_neg, cur_rat_hoff, hlen));
                }
                let rat_len = (self.rat_pairs.len() as u32) - rat_off;
                if clen == 0 {
                    if rat_len != 0 {
                        return None;
                    }
                    self.steps.push(FlatStep::AddEmpty { id, rup: (roff, rup_len) });
                } else if rat_len == 0 && rup_len != 0 {
                    self.steps.push(FlatStep::AddRup { id, clause: (coff, clen), rup: (roff, rup_len) });
                } else {
                    self.steps.push(FlatStep::AddRat {
                        id,
                        clause: (coff, clen),
                        rup: (roff, rup_len),
                        rat: (rat_off, rat_len),
                    });
                }
            } else {
                return None;
            }
        }
        Some(())
    }

    fn parse_text(&mut self, bytes: &[u8]) -> Option<()> {
        let mut pos = 0usize;
        let len = bytes.len();
        loop {
            while pos < len && bytes[pos] == b'c' {
                pos += 1;
                while pos < len && bytes[pos] != b'\n' {
                    pos += 1;
                }
                if pos >= len {
                    return None;
                }
                pos += 1;
            }
            if pos >= len {
                return Some(());
            }
            let id = parse_text_u32_pos(bytes, &mut pos)?;
            if pos >= len || bytes[pos] != b' ' {
                return None;
            }
            pos += 1;
            if pos < len && bytes[pos] == b'd' {
                pos += 1;
                if pos >= len || bytes[pos] != b' ' {
                    return None;
                }
                pos += 1;
                let off = u32::try_from(self.hints.len()).ok()?;
                loop {
                    if pos < len && bytes[pos] == b'0' {
                        pos += 1;
                        break;
                    }
                    let did = parse_text_u32_pos(bytes, &mut pos)?;
                    if pos >= len || bytes[pos] != b' ' {
                        return None;
                    }
                    pos += 1;
                    self.hints.push(did);
                }
                if !eat_eol(bytes, &mut pos) {
                    return None;
                }
                let count = (self.hints.len() as u32) - off;
                self.steps.push(FlatStep::Del { ids: (off, count) });
                continue;
            }
            let coff = u32::try_from(self.lits.len()).ok()?;
            loop {
                if pos < len && bytes[pos] == b'0' {
                    pos += 1;
                    break;
                }
                let neg = if pos < len && bytes[pos] == b'-' {
                    pos += 1;
                    true
                } else {
                    false
                };
                let mag = parse_text_u32_pos(bytes, &mut pos)?;
                if mag > i32::MAX as u32 {
                    return None;
                }
                if pos >= len || bytes[pos] != b' ' {
                    return None;
                }
                pos += 1;
                self.lits.push(if neg { -(mag as i32) } else { mag as i32 });
            }
            if pos >= len || bytes[pos] != b' ' {
                return None;
            }
            pos += 1;
            let clen = (self.lits.len() as u32) - coff;

            let roff = u32::try_from(self.hints.len()).ok()?;
            while pos < len && matches!(bytes[pos], b'1'..=b'9') {
                let h = parse_text_u32_pos(bytes, &mut pos)?;
                if pos >= len || bytes[pos] != b' ' {
                    return None;
                }
                pos += 1;
                self.hints.push(h);
            }
            let rup_len = (self.hints.len() as u32) - roff;

            let rat_off = u32::try_from(self.rat_pairs.len()).ok()?;
            while pos < len && bytes[pos] == b'-' {
                pos += 1;
                let neg_id = parse_text_u32_pos(bytes, &mut pos)?;
                if pos >= len || bytes[pos] != b' ' {
                    return None;
                }
                pos += 1;
                let hoff = u32::try_from(self.hints.len()).ok()?;
                while pos < len && matches!(bytes[pos], b'1'..=b'9') {
                    let h = parse_text_u32_pos(bytes, &mut pos)?;
                    if pos >= len || bytes[pos] != b' ' {
                        return None;
                    }
                    pos += 1;
                    self.hints.push(h);
                }
                let hlen = (self.hints.len() as u32) - hoff;
                self.rat_pairs.push((neg_id, hoff, hlen));
            }
            if pos >= len || bytes[pos] != b'0' {
                return None;
            }
            pos += 1;
            if !eat_eol(bytes, &mut pos) {
                return None;
            }
            let rat_len = (self.rat_pairs.len() as u32) - rat_off;
            if clen == 0 {
                if rat_len != 0 {
                    return None;
                }
                self.steps.push(FlatStep::AddEmpty { id, rup: (roff, rup_len) });
            } else if rat_len == 0 && rup_len != 0 {
                self.steps.push(FlatStep::AddRup { id, clause: (coff, clen), rup: (roff, rup_len) });
            } else {
                self.steps.push(FlatStep::AddRat {
                    id,
                    clause: (coff, clen),
                    rup: (roff, rup_len),
                    rat: (rat_off, rat_len),
                });
            }
        }
    }

    fn trim(&self) -> Option<Self> {
        let initial_id = self.steps.iter().find_map(|s| match *s {
            FlatStep::AddEmpty { id, .. } | FlatStep::AddRup { id, .. } | FlatStep::AddRat { id, .. } => Some(id),
            FlatStep::Del { .. } => None,
        })?;
        let empty_id = self.steps.iter().rev().find_map(|s| match *s {
            FlatStep::AddEmpty { id, .. } => Some(id),
            _ => None,
        })?;

        // Track min/max non-del step IDs.
        let mut max_id = initial_id;
        for s in &self.steps {
            match *s {
                FlatStep::AddEmpty { id, .. } | FlatStep::AddRup { id, .. } | FlatStep::AddRat { id, .. } => {
                    if id < initial_id {
                        return None;
                    }
                    if id > max_id {
                        max_id = id;
                    }
                }
                FlatStep::Del { .. } => {}
            }
        }
        let range = (max_id as usize).saturating_sub(initial_id as usize) + 1;
        if range > DENSE_LIMIT || (initial_id as usize).saturating_add(range) > DENSE_LIMIT {
            return None;
        }
        // Dense table: `by_id_dense[id - initial_id] = step_index + 1` (0 = absent).
        let mut by_id_dense = vec![0u32; range];
        let mut proof_count = 0usize;
        for (i, s) in self.steps.iter().enumerate() {
            match *s {
                FlatStep::AddEmpty { id, .. } | FlatStep::AddRup { id, .. } | FlatStep::AddRat { id, .. } => {
                    let slot = &mut by_id_dense[(id - initial_id) as usize];
                    if *slot == 0 {
                        proof_count += 1;
                    }
                    *slot = (i as u32) + 1;
                }
                FlatStep::Del { .. } => {}
            }
        }
        let mut used = vec![false; proof_count];
        let last_use_len = (initial_id as usize).checked_add(proof_count)?;
        if last_use_len > DENSE_LIMIT {
            return None;
        }
        let mut last_use = vec![-1i32; last_use_len];
        let mut mapped = vec![0u32; proof_count];

        let update_last = |last_use: &mut [i32], hint: u32, user: u32| {
            if let Some(slot) = last_use.get_mut(hint as usize) {
                let u = user as i32;
                if u > *slot {
                    *slot = u;
                }
            }
        };

        let mut worklist = Vec::with_capacity(64);
        worklist.push(empty_id);
        let mut rat_flat = Vec::new();
        while let Some(cur_id) = worklist.pop() {
            let idx = cur_id.saturating_sub(initial_id) as usize;
            if used.get(idx).copied().unwrap_or(false) {
                continue;
            }
            if cur_id >= initial_id
                && let Some(slot) = used.get_mut(idx)
            {
                *slot = true;
            }
            if cur_id < initial_id {
                continue;
            }
            let pos1 = by_id_dense.get(idx).copied().unwrap_or(0);
            if pos1 == 0 {
                continue;
            }
            match self.steps[(pos1 - 1) as usize] {
                FlatStep::AddEmpty { rup: (ro, rl), .. } | FlatStep::AddRup { rup: (ro, rl), .. } => {
                    let slice = &self.hints[ro as usize..ro as usize + rl as usize];
                    for &hv in slice {
                        update_last(&mut last_use, hv, cur_id);
                        worklist.push(hv);
                    }
                }
                FlatStep::AddRat { rup: (ro, rl), rat: (ao, al), .. } => {
                    let rslice = &self.hints[ro as usize..ro as usize + rl as usize];
                    for &hv in rslice {
                        update_last(&mut last_use, hv, cur_id);
                    }
                    rat_flat.clear();
                    let pairs = &self.rat_pairs[ao as usize..ao as usize + al as usize];
                    for &(aid, ho, hl) in pairs {
                        update_last(&mut last_use, aid, cur_id);
                        rat_flat.push(aid);
                        for &hv in &self.hints[ho as usize..ho as usize + hl as usize] {
                            update_last(&mut last_use, hv, cur_id);
                            rat_flat.push(hv);
                        }
                    }
                    worklist.extend_from_slice(&rat_flat);
                    worklist.extend_from_slice(rslice);
                }
                FlatStep::Del { .. } => {}
            }
        }

        let map_id = |mapped: &[u32], ident: u32| -> u32 {
            if ident < initial_id {
                ident
            } else {
                mapped.get((ident - initial_id) as usize).copied().unwrap_or(0)
            }
        };

        let mut out = FlatProof {
            steps: Vec::with_capacity(proof_count),
            lits: Vec::with_capacity(self.lits.len() / 2 + 16),
            hints: Vec::with_capacity(self.hints.len() / 2 + 16),
            rat_pairs: Vec::new(),
        };
        let mut next_mapped = initial_id;
        let mut del_buf: Vec<u32> = Vec::with_capacity(32);

        for cur_id in initial_id..=empty_id {
            let idx = (cur_id - initial_id) as usize;
            if !used.get(idx).copied().unwrap_or(false) {
                continue;
            }
            mapped[idx] = next_mapped;
            let pos1 = by_id_dense.get(idx).copied().unwrap_or(0);
            if pos1 == 0 {
                return None;
            }
            del_buf.clear();
            match self.steps[(pos1 - 1) as usize] {
                FlatStep::AddEmpty { rup: (ro, rl), .. } => {
                    let out_ro = out.hints.len() as u32;
                    for &hv in &self.hints[ro as usize..ro as usize + rl as usize] {
                        out.hints.push(map_id(&mapped, hv));
                    }
                    out.steps.push(FlatStep::AddEmpty { id: next_mapped, rup: (out_ro, rl) });
                }
                FlatStep::AddRup { clause: (co, cl), rup: (ro, rl), .. } => {
                    let out_co = out.lits.len() as u32;
                    out.lits.extend_from_slice(&self.lits[co as usize..co as usize + cl as usize]);
                    let out_ro = out.hints.len() as u32;
                    for &hv in &self.hints[ro as usize..ro as usize + rl as usize] {
                        if cur_id != empty_id && last_use.get(hv as usize).copied().unwrap_or(-1) == cur_id as i32 {
                            del_buf.push(map_id(&mapped, hv));
                        }
                        out.hints.push(map_id(&mapped, hv));
                    }
                    out.steps.push(FlatStep::AddRup {
                        id: next_mapped,
                        clause: (out_co, cl),
                        rup: (out_ro, rl),
                    });
                }
                FlatStep::AddRat { clause: (co, cl), rup: (ro, rl), rat: (ao, al), .. } => {
                    let out_co = out.lits.len() as u32;
                    out.lits.extend_from_slice(&self.lits[co as usize..co as usize + cl as usize]);
                    let out_ro = out.hints.len() as u32;
                    for &hv in &self.hints[ro as usize..ro as usize + rl as usize] {
                        if cur_id != empty_id && last_use.get(hv as usize).copied().unwrap_or(-1) == cur_id as i32 {
                            del_buf.push(map_id(&mapped, hv));
                        }
                        out.hints.push(map_id(&mapped, hv));
                    }
                    let out_ao = out.rat_pairs.len() as u32;
                    for &(aid, ho, hl) in &self.rat_pairs[ao as usize..ao as usize + al as usize] {
                        if cur_id != empty_id && last_use.get(aid as usize).copied().unwrap_or(-1) == cur_id as i32 {
                            del_buf.push(map_id(&mapped, aid));
                        }
                        let out_ho = out.hints.len() as u32;
                        for &hv in &self.hints[ho as usize..ho as usize + hl as usize] {
                            if cur_id != empty_id && last_use.get(hv as usize).copied().unwrap_or(-1) == cur_id as i32 {
                                del_buf.push(map_id(&mapped, hv));
                            }
                            out.hints.push(map_id(&mapped, hv));
                        }
                        out.rat_pairs.push((map_id(&mapped, aid), out_ho, hl));
                    }
                    out.steps.push(FlatStep::AddRat {
                        id: next_mapped,
                        clause: (out_co, cl),
                        rup: (out_ro, rl),
                        rat: (out_ao, al),
                    });
                }
                FlatStep::Del { .. } => return None,
            }
            if !del_buf.is_empty() {
                let doff = out.hints.len() as u32;
                let dlen = del_buf.len() as u32;
                out.hints.extend_from_slice(&del_buf);
                out.steps.push(FlatStep::Del { ids: (doff, dlen) });
            }
            next_mapped = next_mapped.checked_add(1)?;
        }
        Some(out)
    }

    fn format_to_string(&self) -> Obj<Str> {
        thread_local! {
            static FORMAT_BUF: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
        }
        FORMAT_BUF.with(|cell| {
            let mut buf = cell.borrow_mut();
            buf.clear();
            let est = self.steps.len().saturating_mul(24) + 64;
            if buf.capacity() < est {
                buf.reserve(est);
            }
            let mut ib = itoa::Buffer::new();
            let push_u32 = |buf: &mut Vec<u8>, ib: &mut itoa::Buffer, n: u32| {
                buf.extend_from_slice(ib.format(n).as_bytes());
                buf.push(b' ');
            };
            let push_i32 = |buf: &mut Vec<u8>, ib: &mut itoa::Buffer, n: i32| {
                buf.extend_from_slice(ib.format(n).as_bytes());
                buf.push(b' ');
            };
            for step in &self.steps {
                match *step {
                    FlatStep::AddEmpty { id, rup: (ro, rl) } => {
                        push_u32(&mut buf, &mut ib, id);
                        buf.extend_from_slice(b"0 ");
                        for &h in &self.hints[ro as usize..ro as usize + rl as usize] {
                            push_u32(&mut buf, &mut ib, h);
                        }
                        buf.extend_from_slice(b"0\n");
                    }
                    FlatStep::AddRup { id, clause: (co, cl), rup: (ro, rl) } => {
                        push_u32(&mut buf, &mut ib, id);
                        for &l in &self.lits[co as usize..co as usize + cl as usize] {
                            push_i32(&mut buf, &mut ib, l);
                        }
                        buf.extend_from_slice(b"0 ");
                        for &h in &self.hints[ro as usize..ro as usize + rl as usize] {
                            push_u32(&mut buf, &mut ib, h);
                        }
                        buf.extend_from_slice(b"0\n");
                    }
                    FlatStep::AddRat { id, clause: (co, cl), rup: (ro, rl), rat: (ao, al) } => {
                        push_u32(&mut buf, &mut ib, id);
                        for &l in &self.lits[co as usize..co as usize + cl as usize] {
                            push_i32(&mut buf, &mut ib, l);
                        }
                        buf.extend_from_slice(b"0 ");
                        for &h in &self.hints[ro as usize..ro as usize + rl as usize] {
                            push_u32(&mut buf, &mut ib, h);
                        }
                        for &(aid, ho, hl) in &self.rat_pairs[ao as usize..ao as usize + al as usize] {
                            buf.push(b'-');
                            push_u32(&mut buf, &mut ib, aid);
                            for &h in &self.hints[ho as usize..ho as usize + hl as usize] {
                                push_u32(&mut buf, &mut ib, h);
                            }
                        }
                        buf.extend_from_slice(b"0\n");
                    }
                    FlatStep::Del { ids: (doff, dlen) } => {
                        buf.extend_from_slice(b"1 d ");
                        for &h in &self.hints[doff as usize..doff as usize + dlen as usize] {
                            push_u32(&mut buf, &mut ib, h);
                        }
                        buf.extend_from_slice(b"0\n");
                    }
                }
            }
            let s = Obj::string_of_ascii(&buf);
            if buf.capacity() > 32 * 1024 * 1024 {
                *buf = Vec::new();
            }
            s
        })
    }
}

/// Check whether `LratCert.load`'s `withTraceNode` / `trace[Meta.Tactic.sat]` would record anything.
fn sat_trace_enabled(opts: Ref<'_, lean_rt::views::Options>) -> bool {
    if !opts.has_trace() {
        return false;
    }
    thread_local! {
        static SAT_TRACE_KEYS: ([Obj<lean_rt::views::Name>; 4], Obj<lean_rt::views::Name>) = {
            let n0 = Obj::<lean_rt::views::Name>::of_str("trace");
            let n1 = Obj::<lean_rt::views::Name>::str(n0.borrow().to_owned(), Obj::string_of("Meta"));
            let n2 = Obj::<lean_rt::views::Name>::str(n1.borrow().to_owned(), Obj::string_of("Tactic"));
            let n3 = Obj::<lean_rt::views::Name>::str(n2.borrow().to_owned(), Obj::string_of("sat"));
            let prof = Obj::<lean_rt::views::Name>::str(n0.borrow().to_owned(), Obj::string_of("profiler"));
            ([n3, n2, n1, n0], prof)
        };
    }
    SAT_TRACE_KEYS.with(|(keys, prof)| {
        if super::options::bool_in(opts, prof.borrow(), false) {
            return true;
        }
        for key in keys {
            if super::options::bool_in(opts, key.borrow(), false) {
                return true;
            }
            if !super::options::bool_in(opts, key.borrow(), true) {
                return false;
            }
        }
        false
    })
}

fn core_is_cancelled<C: Core>(rt: &mut Rt<MetaHost<C>>, core_ctx: Ref<'_, CoreContext>) -> bool {
    let cold = core_ctx.to_cold();
    if let Some(token) = cold.cancel_tk().get() {
        return token.set_ref().with_value(rt, |set| set.obj_tag() != 0);
    }
    false
}

// ---------------------------------------------------------------------------
// 5. Override registrations
// ---------------------------------------------------------------------------

lean_rt::prim! {
    fn parse[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::ParseLratProof => (proof) -> Obj<Except<Str, Proof>> {
        let mut p = Parser { bytes: proof.borrow().as_slice(), pos: 0 };
        Ok(match p.actions() {
            Ok(actions) => Obj::<Except<Str, Proof>>::ok(actions),
            Err(msg) => Obj::<Except<Str, Proof>>::error(Obj::string_of(&format!("offset {}: {msg}", p.pos))),
        })
    }
}

lean_rt::prim! {
    fn print_proof[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::LratProofToString => (proof) -> Obj<Str> {
        Ok(serialize(proof))
    }
}

lean_rt::prim! {
    fn check_proof[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::CheckLratProof => (proof, cnf) -> bool {
        let mut st = CheckState::from_cnf(cnf.borrow());
        Ok(st.check_lean_actions(proof))
    }
}

lean_rt::prim! {
    fn verify_cert[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::VerifyLratCert => (cnf, cert) -> bool {
        thread_local! {
            static FAST_CHECKER: std::cell::RefCell<FastChecker> = std::cell::RefCell::new(FastChecker {
                lits: Vec::new(),
                clauses: Vec::new(),
                dense: Vec::new(),
                trail: Vec::with_capacity(64),
                clause_buf: Vec::with_capacity(32),
                rup_buf: Vec::with_capacity(64),
                rat_pairs: Vec::new(),
                rat_hints: Vec::new(),
            });
        }
        let bytes = cert.borrow().as_str().as_bytes();
        // Fast streaming flat-u32 path for text LRAT (the format `bv_decide` emits).
        if !bytes.is_empty() && !matches!(bytes[0], b'a' | b'd') {
            let fast_verdict = FAST_CHECKER.with(|cell| {
                let mut fast = cell.borrow_mut();
                let res = fast.reset_from_cnf(cnf.borrow()).and_then(|()| fast.verify_text(bytes));
                fast.trim_excess_capacity();
                res
            });
            if let Some(verdict) = fast_verdict {
                return Ok(verdict);
            }
        }
        let mut p = Parser { bytes, pos: 0 };
        let Ok(actions) = p.actions_raw() else {
            return Ok(false);
        };
        let mut st = CheckState::from_cnf(cnf.borrow());
        Ok(st.check_raw_actions(&actions))
    }
}

lean_rt::prim! {
    fn trim_proof[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::TrimLratProof => (proof) -> Obj<Except<Str, Proof>> {
        Ok(match trim_lean_proof(proof) {
            Ok(trimmed) => Obj::<Except<Str, Proof>>::ok(trimmed),
            Err(msg) => Obj::<Except<Str, Proof>>::error(Obj::string_of(msg)),
        })
    }
}

lean_rt::prim! {
    fn dimacs[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::CnfDimacs => (cnf) -> Obj<Str> {
        Ok(cnf_dimacs(cnf))
    }
}

lean_rt::prim! {
    fn of_file[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LratCertOfFile => (lrat_path, trim_proofs, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Str>> {
        if sat_trace_enabled(core_ctx.to_cold().options()) {
            return rt.fallback_fn((lrat_path, trim_proofs, core_ctx, core_st, w));
        }
        let read_res = lean_rt::calls::io_fs_read_bin_file(rt, lrat_path, Erased)?;
        let EstOutView::Ok(ok_read) = read_res.borrow().view() else {
            return rt.fallback_fn((lrat_path, trim_proofs, core_ctx, core_st, w));
        };
        let bytes_obj = ok_read.field0();
        let parsed = FlatProof::parse(bytes_obj.as_slice());
        let Some(proof) = parsed else {
            return rt.fallback_fn((lrat_path, trim_proofs, core_ctx, core_st, w));
        };
        let final_proof = if trim_proofs {
            let Some(trimmed) = proof.trim() else {
                return rt.fallback_fn((lrat_path, trim_proofs, core_ctx, core_st, w));
            };
            trimmed
        } else {
            proof
        };
        let cert = final_proof.format_to_string();
        Ok(Obj::<EstOut<Any, Any, Str>>::ok(cert))
    }
}

lean_rt::prim! {
    fn run_interruptible[C: Core](rt: MetaHost<C>) for lean_rt::overrides::BvRunInterruptible => (timeout, args, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, BvTimedOut<IoProcessOutput>>> {
        let Some(secs) = timeout.small().filter(|&s| s > 0) else {
            return rt.fallback_fn((timeout, args, core_ctx, core_st, w));
        };
        let timeout_dur = Duration::from_secs(secs as u64);
        // Clone `args` before updating stdio so spawn failure / fallback keeps the original arguments.
        let orig_args = args.borrow().to_owned();
        let mut spawn_args = args.into_mut();
        // `Stdio.null = 2`, `Stdio.piped = 0` (`Init/System/IO.lean`).
        spawn_args.set_to_stdio_config(Obj::<IoStdioConfig>::new(2, 0, 0));
        let outcome = run_interruptible_process(rt, spawn_args.into_obj().erase(), timeout_dur, |rt| {
            core_is_cancelled(rt, core_ctx)
        })?;
        match outcome {
            InterruptibleOutcome::Exited { exit_code, stdout, stderr } => {
                let out = Obj::<IoProcessOutput>::new(exit_code, Obj::string_of(&stdout), Obj::string_of(&stderr));
                Ok(Obj::<EstOut<Any, Any, BvTimedOut<IoProcessOutput>>>::ok(Obj::<BvTimedOut<IoProcessOutput>>::success(out)))
            }
            InterruptibleOutcome::TimedOut => {
                Ok(Obj::<EstOut<Any, Any, BvTimedOut<IoProcessOutput>>>::ok(Obj::<BvTimedOut<IoProcessOutput>>::timeout()))
            }
            InterruptibleOutcome::Cancelled => {
                let err = lean_rt::calls::throw_interrupt(rt, core_ctx, core_st, Erased)?;
                let ex = match err.borrow().view() {
                    EstOutView::Error(e) => e.field0().to_owned(),
                    EstOutView::Ok(_) => unreachable!("throw_interrupt always returns error"),
                };
                Ok(Obj::<EstOut<Any, Any, BvTimedOut<IoProcessOutput>>>::error(ex))
            }
            InterruptibleOutcome::SpawnFailed | InterruptibleOutcome::Fallback => {
                rt.fallback_fn((timeout, orig_args, core_ctx, core_st, w))
            }
            InterruptibleOutcome::IoError(io_err) => {
                let msg = lean_rt::calls::io_error_to_string(rt, io_err)?;
                super::boundary::meta_result::<C, BvTimedOut<IoProcessOutput>>(rt, msg.borrow().as_str())
            }
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(parse::<C>());
    rt.over_sig(print_proof::<C>());
    rt.over_sig(check_proof::<C>());
    rt.over_sig(verify_cert::<C>());
    rt.over_sig(trim_proof::<C>());
    rt.over_sig(dimacs::<C>());
    rt.over_sig(of_file::<C>());
    rt.over_sig(run_interruptible::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(bytes: &[u8]) -> Result<Obj<Proof>, String> {
        let mut p = Parser { bytes, pos: 0 };
        p.actions().map_err(|msg| format!("offset {}: {msg}", p.pos))
    }

    fn make_cnf(clauses: &[&[(usize, bool)]]) -> Obj<Cnf> {
        let mut arr = Vec::with_capacity(clauses.len());
        for c in clauses {
            let mut atoms: Vec<Obj<Nat>> = c.iter().map(|&(a, _)| Obj::small(a)).collect();
            let pols: Vec<u8> = c.iter().map(|&(_, p)| if p { 1 } else { 0 }).collect();
            let atoms_obj = finish(&mut atoms);
            let pols_obj = Obj::<lean_rt::containers::ByteArray>::of_slice(&pols);
            arr.push(Obj::<CnfClause<Nat>>::new(atoms_obj, pols_obj));
        }
        finish(&mut arr)
    }

    #[test]
    fn both_grammars_preserve_pivots_and_hints() {
        let text = b"c comment\r\n20 d 1 64 0\r\n2 -3 0 0\n3 1 -2 0 1 2 0\n4 5 0 2 -3 1 2 -7 0\n5 0 3 4 0\n";
        let binary = [
            b'd', 2, 128, 1, 0,
            b'a', 4, 7, 0, 0,
            b'a', 6, 2, 5, 0, 2, 4, 0,
            b'a', 8, 10, 0, 4, 7, 2, 4, 15, 0,
            b'a', 10, 0, 6, 8, 0,
        ];
        for bytes in [text.as_slice(), binary.as_slice()] {
            let proof = parse(bytes).unwrap();
            let proof = proof.borrow();
            assert_eq!(serialize(proof).borrow().as_str(), "1 d 1 64 0\n2 -3 0 0\n3 1 -2 0 1 2 0\n4 5 0 2 -3 1 2 -7 0\n5 0 3 4 0\n");
            let LratActionView::AddRat(a) = proof.get(1).unwrap().view() else { panic!("RAT without hints") };
            assert_eq!(a.pivot().fst().small(), Some(3));
            assert!(!a.pivot().snd().downcast::<lean_rt::view::Bool>().unwrap().get());
            assert!(matches!(proof.get(2).unwrap().view(), LratActionView::AddRup(_)));
            let LratActionView::AddRat(a) = proof.get(3).unwrap().view() else { panic!("RAT with hints") };
            assert_eq!(a.pivot().fst().small(), Some(5));
            assert!(a.pivot().snd().downcast::<lean_rt::view::Bool>().unwrap().get());
            assert!(matches!(proof.get(4).unwrap().view(), LratActionView::AddEmpty(_)));
        }
    }

    #[test]
    fn text_values_preserve_arbitrary_precision() {
        let text = "184467440737095516161 -9999999999999999999999999 0 -9223372036854775808 0\n";
        let proof = parse(text.as_bytes()).unwrap();
        assert_eq!(serialize(proof.borrow()).borrow().as_str(), text);
        let LratActionView::AddRat(a) = proof.borrow().get(0).unwrap().view() else { panic!("RAT with a large pivot") };
        assert_eq!(a.pivot().fst().big().to_string(), "9999999999999999999999999");
    }

    #[test]
    fn parse_errors_keep_the_committed_offset() {
        for (input, message) in [
            (&b""[..], "offset 0: unexpected end of input"),
            (b"0 0 0\n", "offset 1: id was 0"),
            (b"1 0 -3 7x", "offset 4: expected: '48'"),
            (b"1 2x", "offset 3: expected: '32'"),
            (b"1 0 0\rx", "offset 6: expected byte 10, got 120"),
            (b"1 0 -7 0\n", "offset 8: There cannot be any ratHints for adding the empty clause"),
            (b"d\x80\x80\x80\x80\x10", "offset 6: Excessive literal"),
            (b"a\x80\x00", "offset 3: Invalid zero byte in literal"),
            (b"a\x01", "offset 2: parsed non positive lit where positive was expected"),
            (b"a\x02\x00\x01", "offset 4: parsed non negative lit where negative was expected"),
            (b"d\x00\xff", "offset 3: Expected a or d got: 255"),
        ] {
            assert_eq!(parse(input).err().as_deref(), Some(message), "{input:?}");
        }
    }

    #[test]
    fn check_and_verify_cert_handle_rup_rat_deletions_and_reject_invalid() {
        // Unsat CNF: (x0 ∨ x1) ∧ (¬x0 ∨ x1) ∧ (x0 ∨ ¬x1) ∧ (¬x0 ∨ ¬x1)
        // 1-indexed literals: x0 -> 1, x1 -> 2
        let cnf = make_cnf(&[
            &[(0, true), (1, true)],
            &[(0, false), (1, true)],
            &[(0, true), (1, false)],
            &[(0, false), (1, false)],
        ]);
        // Step 5: add unit (2) via RUP hints 1, 2
        // Step 6: delete 1, 2
        // Step 7: add empty via RUP hints 5, 3, 4
        let valid_text = "5 2 0 1 2 0\n5 d 1 2 0\n6 0 5 3 4 0\n";
        let proof = parse(valid_text.as_bytes()).unwrap();
        assert!(CheckState::from_cnf(cnf.borrow()).check_lean_actions(proof.borrow()));
        let raw = Parser { bytes: valid_text.as_bytes(), pos: 0 }.actions_raw().unwrap();
        assert!(CheckState::from_cnf(cnf.borrow()).check_raw_actions(&raw));

        // Using deleted clause 1 fails
        let bad_del = "5 2 0 1 2 0\n5 d 1 2 0\n6 0 1 3 4 0\n";
        let proof_bad = parse(bad_del.as_bytes()).unwrap();
        assert!(!CheckState::from_cnf(cnf.borrow()).check_lean_actions(proof_bad.borrow()));

        // Trailing garbage after empty clause fails `verifyCert` (matches parse-first Lean spec)
        let trailing_garbage = "5 2 0 1 2 0\n6 0 5 3 4 0\ngarbage";
        assert!(Parser { bytes: trailing_garbage.as_bytes(), pos: 0 }.actions_raw().is_err());

        // RAT step: pure literal 3 added as unit (3) with no RAT hints on same CNF (no -3 occurs)
        let rat_ok = "5 3 0 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n";
        let raw_rat = Parser { bytes: rat_ok.as_bytes(), pos: 0 }.actions_raw().unwrap();
        assert!(CheckState::from_cnf(cnf.borrow()).check_raw_actions(&raw_rat));
        let proof_rat = parse(rat_ok.as_bytes()).unwrap();
        assert!(CheckState::from_cnf(cnf.borrow()).check_lean_actions(proof_rat.borrow()));

        // RAT step missing exhaustive resolution hint fails (clause 2 has -1, so pivot 1 requires hint for 2 and 4)
        let rat_missing_hint = "5 1 0 0\n6 0 5 3 4 0\n";
        let raw_rat_bad = Parser { bytes: rat_missing_hint.as_bytes(), pos: 0 }.actions_raw().unwrap();
        assert!(!CheckState::from_cnf(cnf.borrow()).check_raw_actions(&raw_rat_bad));
    }

    #[test]
    fn trim_drops_unused_steps_renumbers_and_inserts_deletions() {
        // Clauses 1..=4 are CNF; step 5 is unused; step 6 derives (2) from 1,2; step 7 derives empty from 6,3,4
        let raw = "5 1 0 1 3 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n";
        let proof = parse(raw.as_bytes()).unwrap();
        let trimmed = trim_lean_proof(proof.borrow()).unwrap();
        // Step 6 -> id 5 (deletes 1 and 2 after last use), step 7 -> id 6 (uses remapped 5, 3, 4)
        assert_eq!(
            serialize(trimmed.borrow()).borrow().as_str(),
            "5 2 0 1 2 0\n1 d 1 2 0\n6 0 5 3 4 0\n"
        );
    }

    #[test]
    fn dimacs_formats_empty_and_nonempty_cnfs() {
        let empty = make_cnf(&[]);
        assert_eq!(cnf_dimacs(empty.borrow()).borrow().as_str(), "p cnf 1 0\n");

        let cnf = make_cnf(&[&[(0, true), (2, false)], &[(1, false)]]);
        assert_eq!(cnf_dimacs(cnf.borrow()).borrow().as_str(), "p cnf 3 2\n1 -3 0\n-2 0\n");
    }

    #[test]
    fn fast_checker_and_flat_proof_match_reference_paths() {
        let cnf = make_cnf(&[
            &[(0, true), (1, true)],
            &[(0, false), (1, true)],
            &[(0, true), (1, false)],
            &[(0, false), (1, false)],
        ]);
        let ok_text = "5 2 0 1 2 0\n5 d 1 2 0\n6 0 5 3 4 0\n";
        assert_eq!(FastChecker::from_cnf(cnf.borrow()).unwrap().verify_text(ok_text.as_bytes()), Some(true));

        let bad_del = "5 2 0 1 2 0\n5 d 1 2 0\n6 0 1 3 4 0\n";
        assert_eq!(FastChecker::from_cnf(cnf.borrow()).unwrap().verify_text(bad_del.as_bytes()), Some(false));

        let trailing_garbage = "5 2 0 1 2 0\n6 0 5 3 4 0\ngarbage";
        assert_eq!(FastChecker::from_cnf(cnf.borrow()).unwrap().verify_text(trailing_garbage.as_bytes()), Some(false));

        let trailing_comment_ok = "5 2 0 1 2 0\n6 0 5 3 4 0\nc trailing comment\n";
        assert_eq!(FastChecker::from_cnf(cnf.borrow()).unwrap().verify_text(trailing_comment_ok.as_bytes()), Some(true));

        let rat_ok = "5 3 0 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n";
        assert_eq!(FastChecker::from_cnf(cnf.borrow()).unwrap().verify_text(rat_ok.as_bytes()), Some(true));

        let rat_missing_hint = "5 1 0 0\n6 0 5 3 4 0\n";
        assert_eq!(FastChecker::from_cnf(cnf.borrow()).unwrap().verify_text(rat_missing_hint.as_bytes()), Some(false));

        // FlatProof parse + trim + format matches Lean `trim` + `lratProofToString` byte-for-byte.
        let raw = "5 1 0 1 3 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n";
        let flat = FlatProof::parse(raw.as_bytes()).unwrap();
        let flat_trimmed = flat.trim().unwrap();
        assert_eq!(
            flat_trimmed.format_to_string().borrow().as_str(),
            "5 2 0 1 2 0\n1 d 1 2 0\n6 0 5 3 4 0\n"
        );
    }
}
