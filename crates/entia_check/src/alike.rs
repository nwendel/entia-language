//! Which functions are one function written more than once (SPEC.md §7.43.5):
//! they take, do and promise the same, whatever they are called and wherever
//! they are written. So a `lambda` written twice is one, and so is what a
//! function is made into for each of the two.

use std::collections::HashMap;
use std::sync::OnceLock;

use crate::run::{Expr, FnStmt, Function, Program};

/// For each function of a program the first that is alike, worked out when it
/// is first asked for. It says nothing of the program that its functions do
/// not.
#[derive(Debug, Clone, Default)]
pub struct Alike(OnceLock<Vec<usize>>);

impl PartialEq for Alike {
    fn eq(&self, _: &Alike) -> bool {
        true
    }
}

impl Eq for Alike {}

impl Program {
    /// The first function that takes, does and promises the same as `function`:
    /// on the same arguments the two give the same.
    pub fn first_alike(&self, function: usize) -> usize {
        self.alike.0.get_or_init(|| firsts(&self.functions))[function]
    }
}

/// `f` with 0 for each function it calls, and those.
fn apart(f: &Function) -> (Function, Vec<usize>) {
    fn expr(e: &mut Expr, called: &mut Vec<usize>) {
        if let Expr::Call { function, .. } = e {
            called.push(std::mem::take(function));
        }
        e.children_mut().into_iter().for_each(|e| expr(e, called));
    }
    fn block(body: &mut [FnStmt], called: &mut Vec<usize>) {
        for s in body {
            s.exprs_mut().into_iter().for_each(|e| expr(e, called));
            s.blocks_mut().into_iter().for_each(|b| block(b, called));
        }
    }
    let (mut f, mut called) = (f.clone(), Vec::new());
    block(&mut f.body, &mut called);
    let requires = f.requires.iter_mut().map(|r| &mut r.expr);
    let ensures = f.refined.ensures.iter_mut().map(|r| &mut r.expr);
    requires.chain(ensures).for_each(|e| expr(e, &mut called));
    (f, called)
}

/// Whether two functions are the same but for those they call.
fn same(a: &Function, b: &Function) -> bool {
    let types = |f: &Function| f.params.iter().map(|p| p.ty.clone()).collect::<Vec<_>>();
    let rules = |f: &Function| -> (Vec<Expr>, Vec<Expr>) {
        (
            f.requires.iter().map(|r| r.expr.clone()).collect(),
            f.refined.ensures.iter().map(|r| r.expr.clone()).collect(),
        )
    };
    a.result == b.result
        && a.let_types == b.let_types
        && a.role == b.role
        && a.refined.params == b.refined.params
        && a.refined.result == b.refined.result
        && a.refined.lets == b.refined.lets
        && a.refined.sites == b.refined.sites
        && types(a) == types(b)
        && a.body == b.body
        && rules(a) == rules(b)
}

fn firsts(functions: &[Function]) -> Vec<usize> {
    // Those that may be alike: only they are compared.
    let mut near: HashMap<(usize, usize, usize, String), Vec<usize>> = HashMap::new();
    for (k, f) in functions.iter().enumerate() {
        let types: Vec<_> = f.params.iter().map(|p| &p.ty).collect();
        let shape = format!("{types:?} {:?}", f.result);
        let rules = f.requires.len() + f.refined.ensures.len();
        (near
            .entry((f.let_types.len(), f.body.len(), rules, shape))
            .or_default())
        .push(k);
    }
    let mut first: Vec<usize> = (0..functions.len()).collect();
    let mut called: HashMap<usize, Vec<usize>> = HashMap::new();
    for near in near.into_values().filter(|near| near.len() > 1) {
        let mut kinds: Vec<(usize, Function)> = Vec::new();
        for k in near {
            let (body, calls) = apart(&functions[k]);
            called.insert(k, calls);
            match kinds.iter().find(|(_, of)| same(of, &body)) {
                Some((of, _)) => first[k] = *of,
                None => kinds.push((k, body)),
            }
        }
    }
    // Those alike so far that call functions that are not are not alike, until
    // that tells no more of them apart: so two that call themselves can be alike.
    loop {
        let mut firsts: HashMap<(usize, Vec<usize>), usize> = HashMap::new();
        let next: Vec<usize> = (0..functions.len())
            .map(|k| {
                let calls = called.get(&k).into_iter().flatten().map(|c| first[*c]);
                *firsts.entry((first[k], calls.collect())).or_insert(k)
            })
            .collect();
        if next == first {
            return first;
        }
        first = next;
    }
}
