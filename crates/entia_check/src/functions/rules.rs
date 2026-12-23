//! The invariants of an aggregate that read data (SPEC.md §7.44): `Bool`
//! expressions over the aggregate's fields, with its tests of states as
//! `Bool`s after them.

use super::{Cx, Expect, Scope};
use crate::Checker;
use crate::core::Ty;
use crate::run::{Expr, Refined};
use entia_diagnostics::Span;
use entia_syntax::ast::{Decl, Expr as AstExpr};
use std::collections::{HashMap, HashSet};

/// An invariant that reads data as the checker typed it.
#[derive(Debug, Clone)]
pub(crate) struct TypedRule {
    /// The aggregate or entity it is written in.
    pub(crate) aggregate: String,
    /// It is written in an entity (SPEC.md §7.45).
    pub(crate) entity: bool,
    pub(crate) name: String,
    pub(crate) expr: Expr,
    /// Its tests of the aggregate's states, as written.
    pub(crate) tests: Vec<AstExpr>,
    pub(crate) refined: Refined,
    pub(crate) path: String,
    pub(crate) sites: Vec<Span>,
}

/// A rule of an entity's deletion that reads data (SPEC.md §7.25.2), as
/// the checker typed it: a `Bool` expression over the entity's fields,
/// parameter `k` the field `k`, then one `Bool` per test of the entity's
/// own states (`pairs`, dimension and state).
#[derive(Debug, Clone)]
pub(crate) struct DeletionRule {
    pub(crate) entity: String,
    pub(crate) deletion: String,
    pub(crate) expr: Expr,
    pub(crate) pairs: Vec<(usize, usize)>,
}

impl DeletionRule {
    /// The rule read on the entity `of` (an expression of the entity's
    /// type, whose fields are `fields` many): each field read on it, each
    /// test of its states its state compared.
    pub(crate) fn on(&self, of: &Expr, fields: usize) -> Expr {
        let entity = self.entity.clone();
        self.expr.substitute(
            &|k| match k.checked_sub(fields) {
                None => Expr::EntityField {
                    of: Box::new(of.clone()),
                    entity: entity.clone(),
                    field: k,
                },
                Some(t) => {
                    let (dim, state) = self.pairs[t];
                    Expr::Equal {
                        ty: Ty::Int,
                        left: Box::new(Expr::EntityState {
                            of: Box::new(of.clone()),
                            entity: entity.clone(),
                            dim,
                        }),
                        right: Box::new(Expr::Int(state as i64)),
                    }
                }
            },
            &Expr::Let,
        )
    }
}

/// A rule as the checker typed it on the fields of its aggregate or entity.
struct Typed {
    expr: Expr,
    pairs: Vec<(usize, usize)>,
    refined: Refined,
    sites: Vec<Span>,
}

impl<'a> Checker<'a> {
    /// Types the invariants of an aggregate that read data.
    pub(super) fn aggregate_rules(&mut self, path: &'a str, decl: &'a Decl, cx: &Cx<'_, 'a>) {
        let Some(name) = &decl.name else {
            return;
        };
        for invariant in decl.invariants.iter().filter(|i| i.reads_data()) {
            let Some(typed) = self.typed_rule(path, decl, &invariant.expr, cx) else {
                continue;
            };
            self.aggregate_rules.push(TypedRule {
                aggregate: name.text.clone(),
                entity: decl.kind == entia_syntax::ast::DeclKind::Entity,
                name: invariant.name.text.clone(),
                expr: typed.expr,
                tests: typed
                    .pairs
                    .iter()
                    .map(|p| super::state_tests::atom(decl, *p))
                    .collect(),
                refined: typed.refined,
                path: path.to_string(),
                sites: typed.sites,
            });
        }
    }

    /// Types the rules of an entity's deletion that read data (SPEC.md
    /// §7.25.2): over the entity's fields, as its invariants are; an
    /// action that drops the entity works them out on it.
    pub(super) fn deletion_rules(
        &mut self,
        path: &'a str,
        decl: &'a Decl,
        deletion: &'a entia_syntax::ast::Action,
        cx: &Cx<'_, 'a>,
    ) {
        for rule in deletion.requires.iter().filter(|r| r.read_on_entity()) {
            if let Some(typed) = self.typed_rule(path, decl, &rule.expr, cx) {
                self.deletion_rules.push(DeletionRule {
                    entity: deletion.aggregate.text.clone(),
                    deletion: deletion.name.text.clone(),
                    expr: typed.expr,
                    pairs: typed.pairs,
                });
            }
        }
    }

    /// A rule that reads data, typed over the fields of `decl` with its
    /// tests of `decl`'s own states as `Bool`s after them (SPEC.md §7.7);
    /// `None` when something was reported.
    fn typed_rule(
        &mut self,
        path: &'a str,
        decl: &'a Decl,
        expr: &'a entia_syntax::ast::ValueExpr,
        cx: &Cx<'_, 'a>,
    ) -> Option<Typed> {
        // Its tests of the states, worked out on the tags (SPEC.md §7.7).
        let pairs = super::state_tests::pairs(decl, [expr]);
        let mut params: Vec<(&'a str, Option<Ty>)> = decl
            .fields
            .iter()
            .map(|f| (f.name.text.as_str(), self.resolve(&f.ty)))
            .collect();
        params.extend((0..pairs.len()).map(|k| (super::state_tests::name(k), Some(Ty::Bool))));
        self.state_owner = Some(decl);
        self.state_pairs = pairs.clone();
        let scope = Scope {
            path,
            names: match decl.kind {
                entia_syntax::ast::DeclKind::Entity => "a field of this entity",
                _ => "a field of this aggregate",
            },
            params,
            lets: Vec::new(),
            vars: HashSet::new(),
            known: HashSet::new(),
            cases: HashMap::new(),
            fields: None,
            acting: None,
            functions: Vec::new(),
        };
        self.sites.clear();
        self.refine_sites.clear();
        let before = self.out.len();
        let typed = self.expr(cx, &scope, expr, Expect::Type(&Ty::Bool));
        self.state_owner = None;
        self.state_pairs.clear();
        match (
            typed.expr,
            self.out.len() == before,
            decl.has_broken_members,
        ) {
            (Some(expr), true, false) => Some(Typed {
                expr,
                pairs,
                refined: Refined {
                    params: scope
                        .params
                        .iter()
                        .map(|(_, ty)| ty.clone().unwrap_or(Ty::Bool))
                        .collect(),
                    sites: std::mem::take(&mut self.refine_sites),
                    ..Default::default()
                },
                sites: std::mem::take(&mut self.sites),
            }),
            _ => None,
        }
    }
}
