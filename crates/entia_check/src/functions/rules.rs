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

impl<'a> Checker<'a> {
    /// Types the invariants of an aggregate that read data.
    pub(super) fn aggregate_rules(&mut self, path: &'a str, decl: &'a Decl, cx: &Cx<'_, 'a>) {
        let Some(name) = &decl.name else {
            return;
        };
        for invariant in decl.invariants.iter().filter(|i| i.reads_data()) {
            // Its tests of the states, worked out on the tags (SPEC.md §7.7).
            let pairs = super::state_tests::pairs(decl, [&invariant.expr]);
            if pairs.len() > super::state_tests::MAX {
                self.report(
                    entia_diagnostics::Diagnostic::new(
                        entia_diagnostics::Code::NotYetSupported,
                        path,
                        invariant.name.span,
                        format!(
                            "an invariant that reads data may test at most {} states",
                            super::state_tests::MAX
                        ),
                    )
                    .with_found("too many tests of states"),
                );
                continue;
            }
            let mut params: Vec<(&'a str, Option<Ty>)> = decl
                .fields
                .iter()
                .map(|f| (f.name.text.as_str(), self.resolve(&f.ty)))
                .collect();
            params.extend((0..pairs.len()).map(|k| (super::state_tests::name(k), Some(Ty::Bool))));
            let tests: Vec<AstExpr> = pairs
                .iter()
                .map(|p| super::state_tests::atom(decl, *p))
                .collect();
            self.state_owner = Some(decl);
            self.state_pairs = pairs;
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
                functions: Vec::new(),
            };
            self.sites.clear();
            self.refine_sites.clear();
            let before = self.out.len();
            let typed = self.expr(cx, &scope, &invariant.expr, Expect::Type(&Ty::Bool));
            self.state_owner = None;
            self.state_pairs.clear();
            if let (Some(expr), true, false) = (
                typed.expr,
                self.out.len() == before,
                decl.has_broken_members,
            ) {
                self.aggregate_rules.push(TypedRule {
                    aggregate: name.text.clone(),
                    entity: decl.kind == entia_syntax::ast::DeclKind::Entity,
                    name: invariant.name.text.clone(),
                    expr,
                    tests,
                    refined: Refined {
                        params: scope
                            .params
                            .iter()
                            .map(|(_, ty)| ty.clone().unwrap_or(Ty::Bool))
                            .collect(),
                        sites: std::mem::take(&mut self.refine_sites),
                        ..Default::default()
                    },
                    path: path.to_string(),
                    sites: std::mem::take(&mut self.sites),
                });
            }
        }
    }
}
