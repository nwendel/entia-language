//! Whether a value keeps the rules of a refinement (SPEC.md §7.61.1):
//! `text is OrderNo`. The run form has no refinements, so a function that is
//! made here says it, one for each refinement that is asked about: its body is the
//! refinement's own rules. Running, the proofs and Lean read it as any function.

use super::{RunFunction, typed_calls};
use crate::Checker;
use crate::core::Ty;
use crate::run::{Expr, FnStmt, Places, Role};
use entia_diagnostics::{Code, Diagnostic};

/// The function that says whether the rules of a refinement hold.
#[derive(Debug, Clone)]
pub(crate) struct Tested {
    /// Its place among the refinements of the program.
    refinement: usize,
    pub(super) function: usize,
}

impl<'a> Checker<'a> {
    /// That the own rules of each of `refinements` hold of `of`, which is read
    /// once for each. Those of the first are asked first: the rules of a
    /// refinement are proved to work for what its base holds only.
    pub(super) fn keeps_rules(&mut self, refinements: &[usize], of: &Expr) -> Option<Expr> {
        let mut all = None;
        for refinement in refinements {
            let call = Expr::Call {
                function: self.test_of(*refinement)?,
                args: vec![of.clone()],
                written: Places::default(),
            };
            all = Some(match all {
                None => call,
                Some(before) => Expr::And(Box::new(before), Box::new(call)),
            });
        }
        all
    }

    /// The function that says whether the rules of `refinement` hold, made the
    /// first time. [`Self::test_bodies`] writes its body.
    fn test_of(&mut self, refinement: usize) -> Option<usize> {
        if let Some(known) = self.tested.iter().find(|t| t.refinement == refinement) {
            return Some(known.function);
        }
        let name = self.refinement_order[refinement];
        // Nothing is known of what it is given but its base.
        let given = self.refined_base(name)?.plain().clone();
        let params = [("value".to_string(), given)];
        let function = self.make(format!("is {name}"), &params, &Ty::Bool);
        self.tested.push(Tested {
            refinement,
            function,
        });
        Some(function)
    }

    /// Writes the bodies of the functions that ask for the rules of a
    /// refinement, now that every rule of the program is typed.
    pub(super) fn test_bodies(&mut self, out: &mut [RunFunction]) {
        for test in &self.tested {
            let mut all = None;
            let mut path = String::new();
            let mut sites = Vec::new();
            for rule in &self.invariants {
                if !rule.refinement || rule.value != test.refinement {
                    continue;
                }
                // Its own calls are proved where the rule is declared.
                let mut expr = rule.expr.without_places();
                expr.move_sites(sites.len());
                path.clone_from(&rule.path);
                sites.extend(rule.sites.iter().copied());
                all = Some(match all {
                    None => expr,
                    Some(before) => Expr::And(Box::new(before), Box::new(expr)),
                });
            }
            let name = &self.instances[test.function - self.instance_base].name;
            if let Some(function) = out.iter_mut().find(|f| f.name == *name) {
                function.body = vec![FnStmt::Return(all.unwrap_or(Expr::Bool(true)))];
                let name = self.refinement_order[test.refinement];
                function.role = Role::Tests(name.to_string());
                function.path = path;
                function.sites = sites;
            }
        }
    }

    /// What the rules of the refinement that `function` asks about call; `None`
    /// where it is no such function.
    pub(super) fn called_by_rules(&self, function: usize) -> Option<Vec<usize>> {
        let test = self.tested.iter().find(|t| t.function == function)?;
        let mut calls = Vec::new();
        for rule in &self.invariants {
            if rule.refinement && rule.value == test.refinement {
                typed_calls(&rule.expr, &mut calls);
            }
        }
        Some(calls)
    }

    /// Reports `component`, whose functions call each other, when a refinement
    /// in it asks in its own rules, also through others, whether they hold.
    pub(super) fn rules_cycle(&mut self, component: &[usize]) -> bool {
        let mut names: Vec<&'a str> = (self.tested.iter())
            .filter(|t| component.contains(&t.function))
            .map(|t| self.refinement_order[t.refinement])
            .collect();
        names.sort_by_key(|name| self.declared[name].path);
        let Some((first, others)) = names.split_first() else {
            return false;
        };
        let at = |name: &str| {
            let declared = &self.declared[name];
            let name = declared
                .decl
                .name
                .as_ref()
                .expect("a refinement has a name");
            (declared.path, name.span)
        };
        let (path, span) = at(first);
        let message = format!(
            "the rules of `{first}` ask `is {first}` themselves, here or in what they call, so \
             they would never be answered"
        );
        let mut diagnostic = Diagnostic::new(Code::RecursiveFunction, path, span, message);
        for other in others {
            let (path, span) = at(other);
            diagnostic = diagnostic.with_related(path, span, "in the cycle");
        }
        self.report(diagnostic);
        true
    }
}
