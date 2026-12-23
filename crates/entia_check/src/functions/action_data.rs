//! The data of a change action (SPEC.md §7.12.11): its `let`s, the values
//! given after `:=`, its rules on data and its conditions on data, checked
//! as the expressions of a function whose parameters are the aggregate
//! before the step (read by field name alone) and the action's parameters.

use super::rules::DeletionRule;
use super::{Cx, Expect, Scope};
use crate::Checker;
use crate::core::{Field, Ty};
use crate::run::{
    ActionData, Expr, FnStmt as Stmt, Function as RunFunction, MoveCheck, Refined,
    Requires as RunRequires, StateRead,
};
use entia_diagnostics::{Code, Diagnostic, Span};
use entia_syntax::ast::{
    Action, ActionKind, CtorStmt, Expr as AstExpr, FieldEdit, ForEach, LineChange, Name,
    Stmt as AstStmt, StmtKind, ValueExpr, ValueExprKind,
};
use std::collections::{HashMap, HashSet};

/// The name the data of an action gives the parameter that is the entity
/// of a loop with values (SPEC.md §7.12.13), followed by its number: not a
/// name a program can write.
pub const EACH: &str = "#each";

/// Whether an action has data of its own to work out. `drops` tells
/// whether a deletion of that name has rules on data (SPEC.md §7.25.2).
pub(super) fn has_data(action: &Action, drops: &dyn Fn(&str) -> bool) -> bool {
    let change = |c: &LineChange| -> bool {
        let mut c = c;
        while let LineChange::Nested { change: inner, .. } = c {
            c = inner;
        }
        match c {
            LineChange::Move(m) => !m.computed.is_empty(),
            LineChange::Compute { .. } => true,
            LineChange::Drop { name, .. } => drops(&name.text),
            _ => false,
        }
    };
    fn body(
        stmts: &[AstStmt],
        change: &dyn Fn(&LineChange) -> bool,
        drops: &dyn Fn(&str) -> bool,
    ) -> bool {
        stmts.iter().any(|s| match &s.kind {
            StmtKind::Let { .. } | StmtKind::Edit(FieldEdit::Compute { .. }) => true,
            StmtKind::Edit(FieldEdit::List {
                deletion: Some(d), ..
            }) => drops(&d.name.text),
            StmtKind::Move(m) => !m.computed.is_empty(),
            StmtKind::If(i) => {
                i.data().is_some()
                    || body(&i.then, change, drops)
                    || body(&i.otherwise, change, drops)
            }
            StmtKind::ForEach(each) => body(&each.body, change, drops),
            StmtKind::Line { change: c, .. } | StmtKind::Each { change: c, .. } => change(c),
            _ => false,
        })
    }
    action.data_rules().next().is_some() || body(&action.body, &change, drops)
}

/// The deletion of the first drop whose deletion has a rule worked out on
/// the entity (`drops`), anywhere in `stmts`.
fn data_drop<'s>(stmts: &'s [AstStmt], drops: &dyn Fn(&str) -> bool) -> Option<&'s Name> {
    stmts.iter().find_map(|s| match &s.kind {
        StmtKind::Edit(FieldEdit::List {
            deletion: Some(d), ..
        }) => drops(&d.name.text).then_some(&d.name),
        StmtKind::If(i) => data_drop(&i.then, drops).or_else(|| data_drop(&i.otherwise, drops)),
        StmtKind::ForEach(each) => data_drop(&each.body, drops),
        StmtKind::Line { change: c, .. } | StmtKind::Each { change: c, .. } => {
            let mut c = c;
            while let LineChange::Nested { change: inner, .. } = c {
                c = inner;
            }
            match c {
                LineChange::Drop { name, .. } => drops(&name.text).then_some(name),
                _ => None,
            }
        }
        _ => None,
    })
}

/// The key of a change by identity.
fn stmt_key(kind: &StmtKind) -> &Name {
    match kind {
        StmtKind::Line { key, .. } => key,
        _ => unreachable!("a change by identity"),
    }
}

/// The keys of a drop by identity at any depth (SPEC.md §7.25.2), from
/// `key` in the first list, each with the list of the entity it names the
/// next key is in (none for the last, whose entity is dropped), and the
/// deletion. `change` ends in `Drop`.
pub(crate) fn drop_keys<'s>(
    key: &'s Name,
    change: &'s LineChange,
) -> (Vec<(&'s Name, Option<&'s Name>)>, &'s Name) {
    let mut keys = Vec::new();
    let mut key = key;
    let mut change = change;
    loop {
        match change {
            LineChange::Nested {
                list,
                key: next,
                change: inner,
            } => {
                keys.push((key, Some(list)));
                key = next;
                change = inner;
            }
            LineChange::Drop {
                list,
                key: last,
                name,
            } => {
                keys.push((key, Some(list)));
                keys.push((last, None));
                return (keys, name);
            }
            _ => unreachable!("a drop at the end"),
        }
    }
}

/// A value a `for each` works out for its entities (SPEC.md §7.12.13):
/// the field (none for a condition), its expression, the conditions on the
/// way to it in the loop's body, each with the branch taken (`true`:
/// `then`), and, for a value of a loop nested in it at any depth, the
/// loops from the outermost nested one in, each with the conditions on the
/// way inside it (the conditions before lead to the first of them, each
/// loop's to the next).
pub(crate) type EachValue<'s> = (
    Option<&'s Name>,
    EachExpr<'s>,
    Vec<(Way<'s>, bool)>,
    Vec<Nest<'s>>,
);

/// A loop nested in a loop with values, and the conditions on the way
/// inside it (SPEC.md §7.12.13).
pub(crate) type Nest<'s> = (&'s ForEach, Vec<(Way<'s>, bool)>);

/// What a `for each` gives a field: an expression, or, under a condition
/// on data, a parameter (SPEC.md §7.56); or a condition on data itself,
/// which the loop works out for every entity too, so that the run form
/// takes a branch per entity (§7.56).
#[derive(Clone, Copy)]
pub(crate) enum EachExpr<'s> {
    Value(&'s ValueExpr),
    Param(&'s Name),
    Cond(&'s ValueExpr),
    /// A field of the state a move takes the loop's entity to (SPEC.md
    /// §7.12.13): worked out only for an entity in one of the move's
    /// sources, so the loop holds an option per entity.
    Supply(&'s entia_syntax::ast::Move, &'s ValueExpr),
}

/// A condition on the way to a value of a `for each`, worked out for
/// each entity like any value (SPEC.md §7.7, §7.12.13, §7.56).
/// `data`: whether it reads data, so that it picks the branch by its value
/// in the run form too.
#[derive(Clone, Copy)]
pub(crate) struct Way<'s> {
    cond: &'s ValueExpr,
    data: bool,
}

/// A loop whose values are being worked out (SPEC.md §7.12.13): its
/// entity's declaration and name, the parameter that is the entity, and
/// what each field is after the values so far (a value not reached keeps
/// it).
struct Level<'a> {
    decl: Option<&'a entia_syntax::ast::Decl>,
    entity: String,
    param: usize,
    current: HashMap<&'a str, Expr>,
}

/// The values a `for each` works out for each of its entities (SPEC.md
/// §7.12.13): the fields its members give an expression and its conditions
/// on data (§7.56), in the order the run form visits them (an `if` on
/// data: its condition, then its first branch, then its second), with
/// those of the loops nested in it, at any depth, where the run form meets
/// those loops.
pub(crate) fn each_values(body: &[AstStmt]) -> Vec<EachValue<'_>> {
    let mut out = Vec::new();
    each_values_in(body, &mut Vec::new(), &mut Vec::new(), &mut out);
    out
}

/// `path`: the conditions on the way so far in the innermost loop; `nests`:
/// the loops nested in the loop whose values these are around the body,
/// with the ways inside all but the innermost (the way to it is before
/// them).
fn each_values_in<'s>(
    body: &'s [AstStmt],
    path: &mut Vec<(Way<'s>, bool)>,
    nests: &mut Vec<Nest<'s>>,
    out: &mut Vec<EachValue<'s>>,
) {
    let push = |out: &mut Vec<EachValue<'s>>,
                nests: &[Nest<'s>],
                field,
                value,
                path: &Vec<(Way<'s>, bool)>| {
        out.push(match nests.split_first() {
            // The way in the outermost loop leads to the first nested loop;
            // each nested loop's to the next, the innermost's to the value.
            Some((first, _)) => {
                let mut chain: Vec<Nest<'s>> = Vec::new();
                for (k, (each, _)) in nests.iter().enumerate() {
                    let way = match nests.get(k + 1) {
                        Some(_) => nests[k + 1].1.clone(),
                        None => path.clone(),
                    };
                    chain.push((*each, way));
                }
                (field, value, first.1.clone(), chain)
            }
            None => (field, value, path.clone(), Vec::new()),
        })
    };
    for stmt in body {
        match &stmt.kind {
            StmtKind::Each {
                change: LineChange::Compute { field, value },
                ..
            } => push(out, nests, Some(field), EachExpr::Value(value), path),
            StmtKind::Each {
                change: LineChange::Assign { field, param },
                ..
            } if path.iter().any(|(way, _)| way.data) => {
                push(out, nests, Some(field), EachExpr::Param(param), path);
            }
            StmtKind::Each {
                change: LineChange::Move(m),
                ..
            } => {
                for supply in &m.computed {
                    push(
                        out,
                        nests,
                        Some(&supply.field),
                        EachExpr::Supply(m, &supply.value),
                        path,
                    );
                }
            }
            StmtKind::If(branch) => {
                // A condition that reads data is a value of the loop,
                // worked out for each entity (SPEC.md §7.56); every
                // condition, on states or data, is a way to the values
                // under it, read as an expression (§7.7).
                if let Some(data) = branch.data() {
                    push(out, nests, None, EachExpr::Cond(data), path);
                }
                let way = Way {
                    cond: &branch.cond,
                    data: branch.data().is_some(),
                };
                path.push((way, true));
                each_values_in(&branch.then, path, nests, out);
                path.pop();
                path.push((way, false));
                each_values_in(&branch.otherwise, path, nests, out);
                path.pop();
            }
            // One rule at every depth (SPEC.md §7.12.13).
            StmtKind::ForEach(each) if each.owner.is_some() => {
                nests.push((each, path.clone()));
                each_values_in(&each.body, &mut Vec::new(), nests, out);
                nests.pop();
            }
            _ => {}
        }
    }
}

/// Whether a condition in the body of a `for each`, at any depth, reads
/// data (SPEC.md §7.56).
fn reads_data(body: &[AstStmt]) -> bool {
    body.iter().any(|stmt| match &stmt.kind {
        StmtKind::If(branch) => {
            branch.data().is_some() || reads_data(&branch.then) || reads_data(&branch.otherwise)
        }
        _ => false,
    })
}

/// The conditions in the body of a `for each`, in the `if`s at any depth
/// (SPEC.md §7.7, §7.56): each is worked out for every entity.
fn conditions_in<'s>(body: &'s [AstStmt], out: &mut Vec<&'s ValueExpr>) {
    for stmt in body {
        if let StmtKind::If(branch) = &stmt.kind {
            out.push(&branch.cond);
            conditions_in(&branch.then, out);
            conditions_in(&branch.otherwise, out);
        }
    }
}

/// Whether the loop's entity `of` is in one of a move's sources (SPEC.md
/// §7.12.13).
fn move_test(
    decl: &entia_syntax::ast::Decl,
    entity: &str,
    of: &Expr,
    m: &entia_syntax::ast::Move,
) -> Option<Expr> {
    states_test(decl, entity, of, &m.dimension, &m.sources)
}

/// Whether the entity `of` has its dimension `dimension` in one of
/// `states`.
fn states_test(
    decl: &entia_syntax::ast::Decl,
    entity: &str,
    of: &Expr,
    dimension: &Name,
    states: &[Name],
) -> Option<Expr> {
    let dim = decl
        .dimensions
        .iter()
        .position(|d| d.name.text == dimension.text)?;
    let named = &decl.dimensions[dim].states;
    Some(
        states
            .iter()
            .map(|s| {
                let k = named.iter().position(|n| n.name.text == s.text)?;
                Some(Expr::Equal {
                    ty: Ty::Int,
                    left: Box::new(Expr::EntityState {
                        of: Box::new(of.clone()),
                        entity: entity.to_string(),
                        dim,
                    }),
                    right: Box::new(Expr::Int(k as i64)),
                })
            })
            .collect::<Option<Vec<_>>>()?
            .into_iter()
            .reduce(|a, b| Expr::Or(Box::new(a), Box::new(b)))
            .unwrap_or(Expr::Bool(false)),
    )
}

impl<'a> Checker<'a> {
    /// The data of a public change action or an aggregate's deletion, `None` when it has none or when
    /// something was reported.
    pub(super) fn action_data(
        &mut self,
        path: &'a str,
        action: &'a Action,
        cx: &Cx<'_, 'a>,
    ) -> Option<ActionData> {
        let aggregate = action.aggregate.text.as_str();
        // A deletion of an aggregate reads its data like a change does; an
        // entity's deletion is read where an action drops the entity.
        let deletes = action.kind == ActionKind::Delete
            && self
                .declared
                .get(aggregate)
                .is_some_and(|d| d.decl.kind == entia_syntax::ast::DeclKind::Aggregate);
        let drops = |name: &str| self.deletion_rules.iter().any(|r| r.deletion == name);
        if !(action.kind == ActionKind::Change || deletes) || !has_data(action, &drops) {
            return None;
        }
        if action.private.is_some() {
            // Only its drops work out data: say which (SPEC.md §7.25.2).
            if !has_data(action, &|_| false)
                && let Some(name) = data_drop(&action.body, &drops)
            {
                self.report(
                    Diagnostic::new(
                        Code::NotYetSupported,
                        path,
                        name.span,
                        format!(
                            "a private action cannot use the deletion `{}` for now: a rule \
                             of it reads data, which is worked out before the step",
                            name.text
                        ),
                    )
                    .with_found("data in private action"),
                );
                return None;
            }
            self.report(
                Diagnostic::new(
                    Code::NotYetSupported,
                    path,
                    action.name.span,
                    "a private action works with its parameters only for now: no `let`, no \
                     expression after `:=` and no rule or condition on data",
                )
                .with_found("data in private action"),
            );
            return None;
        }
        let declared = self.declared.get(aggregate)?;
        let decl = declared.decl;
        let mut params: Vec<(&'a str, Option<Ty>)> =
            vec![("", Some(Ty::Aggregate(aggregate.to_string())))];
        params.extend(
            action
                .params
                .iter()
                .map(|p| (p.name.text.as_str(), self.resolve(&p.ty))),
        );
        // The tests of the aggregate's states its values make, worked out
        // on the aggregate before the step (SPEC.md §7.7).
        let pairs = super::state_tests::of_action(decl, action);
        let own = pairs.len();
        params.extend((0..own).map(|k| (super::state_tests::name(k), Some(Ty::Bool))));
        self.state_owner = Some(decl);
        self.state_pairs = pairs;
        let mut scope = Scope {
            path,
            names: "a parameter, a let or a field of the aggregate",
            params,
            lets: Vec::new(),
            vars: HashSet::new(),
            known: HashSet::new(),
            cases: HashMap::new(),
            fields: Some(aggregate),
            acting: None,
            functions: Vec::new(),
        };
        self.sites.clear();
        self.refine_sites.clear();
        self.carried.clear();
        let before = self.out.len();
        // The rules on data read the parameters and the fields.
        let mut rules = Vec::new();
        for rule in action.data_rules() {
            let typed = self.expr(cx, &scope, &rule.expr, Expect::Type(&Ty::Bool));
            rules.push((rule.name.text.clone(), typed.expr));
        }
        let mut first: HashMap<&'a str, Span> = action
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), p.name.span))
            .collect();
        // A let may not have a field's name: the field is read by it.
        for field in &decl.fields {
            first.insert(field.name.text.as_str(), field.name.span);
        }
        // The fields of the states the dimensions are known to be in are
        // read by name after the rules, as parameters after the action's
        // own (SPEC.md §7.12.12).
        self.read_params = scope.params.len();
        let (reads, checks) = self.state_reads(action, aggregate, &mut scope, &mut first);
        // The entities of the loops with values come after (SPEC.md
        // §7.12.13).
        self.each.clear();
        let first_each = scope.params.len();
        let mut let_types: Vec<Option<Ty>> = Vec::new();
        let mut values: Vec<(usize, Option<Expr>)> = Vec::new();
        let body = self.data_block(
            cx,
            &mut scope,
            &mut first,
            &mut let_types,
            &mut values,
            &action.body,
            aggregate,
        );
        self.state_owner = None;
        self.state_pairs.clear();
        if self.out.len() != before {
            return None;
        }
        let let_types = let_types.into_iter().collect::<Option<Vec<_>>>()?;
        let values = values
            .into_iter()
            .map(|(slot, e)| Some((slot, e?)))
            .collect::<Option<Vec<_>>>()?;
        let refined = Refined {
            params: scope
                .params
                .iter()
                .map(|(_, ty)| ty.clone())
                .collect::<Option<Vec<_>>>()?,
            result: Some(Ty::Bool),
            lets: let_types.clone(),
            sites: std::mem::take(&mut self.refine_sites),
            ensures: Vec::new(),
        };
        let requires = rules
            .into_iter()
            .map(|(name, expr)| Some(RunRequires { name, expr: expr? }))
            .collect::<Option<Vec<_>>>()?;
        let mut fn_body = body;
        fn_body.push(Stmt::Return(Expr::Bool(true)));
        let function = RunFunction {
            name: format!("{aggregate}.{}", action.name.text),
            params: scope
                .params
                .iter()
                .enumerate()
                .map(|(k, (name, ty))| {
                    Some(Field {
                        name: match k >= first_each {
                            true => format!("{EACH}{}", k - first_each),
                            false => name.to_string(),
                        },
                        ty: ty.as_ref()?.erased(),
                    })
                })
                .collect::<Option<Vec<_>>>()?,
            result: Ty::Bool,
            requires,
            path: path.to_string(),
            sites: std::mem::take(&mut self.sites),
            let_types: let_types.iter().map(Ty::erased).collect(),
            body: fn_body,
            commits: Vec::new(),
            pasted: Vec::new(),
            refined,
        };
        Some(ActionData {
            aggregate: aggregate.to_string(),
            action: action.name.text.clone(),
            function,
            values,
            carried: std::mem::take(&mut self.carried),
            reads,
            checks,
            named: Vec::new(),
            each: std::mem::take(&mut self.each),
            path: Vec::new(),
            others: Vec::new(),
            checked: None,
        })
    }

    /// The data of a constructor of an aggregate (SPEC.md §7.25.1): its
    /// rules on data, its `let`s and the values given after `:=`, checked
    /// as the expressions of a function of the constructor's parameters.
    /// `None` when it has none or when something was reported.
    pub(super) fn constructor_data(
        &mut self,
        path: &'a str,
        action: &'a Action,
        cx: &Cx<'_, 'a>,
    ) -> Option<ActionData> {
        let computed = !action.computed_inits.is_empty()
            || action.starts.iter().any(|s| !s.computed.is_empty());
        if action.kind != ActionKind::New
            || (action.requires.is_empty() && action.body.is_empty() && !computed)
                && action.branches.is_none()
        {
            return None;
        }
        let aggregate = action.aggregate.text.as_str();
        let declared = self.declared.get(aggregate)?;
        // A constructor of an entity has rules on its parameters only
        // (SPEC.md §7.45.4).
        if !matches!(
            declared.decl.kind,
            entia_syntax::ast::DeclKind::Aggregate | entia_syntax::ast::DeclKind::Entity
        ) {
            return None;
        }
        let params: Vec<(&'a str, Option<Ty>)> = action
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), self.resolve(&p.ty)))
            .collect();
        let mut scope = Scope {
            path,
            names: "a parameter or a let",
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
        self.carried.clear();
        let before = self.out.len();
        let mut rules = Vec::new();
        for rule in action.data_rules() {
            let typed = self.expr(cx, &scope, &rule.expr, Expect::Type(&Ty::Bool));
            rules.push((rule.name.text.clone(), typed.expr));
        }
        let mut first: HashMap<&'a str, Span> = action
            .params
            .iter()
            .map(|p| (p.name.text.as_str(), p.name.span))
            .collect();
        self.read_params = scope.params.len();
        if let Some(tree) = &action.branches {
            return self.branched_data(path, action, tree, cx, scope, first, rules, before);
        }
        let mut let_types: Vec<Option<Ty>> = Vec::new();
        let mut values: Vec<(usize, Option<Expr>)> = Vec::new();
        let mut body = Vec::new();
        // The `let`s stay in scope for the `return`.
        for stmt in &action.body {
            let StmtKind::Let { name, ty, value } = &stmt.kind else {
                continue;
            };
            let declared = ty.as_ref().map(|ty| {
                self.type_ref(scope.path, ty);
                self.resolve(ty)
            });
            let typed = match &declared {
                None => self.expr(cx, &scope, value, Expect::Free),
                Some(Some(ty)) => self.expr(cx, &scope, value, Expect::Type(ty)),
                Some(None) => self.expr(cx, &scope, value, Expect::Unknown),
            };
            self.fresh_name(&scope, &mut first, name);
            let ty = match declared {
                Some(ty) => ty,
                None => typed.ty.clone(),
            };
            let slot = self.data_slot(
                &mut scope,
                &mut let_types,
                &mut values,
                name.text.as_str(),
                ty,
                typed.expr.clone(),
            );
            if let Some(e) = typed.expr {
                body.push(Stmt::Let { slot, value: e });
            }
        }
        let mut named = Vec::new();
        for init in &action.computed_inits {
            let ty = self.aggregate_field_type(aggregate, &init.field);
            let e = self.data_value(cx, &scope, &init.value, ty.as_ref());
            let slot = self.data_slot(&mut scope, &mut let_types, &mut values, "", ty, e.clone());
            named.push((init.field.text.clone(), slot));
            if let Some(e) = e {
                body.push(Stmt::Let { slot, value: e });
            }
        }
        for start in &action.starts {
            for supply in &start.computed {
                let ty =
                    self.state_field_type(aggregate, &start.dimension, &start.state, &supply.field);
                let e = self.data_value(cx, &scope, &supply.value, ty.as_ref());
                let slot =
                    self.data_slot(&mut scope, &mut let_types, &mut values, "", ty, e.clone());
                named.push((
                    format!("{}.{}", start.dimension.text, supply.field.text),
                    slot,
                ));
                if let Some(e) = e {
                    body.push(Stmt::Let { slot, value: e });
                }
            }
        }
        if self.out.len() != before {
            return None;
        }
        let let_types = let_types.into_iter().collect::<Option<Vec<_>>>()?;
        let values = values
            .into_iter()
            .map(|(slot, e)| Some((slot, e?)))
            .collect::<Option<Vec<_>>>()?;
        let refined = Refined {
            params: scope
                .params
                .iter()
                .map(|(_, ty)| ty.clone())
                .collect::<Option<Vec<_>>>()?,
            result: Some(Ty::Bool),
            lets: let_types.clone(),
            sites: std::mem::take(&mut self.refine_sites),
            ensures: Vec::new(),
        };
        let requires = rules
            .into_iter()
            .map(|(name, expr)| Some(RunRequires { name, expr: expr? }))
            .collect::<Option<Vec<_>>>()?;
        body.push(Stmt::Return(Expr::Bool(true)));
        let function = RunFunction {
            name: format!("{aggregate}.{}", action.name.text),
            params: scope
                .params
                .iter()
                .map(|(name, ty)| {
                    Some(Field {
                        name: name.to_string(),
                        ty: ty.as_ref()?.erased(),
                    })
                })
                .collect::<Option<Vec<_>>>()?,
            result: Ty::Bool,
            requires,
            path: path.to_string(),
            sites: std::mem::take(&mut self.sites),
            let_types: let_types.iter().map(Ty::erased).collect(),
            body,
            commits: Vec::new(),
            pasted: Vec::new(),
            refined,
        };
        Some(ActionData {
            aggregate: aggregate.to_string(),
            action: action.name.text.clone(),
            function,
            values,
            carried: Vec::new(),
            reads: Vec::new(),
            checks: Vec::new(),
            named,
            each: Vec::new(),
            path: Vec::new(),
            others: Vec::new(),
            checked: None,
        })
    }

    /// The data of a constructor with `if` (SPEC.md §7.57). Its body is
    /// checked once, as one function whose branches return (what the
    /// prover proves the rules of the values in, `checked`); then each
    /// return gets the values on its way, in order, in let slots of its
    /// own: the `let`s, the conditions, and for a branch not taken the
    /// condition's opposite. `path` holds the slots that are `true` on the
    /// way to it. The data returned is the first return's, the others in
    /// `others`.
    #[allow(clippy::too_many_arguments)]
    fn branched_data(
        &mut self,
        path: &'a str,
        action: &'a Action,
        tree: &'a [CtorStmt],
        cx: &Cx<'_, 'a>,
        mut scope: Scope<'a>,
        mut first: HashMap<&'a str, Span>,
        rules: Vec<(String, Option<Expr>)>,
        before: usize,
    ) -> Option<ActionData> {
        let aggregate = action.aggregate.text.as_str();
        let returns = action.returns();
        let mut walk = Walk {
            let_types: Vec::new(),
            values: Vec::new(),
            returns: vec![None; returns.len()],
        };
        let mut trace = Vec::new();
        let mut body = self.ctor_walk(
            cx, &mut scope, &mut first, &mut walk, &mut trace, action, tree,
        );
        body.push(Stmt::Return(Expr::Bool(true)));
        if self.out.len() != before {
            return None;
        }
        let let_types = walk.let_types.into_iter().collect::<Option<Vec<_>>>()?;
        let requires = rules
            .into_iter()
            .map(|(name, expr)| Some(RunRequires { name, expr: expr? }))
            .collect::<Option<Vec<_>>>()?;
        let params = scope
            .params
            .iter()
            .map(|(name, ty)| {
                Some(Field {
                    name: name.to_string(),
                    ty: ty.as_ref()?.erased(),
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let refined_params = scope
            .params
            .iter()
            .map(|(_, ty)| ty.clone())
            .collect::<Option<Vec<_>>>()?;
        let sites = std::mem::take(&mut self.sites);
        let checked = RunFunction {
            name: format!("{aggregate}.{}", action.name.text),
            params: params.clone(),
            result: Ty::Bool,
            requires: requires.clone(),
            path: path.to_string(),
            sites: sites.clone(),
            let_types: let_types.iter().map(Ty::erased).collect(),
            body,
            commits: Vec::new(),
            pasted: Vec::new(),
            refined: Refined {
                params: refined_params.clone(),
                result: Some(Ty::Bool),
                lets: let_types.clone(),
                sites: std::mem::take(&mut self.refine_sites),
                ensures: Vec::new(),
            },
        };
        // Each return on its own: the values on its way, in order.
        let mut made = Vec::new();
        for found in walk.returns {
            let (trace, named) = found?;
            let mut slot_of: HashMap<usize, usize> = HashMap::new();
            let mut types: Vec<Ty> = Vec::new();
            let mut values: Vec<(usize, Expr)> = Vec::new();
            let mut way = Vec::new();
            for item in trace {
                match item {
                    Traced::Value(slot) => {
                        let value = walk.values[slot].as_ref()?;
                        let mapped = value.map_lets(&|k| slot_of[&k]);
                        slot_of.insert(slot, types.len());
                        values.push((types.len(), mapped));
                        types.push(let_types[slot].clone());
                    }
                    Traced::Holds(slot) => way.push(slot_of[&slot]),
                    Traced::Fails(slot) => {
                        way.push(types.len());
                        values.push((types.len(), Expr::Not(Box::new(Expr::Let(slot_of[&slot])))));
                        types.push(Ty::Bool);
                    }
                }
            }
            let mut body: Vec<Stmt> = values
                .iter()
                .map(|(slot, value)| Stmt::Let {
                    slot: *slot,
                    value: value.clone(),
                })
                .collect();
            body.push(Stmt::Return(Expr::Bool(true)));
            let function = RunFunction {
                name: format!("{aggregate}.{}", action.name.text),
                params: params.clone(),
                result: Ty::Bool,
                requires: requires.clone(),
                path: path.to_string(),
                sites: sites.clone(),
                let_types: types.iter().map(Ty::erased).collect(),
                body,
                commits: Vec::new(),
                pasted: Vec::new(),
                refined: Refined {
                    params: refined_params.clone(),
                    result: Some(Ty::Bool),
                    lets: types,
                    sites: Vec::new(),
                    ensures: Vec::new(),
                },
            };
            made.push(ActionData {
                aggregate: aggregate.to_string(),
                action: action.name.text.clone(),
                function,
                values,
                carried: Vec::new(),
                reads: Vec::new(),
                checks: Vec::new(),
                named: named
                    .into_iter()
                    .map(|(name, slot)| (name, slot_of[&slot]))
                    .collect(),
                each: Vec::new(),
                path: way,
                others: Vec::new(),
                checked: None,
            });
        }
        let mut made = made.into_iter();
        let mut data = made.next()?;
        data.others = made.collect();
        data.checked = Some(checked);
        Some(data)
    }

    /// One block of a constructor with `if` (SPEC.md §7.57): its statements
    /// as the checked function's, the values on the way in `trace`.
    #[allow(clippy::too_many_arguments)]
    fn ctor_walk(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        walk: &mut Walk,
        trace: &mut Vec<Traced>,
        action: &'a Action,
        block: &'a [CtorStmt],
    ) -> Vec<Stmt> {
        let aggregate = action.aggregate.text.as_str();
        let start = scope.lets.len();
        let mut told_here = Vec::new();
        let mut out = Vec::new();
        for stmt in block {
            match stmt {
                CtorStmt::Let(k) => {
                    let StmtKind::Let { name, ty, value } = &action.body[*k].kind else {
                        continue;
                    };
                    let declared = ty.as_ref().map(|ty| {
                        self.type_ref(scope.path, ty);
                        self.resolve(ty)
                    });
                    let typed = match &declared {
                        None => self.expr(cx, scope, value, Expect::Free),
                        Some(Some(ty)) => self.expr(cx, scope, value, Expect::Type(ty)),
                        Some(None) => self.expr(cx, scope, value, Expect::Unknown),
                    };
                    self.fresh_name(scope, first, name);
                    let ty = match declared {
                        Some(ty) => ty,
                        None => typed.ty.clone(),
                    };
                    let slot = walk.slot(scope, name.text.as_str(), ty, typed.expr.clone());
                    trace.push(Traced::Value(slot));
                    if let Some(e) = typed.expr {
                        out.push(Stmt::Let { slot, value: e });
                    }
                }
                CtorStmt::If {
                    cond,
                    then,
                    otherwise,
                    ..
                } => {
                    let typed = self.expr(cx, scope, cond, Expect::Type(&Ty::Bool));
                    // A condition that is exactly `name is none` tells the
                    // other way, and what follows an `if` whose block
                    // returns, that the option holds something (SPEC.md
                    // §7.27.4).
                    let tested = match &typed.expr {
                        Some(Expr::IsNone(of)) => match of.as_ref() {
                            Expr::Param(k) => Some(super::Place::Param(*k)),
                            Expr::Let(k) => Some(super::Place::Let(*k)),
                            _ => None,
                        },
                        _ => None,
                    };
                    let slot = walk.slot(scope, "", Some(Ty::Bool), typed.expr.clone());
                    trace.push(Traced::Value(slot));
                    if let Some(e) = typed.expr {
                        out.push(Stmt::Let { slot, value: e });
                    }
                    let mut way = trace.clone();
                    way.push(Traced::Holds(slot));
                    let then = self.ctor_walk(cx, scope, first, walk, &mut way, action, then);
                    let told = tested.filter(|place| scope.known.insert(*place));
                    // What follows an `if` without `else` is its other way.
                    trace.push(Traced::Fails(slot));
                    let otherwise = match otherwise.is_empty() {
                        true => Vec::new(),
                        false => self.ctor_walk(cx, scope, first, walk, trace, action, otherwise),
                    };
                    if let Some(place) = told {
                        told_here.push(place);
                    }
                    out.push(Stmt::If {
                        cond: Expr::Let(slot),
                        then,
                        otherwise,
                    });
                }
                CtorStmt::Return { index, .. } => {
                    let (inits, starts) = match *index {
                        0 => (&action.computed_inits, &action.starts),
                        k => (
                            &action.others[k - 1].computed_inits,
                            &action.others[k - 1].starts,
                        ),
                    };
                    let mut named = Vec::new();
                    for init in inits {
                        let ty = self.aggregate_field_type(aggregate, &init.field);
                        let e = self.data_value(cx, scope, &init.value, ty.as_ref());
                        let slot = walk.slot(scope, "", ty, e.clone());
                        trace.push(Traced::Value(slot));
                        named.push((init.field.text.clone(), slot));
                        if let Some(e) = e {
                            out.push(Stmt::Let { slot, value: e });
                        }
                    }
                    for start in starts {
                        for supply in &start.computed {
                            let ty = self.state_field_type(
                                aggregate,
                                &start.dimension,
                                &start.state,
                                &supply.field,
                            );
                            let e = self.data_value(cx, scope, &supply.value, ty.as_ref());
                            let slot = walk.slot(scope, "", ty, e.clone());
                            trace.push(Traced::Value(slot));
                            named.push((
                                format!("{}.{}", start.dimension.text, supply.field.text),
                                slot,
                            ));
                            if let Some(e) = e {
                                out.push(Stmt::Let { slot, value: e });
                            }
                        }
                    }
                    walk.returns[*index] = Some((trace.clone(), named));
                    out.push(Stmt::Return(Expr::Bool(true)));
                }
            }
        }
        for place in told_here {
            scope.known.remove(&place);
        }
        // The lets of the block are out of scope; their names are free
        // again.
        for (name, _) in &mut scope.lets[start..] {
            first.remove(*name);
            *name = "";
        }
        out
    }

    /// The fields of states an action's values may read by name (SPEC.md
    /// §7.12.12). A dimension is known to be in some of its states when a
    /// rule at the top of `requires` says `dimension is A or B`, or when
    /// the body moves it at the top (not inside an `if`) from its sources:
    /// the states every such rule and move allow. Each field of those
    /// states whose name is no parameter, field or dimension of the
    /// aggregate, and is held by one dimension only, becomes a parameter
    /// after the action's own. Its type is the field's when every known
    /// state has it with that type, and an option of it when some state
    /// has none or has it as an option; known states that disagree on the
    /// type leave the name unread. Returns the reads and the moves to check
    /// before the values (every top-level move of a dimension read).
    fn state_reads(
        &mut self,
        action: &'a Action,
        aggregate: &'a str,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
    ) -> (Vec<StateRead>, Vec<MoveCheck>) {
        let Some(declared) = self.declared.get(aggregate) else {
            return (Vec::new(), Vec::new());
        };
        let decl = declared.decl;
        let dims = &decl.dimensions;
        let state_index =
            |d: usize, name: &Name| dims[d].states.iter().position(|s| s.name.text == name.text);
        let dim_index = |name: &Name| dims.iter().position(|d| d.name.text == name.text);
        // Per dimension, the states it may be in; `None` when unknown.
        let mut known: Vec<Option<Vec<usize>>> = vec![None; dims.len()];
        let narrow = |known: &mut Vec<Option<Vec<usize>>>, d: usize, states: Vec<usize>| {
            known[d] = Some(match known[d].take() {
                None => states,
                Some(old) => old.into_iter().filter(|s| states.contains(s)).collect(),
            });
        };
        fn conjuncts<'e>(e: &'e AstExpr, out: &mut Vec<(&'e Name, &'e [Name])>) {
            match e {
                AstExpr::Is { dimension, states } => out.push((dimension, states)),
                AstExpr::And(a, b) => {
                    conjuncts(a, out);
                    conjuncts(b, out);
                }
                _ => {}
            }
        }
        for rule in action.state_rules() {
            let mut atoms = Vec::new();
            conjuncts(&rule.reading, &mut atoms);
            for (dimension, states) in atoms {
                let Some(d) = dim_index(dimension) else {
                    continue;
                };
                let states = states.iter().filter_map(|s| state_index(d, s)).collect();
                narrow(&mut known, d, states);
            }
        }
        let mut moves = Vec::new();
        for stmt in &action.body {
            if let StmtKind::Move(m) = &stmt.kind {
                let Some(d) = dim_index(&m.dimension) else {
                    continue;
                };
                let sources: Vec<usize> =
                    m.sources.iter().filter_map(|s| state_index(d, s)).collect();
                let Some(target) = state_index(d, &m.target) else {
                    continue;
                };
                narrow(&mut known, d, sources.clone());
                moves.push(MoveCheck {
                    dim: d,
                    sources,
                    target,
                });
            }
        }
        // Per field name, the dimension it is read from and per known
        // state the field.
        let taken = |name: &str| {
            action.params.iter().any(|p| p.name.text == name)
                || decl.fields.iter().any(|f| f.name.text == name)
                || dims.iter().any(|d| d.name.text == name)
        };
        let mut found: Vec<(&'a Name, usize)> = Vec::new();
        let mut twice: HashSet<&str> = HashSet::new();
        for (d, states) in known.iter().enumerate() {
            let Some(states) = states else { continue };
            let mut names: Vec<&'a Name> = Vec::new();
            for s in states {
                for f in &dims[d].states[*s].fields {
                    if !names.iter().any(|n| n.text == f.name.text) {
                        names.push(&f.name);
                    }
                }
            }
            for name in names {
                if taken(&name.text) {
                    continue;
                }
                if found.iter().any(|(n, _)| n.text == name.text) {
                    twice.insert(name.text.as_str());
                }
                found.push((name, d));
            }
        }
        let mut reads = Vec::new();
        let mut read_dims = HashSet::new();
        for (name, d) in found {
            if twice.contains(name.text.as_str()) {
                continue;
            }
            let states = known[d].as_ref().expect("a known dimension");
            let mut per_state = vec![None; dims[d].states.len()];
            let mut inner: Option<Ty> = None;
            let mut agree = true;
            let mut plain = true;
            for s in states {
                let Some((i, f)) = dims[d].states[*s]
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(_, f)| f.name.text == name.text)
                else {
                    plain = false;
                    continue;
                };
                let Some(ty) = self.resolve(&f.ty) else {
                    agree = false;
                    continue;
                };
                let (bare, option) = match ty {
                    Ty::Option(of) => (*of, true),
                    ty => (ty, false),
                };
                plain &= !option;
                match &inner {
                    Some(t) if *t != bare => agree = false,
                    Some(_) => {}
                    None => inner = Some(bare),
                }
                per_state[*s] = Some((i, option));
            }
            let (true, Some(inner)) = (agree, inner) else {
                continue;
            };
            let ty = if plain {
                inner
            } else {
                Ty::Option(Box::new(inner))
            };
            scope.params.push((name.text.as_str(), Some(ty)));
            first.insert(name.text.as_str(), name.span);
            read_dims.insert(d);
            reads.push(StateRead {
                dim: d,
                states: per_state,
                unwrap: plain,
            });
        }
        let checks = moves
            .into_iter()
            .filter(|m| read_dims.contains(&m.dim))
            .collect();
        (reads, checks)
    }

    /// The values of a block, in the order the run form visits them: each
    /// `let`, each value after `:=` (of a field or of a state's field) and
    /// each condition on data gets a let slot. Returns the block as
    /// function statements, for the proofs: a condition on the states
    /// tells nothing about data, so both of its branches are in it.
    #[allow(clippy::too_many_arguments)]
    fn data_block(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        let_types: &mut Vec<Option<Ty>>,
        values: &mut Vec<(usize, Option<Expr>)>,
        block: &'a [AstStmt],
        aggregate: &'a str,
    ) -> Vec<Stmt> {
        let start = scope.lets.len();
        let mut out = Vec::new();
        for stmt in block {
            match &stmt.kind {
                StmtKind::Let { name, ty, value } => {
                    let declared = ty.as_ref().map(|ty| {
                        self.type_ref(scope.path, ty);
                        self.resolve(ty)
                    });
                    let typed = match &declared {
                        None => self.expr(cx, scope, value, Expect::Free),
                        Some(Some(ty)) => self.expr(cx, scope, value, Expect::Type(ty)),
                        Some(None) => self.expr(cx, scope, value, Expect::Unknown),
                    };
                    self.fresh_name(scope, first, name);
                    let ty = match declared {
                        Some(ty) => ty,
                        None => typed.ty.clone(),
                    };
                    let slot = self.data_slot(
                        scope,
                        let_types,
                        values,
                        name.text.as_str(),
                        ty,
                        typed.expr.clone(),
                    );
                    if let Some(e) = typed.expr {
                        out.push(Stmt::Let { slot, value: e });
                    }
                }
                StmtKind::Edit(FieldEdit::Compute { field, value }) => {
                    let ty = self.aggregate_field_type(aggregate, field);
                    let e = self.data_value(cx, scope, value, ty.as_ref());
                    let slot = self.data_slot(scope, let_types, values, "", ty, e.clone());
                    if let Some(e) = e {
                        out.push(Stmt::Let { slot, value: e });
                    }
                }
                StmtKind::Move(m) => {
                    out.extend(self.supplied(cx, scope, let_types, values, m, aggregate));
                }
                // `lines[line].drop()`: the rules on data of the deletion,
                // worked out on the entity the key names (SPEC.md
                // §7.25.2).
                StmtKind::Edit(FieldEdit::List {
                    field,
                    param,
                    deletion: Some(d),
                    ..
                }) => {
                    let start = self.aggregate_start(scope, aggregate, field);
                    let keys = [(param, None)];
                    out.extend(self.drop_values(scope, let_types, values, start, &keys, &d.name));
                }
                // A change by identity, at any depth: `lines[line].f := e`,
                // `lines[line].parcels[parcel].status: A to B { f := e }`,
                // its values worked out where it is written, a move's as a
                // move of the aggregate's, on the entity's states (SPEC.md
                // §7.12.13).
                StmtKind::Line { list, change, .. } => {
                    let mut entity = self.list_entity(aggregate, list);
                    let mut last = change;
                    while let LineChange::Nested { list, change, .. } = last {
                        entity = entity.and_then(|owner| self.list_entity(&owner, list));
                        last = change;
                    }
                    match last {
                        LineChange::Move(m) => {
                            let Some(entity) = entity else {
                                continue;
                            };
                            out.extend(self.supplied(cx, scope, let_types, values, m, &entity));
                        }
                        LineChange::Compute { field, value } => {
                            let ty =
                                entity.and_then(|entity| self.aggregate_field_type(&entity, field));
                            let e = self.data_value(cx, scope, value, ty.as_ref());
                            let slot = self.data_slot(scope, let_types, values, "", ty, e.clone());
                            if let Some(e) = e {
                                out.push(Stmt::Let { slot, value: e });
                            }
                        }
                        LineChange::Drop { .. } => {
                            let (keys, name) = drop_keys(stmt_key(&stmt.kind), change);
                            let start = self.aggregate_start(scope, aggregate, list);
                            out.extend(
                                self.drop_values(scope, let_types, values, start, &keys, name),
                            );
                        }
                        _ => {}
                    }
                }
                // A loop whose members work values out of its entity
                // (SPEC.md §7.12.13): the entity is one more parameter,
                // about which only its type is known; so is the entity of
                // a loop nested in it, while its values are worked out.
                StmtKind::ForEach(each) if each.owner.is_none() => {
                    let computed = each_values(&each.body);
                    let mut data_conditions = Vec::new();
                    conditions_in(&each.body, &mut data_conditions);
                    if computed.is_empty() && !reads_data(&each.body) {
                        continue;
                    }
                    let Some(entity) = self.list_entity(aggregate, &each.list) else {
                        continue;
                    };
                    // A parameter's name is `E0221` (SPEC.md §7.14.4).
                    if scope.params.iter().any(|(n, _)| *n == each.line.text) {
                        continue;
                    }
                    self.fresh_name(scope, first, &each.line);
                    let param = scope.params.len();
                    scope
                        .params
                        .push((each.line.text.as_str(), Some(Ty::EntityRef(entity.clone()))));
                    let outer = Level {
                        decl: self.declared.get(entity.as_str()).map(|d| d.decl),
                        entity: entity.clone(),
                        param,
                        current: HashMap::new(),
                    };
                    // Every condition on data is typed, once, whether a
                    // value is under it or not.
                    let mut conditions: HashMap<*const ValueExpr, Option<Expr>> = HashMap::new();
                    for cond in data_conditions {
                        let typed = self.expr(cx, scope, cond, Expect::Type(&Ty::Bool));
                        conditions.insert(cond as *const ValueExpr, typed.expr);
                    }
                    // The loop and, below it, the loops nested in it whose
                    // values are being worked out, one rule at every depth;
                    // `open` holds the nested ones, each with the field of
                    // the entity around it that holds its list.
                    let mut levels = vec![outer];
                    let mut open: Vec<(*const ForEach, usize)> = Vec::new();
                    let mut failed: HashSet<*const ForEach> = HashSet::new();
                    for (field, value, path, nests) in computed {
                        let keep = open
                            .iter()
                            .zip(&nests)
                            .take_while(|((a, _), (b, _))| std::ptr::eq(*a, *b))
                            .count();
                        // A nested loop's entity is read inside it only.
                        while open.len() > keep {
                            open.pop();
                            if let Some(level) = levels.pop() {
                                scope.params[level.param].0 = "";
                            }
                        }
                        if nests
                            .iter()
                            .any(|(n, _)| failed.contains(&(*n as *const ForEach)))
                        {
                            continue;
                        }
                        let mut entered = true;
                        for (nested, _) in &nests[keep..] {
                            let around = levels.last().expect("the outermost loop");
                            let (owner, decl) = (around.entity.clone(), around.decl);
                            let list = decl.and_then(|d| {
                                d.fields
                                    .iter()
                                    .position(|f| f.name.text == nested.list.text)
                            });
                            let level = match list {
                                Some(_) => self.nested_level(
                                    cx,
                                    scope,
                                    first,
                                    &owner,
                                    nested,
                                    &mut conditions,
                                ),
                                None => None,
                            };
                            let (Some(level), Some(list)) = (level, list) else {
                                failed.insert(*nested as *const ForEach);
                                entered = false;
                                break;
                            };
                            open.push((*nested as *const ForEach, list));
                            levels.push(level);
                        }
                        if !entered {
                            continue;
                        }
                        let level = levels.len() - 1;
                        let supply = match value {
                            EachExpr::Supply(m, _) => Some(m),
                            _ => None,
                        };
                        let ty = match (field, supply) {
                            (Some(field), Some(m)) => self.state_field_type(
                                &levels[level].entity,
                                &m.dimension,
                                &m.target,
                                field,
                            ),
                            (Some(field), None) => {
                                self.aggregate_field_type(&levels[level].entity, field)
                            }
                            (None, _) => Some(Ty::Bool),
                        };
                        let mut carried = false;
                        let e = match value {
                            EachExpr::Value(value) => {
                                self.data_value(cx, scope, value, ty.as_ref())
                            }
                            // A field of the move's target state, or the
                            // fallback of `field := field else fallback`
                            // (SPEC.md §7.12.3.2), as for the aggregate.
                            EachExpr::Supply(m, value) => {
                                let field = field.expect("a supplied field");
                                let fallback = self.carried_else(
                                    scope,
                                    &levels[level].entity,
                                    m,
                                    field,
                                    value,
                                    ty.as_ref(),
                                );
                                carried = fallback.is_some();
                                self.data_value(cx, scope, fallback.unwrap_or(value), ty.as_ref())
                            }
                            // Typed above, once.
                            EachExpr::Cond(cond) => conditions[&(cond as *const ValueExpr)].clone(),
                            // Its type is checked with the action's changes.
                            // A parameter of `T` for an `Option<T>` field
                            // is `some` of it (SPEC.md §7.12.3).
                            EachExpr::Param(name) => scope
                                .params
                                .iter()
                                .position(|(n, _)| *n == name.text)
                                .map(|k| match (&ty, &scope.params[k].1) {
                                    (Some(Ty::Option(_)), Some(Ty::Option(_))) | (_, None) => {
                                        Expr::Param(k)
                                    }
                                    (Some(Ty::Option(_)), Some(_)) => {
                                        Expr::Some(Box::new(Expr::Param(k)))
                                    }
                                    _ => Expr::Param(k),
                                }),
                        };
                        // Worked out only for the entities the conditions
                        // on the way reach; the others keep the field as it
                        // is (SPEC.md §7.12.13, §7.56). In a nested loop,
                        // the ways in the loops around it come first, the
                        // outermost first.
                        let outer_ways = path.iter().map(|(way, taken)| (*way, *taken, 0));
                        let inner_ways: Vec<(Way<'a>, bool, usize)> = nests
                            .iter()
                            .enumerate()
                            .flat_map(|(k, (_, path))| {
                                path.iter().map(move |(way, taken)| (*way, *taken, k + 1))
                            })
                            .collect();
                        let mut guard: Option<Expr> = None;
                        let mut untyped = false;
                        for (test, taken, _) in outer_ways.chain(inner_ways) {
                            let t = match &conditions[&(test.cond as *const ValueExpr)] {
                                Some(t) => t.clone(),
                                None => {
                                    untyped = true;
                                    continue;
                                }
                            };
                            let t = match taken {
                                true => t,
                                false => Expr::Not(Box::new(t)),
                            };
                            guard = Some(match guard {
                                Some(g) => Expr::And(Box::new(g), Box::new(t)),
                                None => t,
                            });
                        }
                        // A field of a move's target state is worked out
                        // for an entity in one of the move's sources only
                        // (SPEC.md §7.12.13).
                        if let Some(m) = supply {
                            let on = &levels[level];
                            if let Some(t) = on
                                .decl
                                .and_then(|d| move_test(d, &on.entity, &Expr::Param(on.param), m))
                            {
                                guard = Some(match guard {
                                    Some(g) => Expr::And(Box::new(g), Box::new(t)),
                                    None => t,
                                });
                            }
                        }
                        let e = e.filter(|_| !untyped);
                        // The run form works the value out as a choice;
                        // the proof sees the tests as the way to it, so a
                        // refinement is proved under them. A condition an
                        // entity does not reach is false for it: no branch
                        // of it runs there.
                        let on = &levels[level];
                        // An entity the move does not reach has no value:
                        // the loop holds an option per entity.
                        let (e, ty) = match supply {
                            Some(_) => (
                                e.map(|e| Expr::Some(Box::new(e))),
                                ty.map(|ty| Ty::Option(Box::new(ty))),
                            ),
                            None => (e, ty),
                        };
                        let old = match field {
                            Some(_) if supply.is_some() => ty.as_ref().map(|ty| match ty {
                                Ty::Option(of) => Expr::None { of: of.erased() },
                                _ => unreachable!("an option"),
                            }),
                            Some(field) => on
                                .decl
                                .and_then(|d| {
                                    d.fields.iter().position(|f| f.name.text == field.text)
                                })
                                .map(|index| {
                                    on.current.get(field.text.as_str()).cloned().unwrap_or(
                                        Expr::EntityField {
                                            of: Box::new(Expr::Param(on.param)),
                                            entity: on.entity.clone(),
                                            field: index,
                                        },
                                    )
                                }),
                            None => Some(Expr::Bool(false)),
                        };
                        let (run, proof) = match (e, guard, old) {
                            (Some(e), Some(g), Some(old)) => (
                                Some(Expr::Choose {
                                    cond: Box::new(g.clone()),
                                    then: Box::new(e.clone()),
                                    otherwise: Box::new(old.clone()),
                                }),
                                Some((e, Some((g, old)))),
                            ),
                            (e, _, _) => (e.clone(), e.map(|e| (e, None))),
                        };
                        if let (Some(run), Some(field), None) = (&run, field, supply) {
                            levels[level]
                                .current
                                .insert(field.text.as_str(), run.clone());
                        }
                        let slot = self.data_slot(scope, let_types, values, "", ty, run);
                        if carried {
                            self.carried.push(slot);
                        }
                        let chain = levels[1..]
                            .iter()
                            .zip(&open)
                            .map(|(level, (_, list))| (level.param, *list))
                            .collect();
                        self.each.push((slot, param, chain));
                        match proof {
                            Some((e, Some((g, old)))) => out.push(Stmt::If {
                                cond: g,
                                then: vec![Stmt::Let { slot, value: e }],
                                otherwise: vec![Stmt::Let { slot, value: old }],
                            }),
                            Some((e, None)) => out.push(Stmt::Let { slot, value: e }),
                            None => {}
                        }
                    }
                    // The entities are read inside their loops only.
                    for level in &levels[1..] {
                        scope.params[level.param].0 = "";
                    }
                    scope.params[param].0 = "";
                    first.remove(each.line.text.as_str());
                }
                StmtKind::If(branch) => match branch.data() {
                    Some(cond) => {
                        let typed = self.expr(cx, scope, cond, Expect::Type(&Ty::Bool));
                        let slot = self.data_slot(
                            scope,
                            let_types,
                            values,
                            "",
                            Some(Ty::Bool),
                            typed.expr.clone(),
                        );
                        let then = self.data_block(
                            cx,
                            scope,
                            first,
                            let_types,
                            values,
                            &branch.then,
                            aggregate,
                        );
                        let otherwise = self.data_block(
                            cx,
                            scope,
                            first,
                            let_types,
                            values,
                            &branch.otherwise,
                            aggregate,
                        );
                        if let Some(e) = typed.expr {
                            out.push(Stmt::Let { slot, value: e });
                        }
                        out.push(Stmt::If {
                            cond: Expr::Let(slot),
                            then,
                            otherwise,
                        });
                    }
                    None => {
                        out.extend(self.data_block(
                            cx,
                            scope,
                            first,
                            let_types,
                            values,
                            &branch.then,
                            aggregate,
                        ));
                        out.extend(self.data_block(
                            cx,
                            scope,
                            first,
                            let_types,
                            values,
                            &branch.otherwise,
                            aggregate,
                        ));
                    }
                },
                _ => {}
            }
        }
        // A let is in scope up to the end of its block.
        for (name, _) in &mut scope.lets[start..] {
            first.remove(*name);
            *name = "";
        }
        out
    }

    /// The entity of a loop nested in a loop with values (SPEC.md
    /// §7.12.13) as one more parameter, read by name while its values are
    /// worked out, with its conditions on data typed into `conditions`.
    /// `None` when its name is taken (`E0221`, `E0241`) or its list unknown.
    fn nested_level(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        first: &mut HashMap<&'a str, Span>,
        owner: &str,
        nested: &'a ForEach,
        conditions: &mut HashMap<*const ValueExpr, Option<Expr>>,
    ) -> Option<Level<'a>> {
        let entity = self.list_entity(owner, &nested.list)?;
        if scope.params.iter().any(|(n, _)| *n == nested.line.text) {
            return None;
        }
        self.fresh_name(scope, first, &nested.line);
        first.remove(nested.line.text.as_str());
        let param = scope.params.len();
        scope.params.push((
            nested.line.text.as_str(),
            Some(Ty::EntityRef(entity.clone())),
        ));
        let mut inner = Vec::new();
        conditions_in(&nested.body, &mut inner);
        for cond in inner {
            let typed = self.expr(cx, scope, cond, Expect::Type(&Ty::Bool));
            conditions.insert(cond as *const ValueExpr, typed.expr);
        }
        Some(Level {
            decl: self.declared.get(entity.as_str()).map(|d| d.decl),
            entity,
            param,
            current: HashMap::new(),
        })
    }

    /// A value given after `:=`, of the type of what it sets.
    fn data_value(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &Scope<'a>,
        value: &'a ValueExpr,
        ty: Option<&Ty>,
    ) -> Option<Expr> {
        match ty {
            Some(ty) => self.expr(cx, scope, value, Expect::Type(ty)).expr,
            None => {
                self.expr(cx, scope, value, Expect::Unknown);
                None
            }
        }
    }

    /// A new let slot, named `name` (`""` for a value no one names).
    fn data_slot(
        &mut self,
        scope: &mut Scope<'a>,
        let_types: &mut Vec<Option<Ty>>,
        values: &mut Vec<(usize, Option<Expr>)>,
        name: &'a str,
        ty: Option<Ty>,
        e: Option<Expr>,
    ) -> usize {
        let slot = scope.lets.len();
        scope.lets.push((name, ty.clone()));
        let_types.push(ty);
        values.push((slot, e));
        slot
    }

    /// The fallback of `field := field else fallback` in a move, where
    /// `field` names no parameter, `let` or field of the aggregate and is
    /// the supplied field itself, held by a source state (SPEC.md
    /// §7.12.3.2). A source's field must be the target's type or an option
    /// of it (`E0226`).
    fn carried_else(
        &mut self,
        scope: &Scope<'a>,
        aggregate: &str,
        m: &'a entia_syntax::ast::Move,
        field: &Name,
        value: &'a ValueExpr,
        ty: Option<&Ty>,
    ) -> Option<&'a ValueExpr> {
        let ValueExprKind::Else { of, otherwise } = &value.ungrouped().kind else {
            return None;
        };
        let ValueExprKind::Name(name) = &of.ungrouped().kind else {
            return None;
        };
        // A field of a state read by name (SPEC.md §7.12.12) is a
        // parameter after the action's own; it does not count here.
        let named = match scope.named(name) {
            Some((super::Place::Param(k), _)) => k < self.read_params,
            other => other.is_some(),
        };
        if *name != field.text || named {
            return None;
        }
        let decl = self.declared.get(aggregate)?.decl;
        let d = decl
            .dimensions
            .iter()
            .find(|d| d.name.text == m.dimension.text)?;
        let held: Vec<&entia_syntax::ast::Field> = m
            .sources
            .iter()
            .filter_map(|s| d.states.iter().find(|x| x.name.text == s.text))
            .filter_map(|s| s.fields.iter().find(|f| f.name.text == *name))
            .collect();
        if held.is_empty() {
            return None;
        }
        if let Some(ty) = ty {
            let inner = match ty {
                Ty::Option(inner) => inner.as_ref().clone(),
                other => other.clone(),
            };
            for f in &held {
                let Some(found) = self.resolve(&f.ty) else {
                    continue;
                };
                let fits = found == inner || found == Ty::Option(Box::new(inner.clone()));
                if !fits {
                    self.report(
                        Diagnostic::new(
                            Code::TypeMismatch,
                            scope.path,
                            of.span,
                            format!(
                                "`{name}` in the state the dimension is in has the type `{}`; \
                                 `{}` takes a `{}` or an option of it",
                                super::ty_text(&found),
                                field.text,
                                super::ty_text(&inner)
                            ),
                        )
                        .with_expected(format!("`{}`", super::ty_text(&inner)))
                        .with_found(format!("`{}`", super::ty_text(&found))),
                    );
                }
            }
        }
        Some(otherwise)
    }

    /// The fields of a move's target state given after `:=`, of a
    /// dimension of `owner`, the aggregate or, by identity, an entity of
    /// one of its lists (SPEC.md §7.12.11, §7.12.13): each worked out into
    /// a let slot of its own.
    fn supplied(
        &mut self,
        cx: &Cx<'_, 'a>,
        scope: &mut Scope<'a>,
        let_types: &mut Vec<Option<Ty>>,
        values: &mut Vec<(usize, Option<Expr>)>,
        m: &'a entia_syntax::ast::Move,
        owner: &str,
    ) -> Vec<Stmt> {
        let mut out = Vec::new();
        for supply in &m.computed {
            let ty = self.state_field_type(owner, &m.dimension, &m.target, &supply.field);
            // `field := field else fallback`: the field of the state the
            // dimension is in (SPEC.md §7.12.3.2).
            let fallback =
                self.carried_else(scope, owner, m, &supply.field, &supply.value, ty.as_ref());
            let carried = fallback.is_some();
            let e = self.data_value(cx, scope, fallback.unwrap_or(&supply.value), ty.as_ref());
            let slot = self.data_slot(scope, let_types, values, "", ty, e.clone());
            if carried {
                self.carried.push(slot);
            }
            if let Some(e) = e {
                out.push(Stmt::Let { slot, value: e });
            }
        }
        out
    }

    /// An owned list of the aggregate, read on the aggregate before the
    /// step, with its entity; `None` when it is not one.
    fn aggregate_start(
        &self,
        scope: &Scope<'a>,
        aggregate: &str,
        list: &Name,
    ) -> Option<(Expr, String)> {
        let _ = scope;
        let decl = self.declared.get(aggregate)?.decl;
        let field = decl.fields.iter().position(|f| f.name.text == list.text)?;
        Some((
            Expr::AggregateField {
                of: Box::new(Expr::Param(0)),
                aggregate: aggregate.to_string(),
                field,
            },
            self.list_entity(aggregate, list)?,
        ))
    }

    /// The rules on data of the deletion `name` of `entity` (SPEC.md
    /// §7.25.2), in order.
    pub(super) fn drop_rules(&self, entity: &str, name: &str) -> Vec<DeletionRule> {
        self.deletion_rules
            .iter()
            .filter(|r| r.entity == entity && r.deletion == name)
            .cloned()
            .collect()
    }

    /// The entity of the list field `list` of the entity `entity`.
    fn entity_list(&self, entity: &str, list: &Name) -> Option<(usize, String)> {
        let decl = self.declared.get(entity)?.decl;
        let field = decl.fields.iter().position(|f| f.name.text == list.text)?;
        Some((field, self.list_entity(entity, list)?))
    }

    /// The entity of the deletion a drop names along `keys`, from the list
    /// of `entity`: the entity of each key's list in turn.
    fn dropped_entity(&self, entity: &str, keys: &[(&Name, Option<&Name>)]) -> Option<String> {
        let mut entity = entity.to_string();
        for (_, next) in keys {
            if let Some(next) = next {
                entity = self.entity_list(&entity, next)?.1;
            }
        }
        Some(entity)
    }

    /// The rules on data of a drop (SPEC.md §7.25.2), each worked out into
    /// a let slot of its own: on the entity the keys name, from the list
    /// `start` (an expression and its entity), true when a key names none
    /// (the drop then fails `NotFound`).
    fn drop_values(
        &mut self,
        scope: &mut Scope<'a>,
        let_types: &mut Vec<Option<Ty>>,
        values: &mut Vec<(usize, Option<Expr>)>,
        start: Option<(Expr, String)>,
        keys: &[(&Name, Option<&Name>)],
        name: &Name,
    ) -> Vec<Stmt> {
        let Some((list, entity)) = start else {
            return Vec::new();
        };
        let Some(dropped) = self.dropped_entity(&entity, keys) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for rule in self.drop_rules(&dropped, &name.text) {
            let e = self.by_keys(scope, list.clone(), &entity, keys, &rule);
            let slot = self.data_slot(scope, let_types, values, "", Some(Ty::Bool), e.clone());
            if let Some(e) = e {
                out.push(Stmt::Let { slot, value: e });
            }
        }
        out
    }

    /// `rule` on the entity of `list` (whose entity is `entity`) that the
    /// first key names, or along the rest of the keys on the entity the
    /// next names in its list; `true` where a key names none.
    pub(super) fn by_keys(
        &self,
        scope: &Scope<'a>,
        list: Expr,
        entity: &str,
        keys: &[(&Name, Option<&Name>)],
        rule: &DeletionRule,
    ) -> Option<Expr> {
        let ((key, next), rest) = keys.split_first()?;
        let decl = self.declared.get(entity)?.decl;
        let identity = decl.fields.iter().position(|f| f.identity.is_some())?;
        let key = scope.params.iter().position(|(n, _)| *n == key.text)?;
        let find = Expr::ListFind {
            of: Box::new(list.clone()),
            element: Ty::EntityRef(entity.to_string()),
            field: Some(identity),
            key: Box::new(Expr::Param(key)),
        };
        let found = Expr::ListAt {
            element: Ty::EntityRef(entity.to_string()),
            of: Box::new(list),
            position: Box::new(find.clone()),
        };
        let then = match next {
            None => rule.on(&found, decl.fields.len()),
            Some(next) => {
                let (field, inner) = self.entity_list(entity, next)?;
                let list = Expr::EntityField {
                    of: Box::new(found),
                    entity: entity.to_string(),
                    field,
                };
                self.by_keys(scope, list, &inner, rest, rule)?
            }
        };
        Some(Expr::Choose {
            cond: Box::new(Expr::Order {
                op: crate::run::OrderOp::Ge,
                dec: false,
                left: Box::new(find),
                right: Box::new(Expr::Int(0)),
            }),
            then: Box::new(then),
            otherwise: Box::new(Expr::Bool(true)),
        })
    }

    /// The entity of an owned list of the aggregate.
    fn list_entity(&self, aggregate: &str, list: &Name) -> Option<String> {
        self.field_entity(aggregate, &list.text)
    }

    /// The entity of the owned list field `list` of an aggregate or entity.
    pub(super) fn field_entity(&self, owner: &str, list: &str) -> Option<String> {
        let decl = self.declared.get(owner)?.decl;
        let f = decl.fields.iter().find(|f| f.name.text == list)?;
        match self.resolve(&f.ty)? {
            Ty::List(element) => match *element {
                Ty::EntityRef(entity) => Some(entity),
                _ => None,
            },
            _ => None,
        }
    }

    fn aggregate_field_type(&self, aggregate: &str, field: &Name) -> Option<Ty> {
        let decl = self.declared.get(aggregate)?.decl;
        let f = decl.fields.iter().find(|f| f.name.text == field.text)?;
        self.resolve(&f.ty)
    }

    fn state_field_type(
        &self,
        aggregate: &str,
        dimension: &Name,
        state: &Name,
        field: &Name,
    ) -> Option<Ty> {
        let decl = self.declared.get(aggregate)?.decl;
        let d = decl
            .dimensions
            .iter()
            .find(|d| d.name.text == dimension.text)?;
        let s = d.states.iter().find(|s| s.name.text == state.text)?;
        let f = s.fields.iter().find(|f| f.name.text == field.text)?;
        self.resolve(&f.ty)
    }
}

/// What the walk of a constructor with `if` gathers (SPEC.md §7.57): the
/// type and value of each let slot of the checked function, and per return
/// the values on its way and the slot of each value it gives, by name.
struct Walk {
    let_types: Vec<Option<Ty>>,
    values: Vec<Option<Expr>>,
    returns: Vec<Option<Reached>>,
}

/// A return reached: the steps on the way to it, and the let slot of each
/// value it gives, by name.
type Reached = (Vec<Traced>, Vec<(String, usize)>);

impl Walk {
    /// A new let slot, named `name` (`""` for a value no one names).
    fn slot<'a>(
        &mut self,
        scope: &mut Scope<'a>,
        name: &'a str,
        ty: Option<Ty>,
        e: Option<Expr>,
    ) -> usize {
        let slot = scope.lets.len();
        scope.lets.push((name, ty.clone()));
        self.let_types.push(ty);
        self.values.push(e);
        slot
    }
}

/// A step on the way to a return of a constructor with `if` (SPEC.md
/// §7.57): a value worked out in a let slot of the checked function, or a
/// condition that is true (`Holds`) or false (`Fails`) there.
#[derive(Clone, Copy)]
enum Traced {
    Value(usize),
    Holds(usize),
    Fails(usize),
}
