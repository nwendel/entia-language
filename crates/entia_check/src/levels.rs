//! Levels of entities that own entities (SPEC.md §7.14.10). Every entity
//! that owns lists of entities is checked as its own small machine: its own
//! dimensions plus capped counts of the tags of its direct entities. The
//! machine is a Core aggregate, so both model checkers check it unchanged.
//!
//! Its start states come from the entity's constructors. Its actions are
//! what each action of every aggregate can do to **one** entity of that
//! type: the members by identity that reach it, and the `for each` bodies
//! that run on it. What such a step would read outside the entity (the
//! aggregate's states and rules, the entity's siblings, an outer loop's
//! entity) is taken either way: an `if` outside the entity contributes both
//! its branches, and a condition inside the entity's loop body that reads
//! something outside it is tried with every value of those atoms. The level
//! therefore has every step a real run can make on one entity (and
//! possibly more), which keeps the check sound and makes it approximate.

use crate::File;
use crate::core::{
    Action, AggregateDecl, AggregateSource, Create, Declared, Dimension, Invariant, Names,
    OwnedList, Stmt, TagExpr, data_variants, dimensions, fields, line_type, reads_lists,
    start_states, sub_lists,
};
use entia_diagnostics::Span;
use entia_syntax::ast::{
    Action as AstAction, ActionKind, Decl, DeclKind, Expr, LineChange, Quantifier, Stmt as AstStmt,
    StmtKind,
};
use std::collections::HashMap;

/// The owned lists of an aggregate or an entity: field name and entity.
fn owned<'a>(declared: &Declared<'a>, decl: &'a Decl) -> Vec<(&'a str, &'a str, &'a Decl)> {
    decl.fields
        .iter()
        .filter_map(|f| {
            let (file, entity) = line_type(f, |n| declared.get(n).copied())?;
            Some((f.name.text.as_str(), file, entity))
        })
        .collect()
}

fn decl_name(d: &Decl) -> &str {
    d.name.as_ref().map_or("", |n| n.text.as_str())
}

/// Every level of the program, in file path order of the entities.
pub(crate) fn levels(
    declared: &Declared<'_>,
    files: &[File<'_>],
) -> Vec<(AggregateDecl, AggregateSource)> {
    let actions: Vec<(&str, &AstAction)> = files
        .iter()
        .filter_map(|f| Some((f.path, f.syntax.action.as_ref()?)))
        .collect();
    let aggregates: Vec<(&str, &Decl)> = files
        .iter()
        .filter_map(|f| Some((f.path, f.syntax.decl.as_ref()?)))
        .filter(|(_, d)| d.kind == DeclKind::Aggregate && d.refines.is_none())
        .collect();
    let mut out = Vec::new();
    for file in files {
        let Some(entity) = &file.syntax.decl else {
            continue;
        };
        if entity.kind != DeclKind::Entity || owned(declared, entity).is_empty() {
            continue;
        }
        out.push(level(declared, file.path, entity, &aggregates, &actions));
    }
    out
}

fn level(
    declared: &Declared<'_>,
    path: &str,
    entity: &Decl,
    aggregates: &[(&str, &Decl)],
    actions: &[(&str, &AstAction)],
) -> (AggregateDecl, AggregateSource) {
    let name = decl_name(entity).to_string();
    let dims = dimensions(declared, entity);
    let children = owned(declared, entity);
    let lists: Vec<OwnedList> = children
        .iter()
        .map(|(field, _, child)| OwnedList {
            name: field.to_string(),
            entity: decl_name(child).to_string(),
            dims: dimensions(declared, child),
            starts: start_states(child),
            lists: sub_lists(declared, child),
        })
        .collect();
    let names = Names {
        dims: &dims,
        lists: &lists,
    };

    // Start states: the entity's constructors (SPEC.md §7.25.4).
    let firsts: Vec<usize> = entity
        .dimensions
        .iter()
        .map(|d| d.states.iter().position(|s| s.start.is_some()).unwrap_or(0))
        .collect();
    let mut creates = Vec::new();
    for (_, a) in actions {
        if a.aggregate.text != name || a.kind != ActionKind::New {
            continue;
        }
        // Each return is a start (SPEC.md §7.57).
        for one in a.returns() {
            let mut start = firsts.clone();
            for s in &one.starts {
                if let Some(d) = dims.iter().position(|d| d.name == s.dimension.text) {
                    start[d] = Names::state(&dims, d, &s.state.text);
                }
            }
            creates.push(Create {
                name: a.name.text.clone(),
                start,
            });
        }
    }
    if creates.is_empty() && firsts.iter().any(|&k| k != 0) {
        creates.push(Create {
            name: String::new(),
            start: firsts,
        });
    }

    // Steps: what each action of every aggregate does to one such entity.
    let mut level_actions = Vec::new();
    let mut action_spans = Vec::new();
    for (aggregate_path, aggregate) in aggregates {
        let aggregate_name = decl_name(aggregate);
        let mut mine: Vec<(&str, &AstAction)> = actions
            .iter()
            .filter(|(_, a)| a.aggregate.text == aggregate_name)
            .copied()
            .collect();
        mine.sort_by_key(|(p, _)| *p);
        let _ = aggregate_path;
        let project = Projection {
            declared,
            target: &name,
            names: &names,
            callees: mine
                .iter()
                .filter(|(_, a)| a.kind == ActionKind::Change)
                .map(|(_, a)| (a.name.text.as_str(), *a))
                .collect(),
        };
        let top = owned(declared, aggregate);
        for (action_path, a) in &mine {
            if a.kind != ActionKind::Change || a.private.is_some() {
                continue;
            }
            for variant in data_variants(&a.body) {
                for body in project.action(&variant, &top) {
                    if body.is_empty() {
                        continue;
                    }
                    level_actions.push(Action {
                        name: format!("{aggregate_name}.{}", a.name.text),
                        delete: false,
                        private: false,
                        guard: TagExpr::Lit(true),
                        body,
                    });
                    action_spans.push((action_path.to_string(), a.name.span));
                }
            }
        }
    }

    // The entity's invariants that read its own lists (the others are
    // checked exactly on its owner, SPEC.md §7.14.8).
    let read: Vec<_> = entity
        .invariants
        .iter()
        .filter(|i| reads_lists(&i.expr))
        .collect();
    let invariants = read
        .iter()
        .map(|i| Invariant {
            name: i.name.text.clone(),
            expr: names.expr(&i.expr, None),
        })
        .collect();
    let state_spans = |file: &str, d: &Decl| -> Vec<(String, Vec<Span>)> {
        d.dimensions
            .iter()
            .map(|d| {
                (
                    d.from.clone().unwrap_or_else(|| file.to_string()),
                    d.states.iter().map(|s| s.name.span).collect(),
                )
            })
            .collect()
    };
    let source = AggregateSource {
        file: path.to_string(),
        states: state_spans(path, entity),
        line_states: children
            .iter()
            .map(|(_, file, child)| state_spans(file, child))
            .collect(),
        actions: action_spans,
        invariants: read
            .iter()
            .map(|i| (path.to_string(), i.name.span))
            .collect(),
        level: true,
    };
    let decl = AggregateDecl {
        name,
        fields: fields(declared, &entity.fields),
        dims,
        lists,
        creates,
        actions: level_actions,
        invariants,
    };
    (decl, source)
}

/// The members by identity of one path of `list[key]` steps to a target
/// entity: the chain, and the target's changes in its level.
type Groups = Vec<(Vec<(String, String)>, Vec<Stmt>)>;

struct Projection<'p, 'a> {
    declared: &'p Declared<'a>,
    /// The entity whose level this is.
    target: &'p str,
    names: &'p Names<'p>,
    /// The aggregate's change actions by name, for calls.
    callees: HashMap<&'a str, &'a AstAction>,
}

impl<'a> Projection<'_, 'a> {
    /// The level bodies of one way through an aggregate action: one per
    /// place that reaches one target entity, per branch path.
    fn action(&self, body: &'a [AstStmt], top: &[(&'a str, &'a str, &'a Decl)]) -> Vec<Vec<Stmt>> {
        let mut out = Vec::new();
        for path in self.paths(body, 4) {
            // By identity: the members of one chain of `list[key]` to a
            // target entity, together.
            let mut groups: Groups = Vec::new();
            for stmt in &path {
                match &stmt.kind {
                    StmtKind::Line { list, key, change } => {
                        let Some((_, _, entity)) = top.iter().find(|(l, _, _)| *l == list.text)
                        else {
                            continue;
                        };
                        let chain = vec![(list.text.clone(), key.text.clone())];
                        self.by_key(entity, chain, change, &mut groups);
                    }
                    StmtKind::ForEach(each) if each.owner.is_none() => {
                        let Some((_, _, entity)) =
                            top.iter().find(|(l, _, _)| *l == each.list.text)
                        else {
                            continue;
                        };
                        out.extend(self.each(
                            entity,
                            &each.line.text,
                            &each.body,
                            each.filter.as_ref(),
                        ));
                    }
                    _ => {}
                }
            }
            out.extend(groups.into_iter().map(|(_, body)| body));
        }
        out
    }

    /// The branch paths of a body at a level above the target's loop:
    /// every `if` both ways, calls pasted in `fuel` deep.
    fn paths(&self, body: &'a [AstStmt], fuel: usize) -> Vec<Vec<&'a AstStmt>> {
        let mut acc: Vec<Vec<&'a AstStmt>> = vec![Vec::new()];
        for stmt in body {
            let options: Vec<Vec<&'a AstStmt>> = match &stmt.kind {
                StmtKind::If(i) => {
                    let mut o = self.paths(&i.then, fuel);
                    o.extend(self.paths(&i.otherwise, fuel));
                    o
                }
                StmtKind::Call(c) => match self.callees.get(c.name.text.as_str()) {
                    Some(callee) if fuel > 0 => self.paths(&callee.body, fuel - 1),
                    _ => vec![Vec::new()],
                },
                _ => vec![vec![stmt]],
            };
            acc = acc
                .iter()
                .flat_map(|p| {
                    options.iter().map(move |q| {
                        let mut r = p.clone();
                        r.extend(q.iter().copied());
                        r
                    })
                })
                .collect();
        }
        acc
    }

    /// `list[key].change` on `entity`, reached by `chain`: a change of the
    /// target joins the group of its chain; a change further down follows
    /// the chain.
    fn by_key(
        &self,
        entity: &'a Decl,
        chain: Vec<(String, String)>,
        change: &'a LineChange,
        groups: &mut Groups,
    ) {
        if decl_name(entity) == self.target {
            let own = self.own(change);
            match groups.iter_mut().find(|(c, _)| *c == chain) {
                Some((_, body)) => body.extend(own),
                None => groups.push((chain.clone(), own)),
            }
        }
        if let LineChange::Nested { list, key, change } = change
            && let Some((_, _, child)) = owned(self.declared, entity)
                .into_iter()
                .find(|(l, _, _)| *l == list.text)
        {
            let mut deeper = chain;
            deeper.push((list.text.clone(), key.text.clone()));
            self.by_key(child, deeper, change, groups);
        }
    }

    /// A change by identity of the target itself, in its level.
    fn own(&self, change: &LineChange) -> Vec<Stmt> {
        let names = self.names;
        let list = |name: &str| names.lists.iter().position(|l| l.name == name);
        match change {
            LineChange::Move(m) => vec![Stmt::Move(Names::mv(names.dims, m))],
            LineChange::Assign { .. } | LineChange::Compute { .. } => Vec::new(),
            LineChange::List {
                field, operation, ..
            } => match list(&field.text) {
                Some(l) if operation.text == "append" => vec![Stmt::Append(l)],
                Some(l) => vec![Stmt::Remove(l)],
                None => Vec::new(),
            },
            LineChange::Nested {
                list: name, change, ..
            } => {
                let Some(l) = list(&name.text) else {
                    return Vec::new();
                };
                match change.as_ref() {
                    LineChange::Move(m) => {
                        let m = Names::mv(&names.lists[l].dims, m);
                        vec![Stmt::Line {
                            list: l,
                            dim: m.dim,
                            sources: m.sources,
                            target: m.target,
                        }]
                    }
                    _ => vec![Stmt::Touch(l)],
                }
            }
            LineChange::Drop { list: name, .. } => {
                list(&name.text).map(Stmt::Remove).into_iter().collect()
            }
        }
    }

    /// `for each var in list { body }` over entities of `entity`: when they
    /// are the target, the body run on one of them; else the nested loops
    /// that reach the target, along every branch path of the body.
    fn each(
        &self,
        entity: &'a Decl,
        var: &str,
        body: &'a [AstStmt],
        filter: Option<&'a Expr>,
    ) -> Vec<Vec<Stmt>> {
        if decl_name(entity) == self.target {
            return self.target_loop(var, body, filter);
        }
        let mut out = Vec::new();
        for path in self.paths(body, 0) {
            for stmt in path {
                if let StmtKind::ForEach(inner) = &stmt.kind
                    && inner.owner.as_ref().is_some_and(|o| o.text == var)
                    && let Some((_, _, child)) = owned(self.declared, entity)
                        .into_iter()
                        .find(|(l, _, _)| *l == inner.list.text)
                {
                    out.extend(self.each(
                        child,
                        &inner.line.text,
                        &inner.body,
                        inner.filter.as_ref(),
                    ));
                }
            }
        }
        out
    }

    /// The body of a loop over target entities, on one of them: every
    /// atom outside the entity tried both ways.
    fn target_loop(
        &self,
        var: &str,
        body: &'a [AstStmt],
        filter: Option<&'a Expr>,
    ) -> Vec<Vec<Stmt>> {
        let mut count = Unknowns::counting();
        self.loop_body(var, body, filter, &mut count);
        let n = count.seen;
        (0..1usize << n)
            .map(|mask| {
                let mut values = Unknowns::with(mask, n);
                self.loop_body(var, body, filter, &mut values)
            })
            .collect()
    }

    fn loop_body(
        &self,
        var: &str,
        body: &'a [AstStmt],
        filter: Option<&'a Expr>,
        unknowns: &mut Unknowns,
    ) -> Vec<Stmt> {
        let inner = self.target_stmts(var, body, unknowns);
        match filter {
            Some(c) => vec![Stmt::If {
                cond: self.cond(c, var, None, unknowns),
                then: inner,
                otherwise: Vec::new(),
            }],
            None => inner,
        }
    }

    /// The members of a loop body on the target entity `var`, in its level.
    fn target_stmts(&self, var: &str, body: &'a [AstStmt], unknowns: &mut Unknowns) -> Vec<Stmt> {
        let names = self.names;
        let mut out = Vec::new();
        for stmt in body {
            match &stmt.kind {
                // A move inside `for each` is a filter (SPEC.md §7.14.4).
                StmtKind::Each {
                    line,
                    change: LineChange::Move(m),
                } if line.text == var => {
                    let m = Names::mv(names.dims, m);
                    out.push(Stmt::If {
                        cond: TagExpr::Is(m.dim, m.sources.clone()),
                        then: vec![Stmt::Move(m)],
                        otherwise: Vec::new(),
                    });
                }
                // A condition on the entity's data: either way (SPEC.md
                // §7.56).
                StmtKind::If(i) => out.push(Stmt::If {
                    cond: match i.data {
                        Some(_) => TagExpr::Lit(unknowns.next()),
                        None => self.cond(&i.cond, var, None, unknowns),
                    },
                    then: self.target_stmts(var, &i.then, unknowns),
                    otherwise: self.target_stmts(var, &i.otherwise, unknowns),
                }),
                StmtKind::ForEach(inner) if inner.owner.as_ref().is_some_and(|o| o.text == var) => {
                    let Some(l) = names.lists.iter().position(|l| l.name == inner.list.text) else {
                        continue;
                    };
                    let body = self.child_stmts(l, &inner.line.text, &inner.body, unknowns);
                    let body = match &inner.filter {
                        Some(c) => vec![Stmt::If {
                            cond: self.cond(c, var, Some((&inner.line.text, l)), unknowns),
                            then: body,
                            otherwise: Vec::new(),
                        }],
                        None => body,
                    };
                    out.push(Stmt::ForEach { list: l, body });
                }
                _ => {}
            }
        }
        out
    }

    /// The members of a loop over the target's own list `l`, in Core's
    /// `ForEach` form: moves of the loop's entity and `if`s.
    fn child_stmts(
        &self,
        l: usize,
        var: &str,
        body: &'a [AstStmt],
        unknowns: &mut Unknowns,
    ) -> Vec<Stmt> {
        let dims = &self.names.lists[l].dims;
        let mut out = Vec::new();
        for stmt in body {
            match &stmt.kind {
                StmtKind::Each {
                    line,
                    change: LineChange::Move(m),
                } if line.text == var => out.push(Stmt::Move(Names::mv(dims, m))),
                StmtKind::If(i) => out.push(Stmt::If {
                    cond: match &i.data {
                        // A condition on the nested entity's data: either
                        // way per entity (SPEC.md §7.56), named where it is
                        // written until `core::elaborate` gives it the run
                        // form's name.
                        Some(data) => nested_condition(data.span.start),
                        None => self.cond(&i.cond, "", Some((var, l)), unknowns),
                    },
                    then: self.child_stmts(l, var, &i.then, unknowns),
                    otherwise: self.child_stmts(l, var, &i.otherwise, unknowns),
                }),
                _ => {}
            }
        }
        out
    }

    /// A condition in the target's level. `var` is the target's loop name;
    /// `child` the loop over one of its own lists. Atoms outside them are
    /// unknown.
    fn cond(
        &self,
        e: &Expr,
        var: &str,
        child: Option<(&str, usize)>,
        unknowns: &mut Unknowns,
    ) -> TagExpr {
        let names = self.names;
        let mut go = |e: &Expr| Box::new(self.cond(e, var, child, unknowns));
        match e {
            Expr::LineIs {
                line,
                dimension,
                states,
            } if line.text == var => {
                let d = crate::core::position(names.dims.iter().map(|d| &d.name), &dimension.text);
                TagExpr::Is(
                    d,
                    states
                        .iter()
                        .map(|s| Names::state(names.dims, d, &s.text))
                        .collect(),
                )
            }
            Expr::LineIs {
                line,
                dimension,
                states,
            } if child.is_some_and(|(c, _)| c == line.text) => {
                let l = child.map_or(0, |(_, l)| l);
                let dims: &[Dimension] = &names.lists[l].dims;
                let d = crate::core::position(dims.iter().map(|d| &d.name), &dimension.text);
                TagExpr::Line(
                    d,
                    states
                        .iter()
                        .map(|s| Names::state(dims, d, &s.text))
                        .collect(),
                )
            }
            // `line.parcels |> all(..)` on the target's own list: exact here
            // (SPEC.md §7.14.10).
            Expr::Quant {
                owner: Some(owner),
                quantifier,
                list,
                dimension,
                states,
            } if owner.text == var && child.is_none() => {
                match names.lists.iter().position(|l| l.name == list.text) {
                    Some(l) => {
                        let dims = &names.lists[l].dims;
                        let d =
                            crate::core::position(dims.iter().map(|d| &d.name), &dimension.text);
                        let s: Vec<usize> = states
                            .iter()
                            .map(|s| Names::state(dims, d, &s.text))
                            .collect();
                        match quantifier {
                            Quantifier::All => TagExpr::All(l, d, s),
                            Quantifier::Any => TagExpr::Any(l, d, s),
                            Quantifier::No => TagExpr::Not(Box::new(TagExpr::Any(l, d, s))),
                        }
                    }
                    None => TagExpr::Lit(unknowns.next()),
                }
            }
            // On the lists of an entity of the target's own list, in a loop
            // over it: one value per entity, as on an aggregate (§7.14.10).
            Expr::Quant {
                owner: Some(owner),
                quantifier,
                list,
                dimension,
                states,
            } if child.is_some_and(|(c, _)| c == owner.text) => {
                let l = child.map_or(0, |(_, l)| l);
                let sub = &names.lists[l].lists;
                match sub.iter().position(|(n, _)| *n == list.text) {
                    Some(k) => {
                        let dims = &sub[k].1;
                        let d =
                            crate::core::position(dims.iter().map(|d| &d.name), &dimension.text);
                        let s: Vec<usize> = states
                            .iter()
                            .map(|s| Names::state(dims, d, &s.text))
                            .collect();
                        match quantifier {
                            Quantifier::All => TagExpr::Sub(true, k, d, s),
                            Quantifier::Any => TagExpr::Sub(false, k, d, s),
                            Quantifier::No => TagExpr::Not(Box::new(TagExpr::Sub(false, k, d, s))),
                        }
                    }
                    None => TagExpr::Lit(unknowns.next()),
                }
            }
            Expr::Literal(b) => TagExpr::Lit(*b),
            Expr::Not(a) => TagExpr::Not(go(a)),
            Expr::And(a, b) => {
                let a = go(a);
                TagExpr::And(a, go(b))
            }
            Expr::Or(a, b) => {
                let a = go(a);
                TagExpr::Or(a, go(b))
            }
            Expr::Implies(a, b) => {
                let a = go(a);
                TagExpr::Or(Box::new(TagExpr::Not(a)), go(b))
            }
            // The aggregate's states, its lists, another entity.
            _ => TagExpr::Lit(unknowns.next()),
        }
    }
}

/// The values given to the atoms a level cannot read, in the order the
/// conversion meets them.
struct Unknowns {
    mask: usize,
    n: usize,
    seen: usize,
}

impl Unknowns {
    fn counting() -> Self {
        Unknowns {
            mask: 0,
            n: 0,
            seen: 0,
        }
    }

    fn with(mask: usize, n: usize) -> Self {
        Unknowns { mask, n, seen: 0 }
    }

    /// The next atom's value.
    fn next(&mut self) -> bool {
        let k = self.seen;
        self.seen += 1;
        k < self.n && self.mask >> k & 1 == 1
    }
}

/// A condition on data in a loop over a target's own list, before
/// `core::elaborate` names it as the run form does (SPEC.md §7.56): a
/// `Data` atom of no list, numbered by where the condition is written.
pub(crate) fn nested_condition(at: entia_diagnostics::Position) -> TagExpr {
    TagExpr::Data(usize::MAX, ((at.line as usize) << 20) | at.column as usize)
}
