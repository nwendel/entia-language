//! What a run that breaks an invariant over states does to the states
//! (SPEC.md §7.8.1): read from the model that gives the arguments of its
//! calls, so that it says what those calls do.

use super::super::*;
use super::value_of;
use crate::owners::Owner;
use crate::steps::Step;
use entia_check::core::Dimension;
use entia_check::run::FnStmt;
use entia_diagnostics::{MoveStep, PathStep};

/// An entity of a list, with what stands for its identity.
type Listed<T> = (Vec<String>, T);

/// The constants that say what is in an aggregate or an entity: the state of
/// each dimension, and per owned list how many entities it has, with the
/// first of them, each with those for its identity.
pub(super) struct Probe {
    owner: usize,
    tags: Vec<String>,
    lists: Vec<(String, Vec<Listed<Probe>>)>,
}

/// What a model says of a [`Probe`].
struct Seen {
    tags: Vec<usize>,
    /// The entities of each owned list, by their identities.
    lists: Vec<Vec<Listed<Seen>>>,
}

impl Unit<'_> {
    /// Constants for what is in `whole`, called what `name` begins with. Of
    /// a list whose items are not known one by one, the first `most`.
    pub(super) fn probe_whole(
        &mut self,
        whole: &Sym,
        name: &str,
        most: usize,
        assumed: &mut Vec<String>,
    ) -> Probe {
        let Sym::Entity {
            entity,
            fields,
            tags,
            ..
        } = whole
        else {
            unreachable!("an aggregate or an entity, not {whole:?}")
        };
        let owner = self.owner(*entity);
        let tags = (tags.iter().enumerate())
            .map(|(k, tag)| self.probe_term(&format!("{name} dim {k}"), "Int", tag, assumed))
            .collect();
        let lists = (owner.lists(self.program).into_iter())
            .map(|(field, inner)| {
                let list = fields[field].clone();
                let name = format!("{name} list {field}");
                let count = Self::count(&list);
                let count = self.probe_term(&format!("{name} count"), "Int", &count, assumed);
                let known = match &list {
                    Sym::List(items) => items.len(),
                    _ => most,
                };
                let of = (known > 0).then(|| self.by_position(&list)).flatten();
                let entity = self.owner(inner);
                let element = Ty::EntityRef(entity.name.to_string());
                let items = (0..of.map_or(0, |_| known))
                    .map(|k| {
                        let of = of.expect("it has items");
                        let item = self.item_at(of, &element, &k.to_string());
                        let name = format!("{name} item {k}");
                        let Sym::Entity { fields, .. } = &item else {
                            unreachable!("an entity, not {item:?}")
                        };
                        let mut key = Vec::new();
                        self.probe_leaves(&fields[entity.key], &name, assumed, &mut key);
                        (key, self.probe_whole(&item, &name, most, assumed))
                    })
                    .collect();
                (count, items)
            })
            .collect();
        Probe {
            owner: *entity,
            tags,
            lists,
        }
    }

    fn probe_term(
        &mut self,
        name: &str,
        sort: &'static str,
        term: &str,
        assumed: &mut Vec<String>,
    ) -> String {
        let constant = self.constant(name, sort, None);
        assumed.push(format!("(= {constant} {term})"));
        constant
    }

    /// Constants for the parts of an identity.
    fn probe_leaves(
        &mut self,
        sym: &Sym,
        name: &str,
        assumed: &mut Vec<String>,
        out: &mut Vec<String>,
    ) {
        let (sort, term) = match sym {
            Sym::Record(_, fields) => {
                for (k, field) in fields.iter().enumerate() {
                    self.probe_leaves(field, &format!("{name} {k}"), assumed, out);
                }
                return;
            }
            Sym::Bool(t) => ("Bool", t),
            Sym::Dec(t) => ("Real", t),
            Sym::Int(t) | Sym::Text(t) => ("Int", t),
            other => unreachable!("a part of an identity, not {other:?}"),
        };
        out.push(self.probe_term(&format!("{name} key"), sort, term, assumed));
    }
}

/// What `model` says of `probe`; `None` where it leaves something out.
fn seen(probe: &Probe, model: &str) -> Option<Seen> {
    let number = |c: &String| value_of(model, c)?.parse::<usize>().ok();
    let tags = probe.tags.iter().map(number).collect::<Option<_>>()?;
    let lists = (probe.lists.iter())
        .map(|(count, items)| {
            let there = items.get(..number(count)?)?.iter();
            there
                .map(|(key, item)| {
                    let key = key.iter().map(|c| value_of(model, c));
                    Some((key.collect::<Option<_>>()?, seen(item, model)?))
                })
                .collect::<Option<_>>()
        })
        .collect::<Option<_>>()?;
    Some(Seen { tags, lists })
}

fn dims_text(dims: &[Dimension], tags: &[usize], joined: &str) -> String {
    let texts: Vec<String> = (dims.iter().zip(tags))
        .map(|(d, s)| format!("{} is {}", d.name, d.states[*s].name))
        .collect();
    texts.join(joined)
}

/// What a state is, as text (SPEC.md §7.8.1): each dimension, and per owned
/// list how many entities are in each combination of states.
fn state_text(program: &Proving<'_>, owner: usize, seen: &Seen) -> String {
    fn lists(
        program: &Proving<'_>,
        owner: usize,
        name: &str,
        all: &[&Seen],
        out: &mut Vec<String>,
    ) {
        let of = Owner::of(program, owner);
        for (l, (field, entity)) in of.lists(program).into_iter().enumerate() {
            let name = format!("{name}{}", of.fields[field].name);
            let dims = Owner::of(program, entity).dims;
            let there: Vec<&Seen> = (all.iter())
                .flat_map(|seen| seen.lists[l].iter().map(|(_, one)| one))
                .collect();
            let mut kinds: BTreeMap<&[usize], usize> = BTreeMap::new();
            for one in &there {
                *kinds.entry(&one.tags).or_default() += 1;
            }
            let counts: Vec<String> = (kinds.into_iter())
                .map(|(tags, many)| {
                    let text = dims_text(dims, tags, " and ");
                    format!("{text} ×{many}").trim_start().to_string()
                })
                .collect();
            out.push(match counts.is_empty() {
                true => format!("{name}: none"),
                false => format!("{name}: {}", counts.join(", ")),
            });
            lists(program, entity, &format!("{name}."), &there, out);
        }
    }
    let of = Owner::of(program, owner);
    let mut shown = Vec::new();
    if !of.dims.is_empty() {
        shown.push(dims_text(of.dims, &seen.tags, ", "));
    }
    lists(program, owner, "", &[seen], &mut shown);
    match shown.is_empty() {
        true => "the initial state".to_string(),
        false => shown.join(", "),
    }
}

/// The actions through which `step` moves an `entity` to state `to`
/// of dimension `dim`, where every such move is made through the same.
fn via(step: &Step<'_>, entity: &str, dim: usize, to: usize) -> Vec<String> {
    fn moves<'f>(
        function: &'f Function,
        e: &Expr,
        around: &'f [String],
        what: (&str, usize, usize),
        out: &mut Vec<&'f [String]>,
    ) {
        let mut around = around;
        if let Expr::At { site, .. } = e
            && !function.via(*site).is_empty()
        {
            around = function.via(*site);
        }
        if let Expr::EntityMove {
            entity,
            dim,
            target,
            ..
        } = e
            && (&entity[..], *dim, *target) == what
        {
            out.push(around);
        }
        for e in e.children() {
            moves(function, e, around, what, out);
        }
    }
    fn block<'f>(
        function: &'f Function,
        body: &[FnStmt],
        what: (&str, usize, usize),
        out: &mut Vec<&'f [String]>,
    ) {
        for s in body {
            for e in s.exprs() {
                moves(function, e, &[], what, out);
            }
            for inner in s.blocks() {
                block(function, inner, what, out);
            }
        }
    }
    let mut all = Vec::new();
    let function = step.function;
    block(function, &function.body, (entity, dim, to), &mut all);
    all.dedup();
    match &all[..] {
        [one] => one.to_vec(),
        _ => Vec::new(),
    }
}

/// How the entities `was` of the list called `name` differ from `is`.
fn list_moves(
    program: &Proving<'_>,
    step: &Step<'_>,
    (name, entity): (&str, usize),
    (was, is): (&[Listed<Seen>], &[Listed<Seen>]),
    out: &mut Vec<MoveStep>,
) {
    let of = Owner::of(program, entity);
    let mut moved: Vec<((usize, usize, usize), usize)> = Vec::new();
    let mut within: Vec<(&Seen, &Seen)> = Vec::new();
    let edit = |edit: &str, tags: &[usize]| {
        let tags = Some(dims_text(of.dims, tags, " and "));
        let (from, to) = match edit {
            "append" => (None, tags),
            _ => (tags, None),
        };
        MoveStep {
            list: Some(name.to_string()),
            from,
            to,
            entities: Some("one".to_string()),
            edit: Some(edit.to_string()),
            ..MoveStep::default()
        }
    };
    for (key, before) in was {
        let Some((_, after)) = is.iter().find(|(k, _)| k == key) else {
            out.push(edit("remove", &before.tags));
            continue;
        };
        for (dim, (from, to)) in before.tags.iter().zip(&after.tags).enumerate() {
            if from != to {
                let change = (dim, *from, *to);
                match moved.iter_mut().find(|(c, _)| *c == change) {
                    Some((_, many)) => *many += 1,
                    None => moved.push((change, 1)),
                }
            }
        }
        within.push((before, after));
    }
    for ((dim, from, to), many) in moved {
        let states = &of.dims[dim].states;
        out.push(MoveStep {
            list: Some(name.to_string()),
            dimension: Some(of.dims[dim].name.clone()),
            from: Some(states[from].name.clone()),
            to: Some(states[to].name.clone()),
            entities: Some(match many {
                1 => "one".to_string(),
                _ if many == was.len() => "each".to_string(),
                _ => many.to_string(),
            }),
            via: via(step, of.name, dim, to),
            ..MoveStep::default()
        });
    }
    for (key, after) in is {
        if !was.iter().any(|(k, _)| k == key) {
            out.push(edit("append", &after.tags));
        }
    }
    for (l, (field, inner)) in of.lists(program).into_iter().enumerate() {
        let name = format!("{name}.{}", of.fields[field].name);
        for (before, after) in &within {
            let lists = (&before.lists[l][..], &after.lists[l][..]);
            list_moves(program, step, (&name, inner), lists, out);
        }
    }
}

/// What the steps of a run do, and the state it ends in: `probes` are of the
/// aggregate after each of `steps`.
pub(super) fn path(
    program: &Proving<'_>,
    steps: &[Step<'_>],
    probes: &[Probe],
    model: &str,
) -> Option<(Vec<PathStep>, String)> {
    let all: Vec<Seen> = (probes.iter().map(|p| seen(p, model))).collect::<Option<_>>()?;
    let mut out = Vec::new();
    for (k, step) in steps.iter().enumerate() {
        let of = Owner::of(program, probes[k].owner);
        let lists = of.lists(program);
        let after = &all[k];
        let mut moves = Vec::new();
        if step.create {
            for (dim, tag) in of.dims.iter().zip(&after.tags) {
                moves.push(MoveStep {
                    dimension: Some(dim.name.clone()),
                    to: Some(dim.states[*tag].name.clone()),
                    ..MoveStep::default()
                });
            }
            for ((field, _), entities) in lists.iter().zip(&after.lists) {
                let many = ["none", "one", "many"][entities.len().min(2)];
                moves.push(MoveStep {
                    list: Some(of.fields[*field].name.clone()),
                    entities: Some(many.to_string()),
                    ..MoveStep::default()
                });
            }
        } else {
            let before = &all[k - 1];
            for (dim, (from, to)) in before.tags.iter().zip(&after.tags).enumerate() {
                if from != to {
                    let states = &of.dims[dim].states;
                    moves.push(MoveStep {
                        dimension: Some(of.dims[dim].name.clone()),
                        from: Some(states[*from].name.clone()),
                        to: Some(states[*to].name.clone()),
                        via: via(step, of.name, dim, *to),
                        ..MoveStep::default()
                    });
                }
            }
            for (l, (field, entity)) in lists.iter().enumerate() {
                let name = &of.fields[*field].name;
                let lists = (&before.lists[l][..], &after.lists[l][..]);
                list_moves(program, step, (name, *entity), lists, &mut moves);
            }
        }
        // Without a constructor there is no step.
        if step.declared() {
            out.push(PathStep {
                action: format!("{}.{}", of.name, step.name()),
                moves,
            });
        }
    }
    let end = state_text(program, probes.last()?.owner, all.last()?);
    Some((out, end))
}
