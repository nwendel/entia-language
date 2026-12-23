//! Differential test of running commands (PLAN.md W1b): random programs
//! with values, entities, owned lists, moves with supplied and carried
//! fields, field and list edits, changes by key, `for each`, `if`, `requires`,
//! private actions and deletions, each with random commands, are run
//! on WebAssembly (`entia run`) and, when `ENTIA_REF` names the Lean
//! reference program (`proofs/.lake/build/bin/entia-ref`), by the Lean
//! executor (`entia --audit --executor`); results (with the trace) and exit
//! codes must be identical, and the executor's audit must find every
//! aggregate of the run inside the checker's state graph (the open proof
//! obligations of `proofs/Entia/Core/Tags.lean`, tested here). `scripts/check.sh` sets `ENTIA_REF`. Without it, only
//! the WebAssembly run is checked for a well-formed result.
//!
//! `ENTIA_RUN_PROGRAMS` sets the number of programs (default 25, four
//! commands each, a failed command run again up to three times without
//! the member that failed and what reads what it made). Every member is
//! one call: an entity a call is given is made in a `let` before it.

use std::collections::BTreeSet;
mod common;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

/// xorshift64*: deterministic, dependency-free.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[self.below(from.len())]
    }

    /// A nonempty random subset of `0..n`.
    fn subset(&mut self, n: usize) -> Vec<usize> {
        if self.chance(50) {
            return (0..n).collect();
        }
        let mut out: Vec<usize> = (0..n).filter(|_| self.chance(60)).collect();
        if out.is_empty() {
            out.push(self.below(n));
        }
        out
    }
}

/// A dimension: per state, whether it carries the field `why: String`.
#[derive(Clone)]
struct Dim {
    name: String,
    states: Vec<(String, bool)>,
}

#[derive(Clone, Copy, PartialEq)]
enum Key {
    Text,
    Int,
    Date,
}

struct Shape {
    dims: Vec<Dim>,
    entity_dims: Vec<Dim>,
    key: Key,
    lists: Vec<&'static str>,
}

/// What a body may still change along the current branch path (SPEC.md
/// §7.12.3, §7.14.3).
#[derive(Clone, Default)]
struct Used {
    dims: BTreeSet<usize>,
    fields: BTreeSet<&'static str>,
    /// Lists changed as a whole (append, remove, for each).
    lists: BTreeSet<usize>,
    /// Per list changed by key: the entity dimensions and fields changed.
    keyed: Vec<(usize, BTreeSet<usize>, BTreeSet<&'static str>)>,
    /// Dimensions any branch moves: a `when` must not mention them.
    moved: BTreeSet<usize>,
}

impl Used {
    fn merge(&mut self, other: &Used) {
        self.dims.extend(&other.dims);
        self.fields.extend(&other.fields);
        self.lists.extend(&other.lists);
        // After an `if`, a list a branch changed by key is closed too.
        self.lists.extend(other.keyed.iter().map(|k| k.0));
        self.moved.extend(&other.moved);
    }

    fn list_free(&self, l: usize) -> bool {
        !self.lists.contains(&l) && self.keyed.iter().all(|k| k.0 != l)
    }
}

const PARAMS: &str = "s: String, n: Int, d: Decimal, m: Money, line: Line, o: Option<Int>";

struct Gen<'g> {
    rng: &'g mut Rng,
    shape: &'g Shape,
}

/// A dimension; `all_start`: every state is a `start` state, else only the
/// first (an entity's, SPEC.md §7.1).
/// The field of a dimension in its owner, and the state declaration it
/// names (its own file).
fn dim_decl(owner: &str, d: &Dim, all_start: bool) -> (String, String) {
    let mut chars = d.name.chars();
    let state = match chars.next() {
        Some(c) => format!("{owner}{}{}", c.to_uppercase(), chars.as_str()),
        None => owner.to_string(),
    };
    let mut out = format!("state {state} {{\n");
    for (k, (name, why)) in d.states.iter().enumerate() {
        let fields = if *why { " why: String " } else { "" };
        let start = if all_start || k == 0 { "start " } else { "" };
        let _ = writeln!(out, "    {start}{name} {{{fields}}}");
    }
    // Every state may become every state: the generated actions move
    // freely (SPEC.md §7.1.1).
    let names: Vec<&str> = d.states.iter().map(|(n, _)| n.as_str()).collect();
    out.push_str("\n    transitions {\n");
    for to in &names {
        let _ = writeln!(out, "        {} to {to}", names.join(" or "));
    }
    out.push_str("    }\n}\n");
    (format!("    {}: {state}\n", d.name), out)
}

fn states(d: &Dim, of: &[usize]) -> String {
    let names: Vec<&str> = of.iter().map(|s| d.states[*s].0.as_str()).collect();
    names.join(" or ")
}

impl Gen<'_> {
    fn dims(rng: &mut Rng, prefix: &str, count: usize, max_states: usize) -> Vec<Dim> {
        (0..count)
            .map(|j| Dim {
                name: format!("{prefix}{j}"),
                states: (0..2 + rng.below(max_states - 1))
                    .map(|s| {
                        let letter = (b'A' + s as u8) as char;
                        (
                            format!("{}{j}{letter}", prefix.to_uppercase()),
                            s > 0 && rng.chance(40),
                        )
                    })
                    .collect(),
            })
            .collect()
    }

    /// `d: A | B to C { why: s }`: the target's field is supplied, or
    /// carried when every source has it (SPEC.md §7.12.3).
    fn mv(&mut self, prefix: &str, d: &Dim) -> String {
        let sources = self.rng.subset(d.states.len());
        let target = self.rng.below(d.states.len());
        let carries = sources.iter().all(|s| d.states[*s].1);
        let supply = if d.states[target].1 && !(carries && self.rng.chance(50)) {
            " { why := s }"
        } else {
            ""
        };
        format!(
            "{prefix}{}: {} to {}{supply}",
            d.name,
            states(d, &sources),
            d.states[target].0
        )
    }

    fn cond(&mut self, depth: usize, entity: bool) -> String {
        let shape = self.shape;
        match self.rng.below(if depth == 0 { 3 } else { 6 }) {
            0 if !shape.dims.is_empty() => {
                let d = &shape.dims[self.rng.below(shape.dims.len())];
                let of = self.rng.subset(d.states.len());
                format!("{} is {}", d.name, states(d, &of))
            }
            1 if !shape.entity_dims.is_empty() => {
                let d = &shape.entity_dims[self.rng.below(shape.entity_dims.len())];
                let of = self.rng.subset(d.states.len());
                let list = shape.lists[self.rng.below(shape.lists.len())];
                let test = format!("lambda y => y.{} is {}", d.name, states(d, &of));
                match self.rng.pick(&["all", "any", "no"]) {
                    "no" => format!("not ({list} |> any({test}))"),
                    quantifier => format!("{list} |> {quantifier}({test})"),
                }
            }
            2 if entity && !shape.entity_dims.is_empty() => {
                let d = &shape.entity_dims[self.rng.below(shape.entity_dims.len())];
                let of = self.rng.subset(d.states.len());
                format!("x.{} is {}", d.name, states(d, &of))
            }
            3 => format!("not ({})", self.cond(depth - 1, entity)),
            // The left operand is an atom: a condition that starts with `(`
            // after `if` would read as a call (SPEC.md §3).
            4 => format!(
                "{} and ({})",
                self.cond(0, entity),
                self.cond(depth - 1, entity)
            ),
            5 => format!(
                "{} or ({})",
                self.cond(0, entity),
                self.cond(depth - 1, entity)
            ),
            _ if !shape.dims.is_empty() => {
                let d = &shape.dims[0];
                format!("{} is {}", d.name, d.states[0].0)
            }
            _ => format!("{} |> all(lambda y => y.qty is Nothing)", shape.lists[0]),
        }
    }

    /// The members of a `for each` body: `dims` and `fields` are what the
    /// branch path has changed of the entity.
    fn each_body(
        &mut self,
        dims: &mut BTreeSet<usize>,
        fields: &mut BTreeSet<&'static str>,
        depth: usize,
        indent: &str,
    ) -> String {
        let shape = self.shape;
        let mut out = String::new();
        for _ in 0..self.rng.below(4) {
            match self.rng.below(6) {
                0 | 1 if !shape.entity_dims.is_empty() => {
                    let d = self.rng.below(shape.entity_dims.len());
                    if dims.insert(d) {
                        let mv = self.mv("x.", &shape.entity_dims[d]);
                        let _ = writeln!(out, "{indent}{mv}");
                    }
                }
                2 => {
                    let (field, value) = self.entity_edit();
                    if fields.insert(field) {
                        let _ = writeln!(out, "{indent}x.{field} := {value}");
                    }
                }
                3 | 4 if depth > 0 => {
                    let inner = format!("{indent}    ");
                    let _ = writeln!(out, "{indent}if {} {{", self.cond(1, true));
                    let (mut d1, mut f1) = (dims.clone(), fields.clone());
                    out.push_str(&self.each_body(&mut d1, &mut f1, depth - 1, &inner));
                    let (mut d2, mut f2) = (dims.clone(), fields.clone());
                    if self.rng.chance(60) {
                        let _ = writeln!(out, "{indent}}} else {{");
                        out.push_str(&self.each_body(&mut d2, &mut f2, depth - 1, &inner));
                    }
                    let _ = writeln!(out, "{indent}}}");
                    dims.extend(d1.iter().chain(&d2));
                    fields.extend(f1.iter().chain(&f2));
                }
                _ => {}
            }
        }
        out
    }

    fn entity_edit(&mut self) -> (&'static str, &'static str) {
        match self.rng.below(4) {
            0 => ("qty", "n"),
            1 => ("note", "s"),
            2 => ("price", "d"),
            _ => ("limit", if self.rng.chance(50) { "n" } else { "o" }),
        }
    }

    fn body(&mut self, used: &mut Used, depth: usize, indent: &str, helpers: &[Helper]) -> String {
        let shape = self.shape;
        let mut out = String::new();
        for _ in 0..1 + self.rng.below(4) {
            match self.rng.below(12) {
                0 | 1 if !shape.dims.is_empty() => {
                    let d = self.rng.below(shape.dims.len());
                    if used.dims.insert(d) {
                        used.moved.insert(d);
                        let mv = self.mv("", &shape.dims[d]);
                        let _ = writeln!(out, "{indent}{mv}");
                    }
                }
                2 => {
                    let (field, value) = match self.rng.below(5) {
                        0 => ("title", "s"),
                        1 => ("total", "d"),
                        2 => ("limit", "n"),
                        3 => ("limit", "o"),
                        _ => ("price", "m"),
                    };
                    if used.fields.insert(field) {
                        let _ = writeln!(out, "{indent}{field} := {value}");
                    }
                }
                3 => {
                    let (field, value) = if self.rng.chance(50) {
                        ("tags", "s")
                    } else {
                        ("amounts", "d")
                    };
                    let operation = self.rng.pick(&["append", "remove"]);
                    if used.fields.insert(field) {
                        let _ = writeln!(out, "{indent}{field}.{operation}({value})");
                    }
                }
                4 | 5 => {
                    // One entity by key: several members with the same key.
                    let l = self.rng.below(shape.lists.len());
                    if !used.lists.contains(&l) {
                        let list = shape.lists[l];
                        if used.keyed.iter().all(|k| k.0 != l) {
                            used.keyed.push((l, BTreeSet::new(), BTreeSet::new()));
                        }
                        for _ in 0..1 + self.rng.below(3) {
                            let at = used.keyed.iter().position(|k| k.0 == l).expect("added");
                            if self.rng.chance(60) && !shape.entity_dims.is_empty() {
                                let d = self.rng.below(shape.entity_dims.len());
                                if used.keyed[at].1.insert(d) {
                                    let mv = self.mv(&format!("{list}[k]."), &shape.entity_dims[d]);
                                    let _ = writeln!(out, "{indent}{mv}");
                                }
                            } else {
                                let (field, value) = self.entity_edit();
                                if used.keyed[at].2.insert(field) {
                                    let _ = writeln!(out, "{indent}{list}[k].{field} := {value}");
                                }
                            }
                        }
                    }
                }
                6 => {
                    let l = self.rng.below(shape.lists.len());
                    if used.list_free(l) {
                        used.lists.insert(l);
                        let list = shape.lists[l];
                        if self.rng.chance(50) {
                            let _ = writeln!(out, "{indent}{list}.append(line)");
                        } else {
                            // Through a deletion (SPEC.md §7.25.2): `dropIf`
                            // has a `requires` on the entity's states.
                            let deletion = if !shape.entity_dims.is_empty() && self.rng.chance(60) {
                                "dropIf"
                            } else {
                                "drop"
                            };
                            let _ = writeln!(out, "{indent}{list}[k].{deletion}()");
                        }
                    }
                }
                7 | 8 => {
                    let l = self.rng.below(shape.lists.len());
                    if used.list_free(l) {
                        used.lists.insert(l);
                        let filter = if self.rng.chance(30) {
                            format!(" where {}", self.cond(1, true))
                        } else {
                            String::new()
                        };
                        let _ =
                            writeln!(out, "{indent}for each x in {}{filter} {{", shape.lists[l]);
                        let inner = format!("{indent}    ");
                        out.push_str(&self.each_body(
                            &mut BTreeSet::new(),
                            &mut BTreeSet::new(),
                            2,
                            &inner,
                        ));
                        let _ = writeln!(out, "{indent}}}");
                    }
                }
                9 | 10 if depth > 0 => {
                    let inner = format!("{indent}    ");
                    let mut branches = Vec::new();
                    let _ = writeln!(out, "{indent}if {} {{", self.cond(2, false));
                    let mut branch = used.clone();
                    out.push_str(&self.body(&mut branch, depth - 1, &inner, &[]));
                    branches.push(branch);
                    if self.rng.chance(30) {
                        let _ = writeln!(out, "{indent}}} else if {} {{", self.cond(1, false));
                        let mut branch = used.clone();
                        out.push_str(&self.body(&mut branch, depth - 1, &inner, &[]));
                        branches.push(branch);
                    }
                    if self.rng.chance(60) {
                        let _ = writeln!(out, "{indent}}} else {{");
                        let mut branch = used.clone();
                        out.push_str(&self.body(&mut branch, depth - 1, &inner, &[]));
                        branches.push(branch);
                    }
                    let _ = writeln!(out, "{indent}}}");
                    for branch in &branches {
                        used.merge(branch);
                    }
                }
                11 if !helpers.is_empty() => {
                    // A call is pasted in: it must not change what is changed.
                    let h = &helpers[self.rng.below(helpers.len())];
                    let clash = h.used.dims.iter().any(|d| used.dims.contains(d))
                        || h.used.fields.iter().any(|f| used.fields.contains(f))
                        || h.used
                            .lists
                            .iter()
                            .chain(h.used.keyed.iter().map(|k| &k.0))
                            .any(|l| !used.list_free(*l));
                    if !clash {
                        used.merge(&h.used);
                        let _ = writeln!(out, "{indent}{}(s, n, d, m, line, o, k)", h.name);
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// A `requires` block whose rule mentions no dimension the expansion
    /// moves (`E0207`), with the blank line after it; empty for none.
    fn guard(&mut self, used: &Used) -> String {
        let shape = self.shape;
        let free: Vec<usize> = (0..shape.dims.len())
            .filter(|d| !used.moved.contains(d))
            .collect();
        if free.is_empty() || !self.rng.chance(30) {
            return String::new();
        }
        let d = &shape.dims[free[self.rng.below(free.len())]];
        let of = self.rng.subset(d.states.len());
        format!(
            "    requires {{\n        allowed: {} is {}\n    }}\n\n",
            d.name,
            states(d, &of)
        )
    }
}

struct Helper {
    name: String,
    used: Used,
}

fn key_type(key: Key) -> &'static str {
    match key {
        Key::Text => "String",
        Key::Int => "Int",
        Key::Date => "Date",
    }
}

fn key_literal(rng: &mut Rng, key: Key, k: usize) -> String {
    match key {
        Key::Text => format!("\"L{k}\""),
        // `1_3` and `13` are the same key.
        Key::Int if rng.chance(30) => format!("1_{k}"),
        Key::Int => format!("1{k}"),
        Key::Date => format!("\"2026-12-0{}\"", k + 1),
    }
}

const DECIMALS: [&str; 9] = [
    "1.5", "1.50", "2", "2.0", "0.10", "0.1", "1_000", "1000.0", "0",
];
const TEXTS: [&str; 6] = [
    "\"a\"",
    "\"b\"",
    "\"\"",
    "\"q \\\" \\\\ \\n \\t é ✓\"",
    "\"L1\"",
    "\"2\"",
];
const INTS: [&str; 5] = ["0", "1", "2", "1_000", "9223372036854775807"];

fn money(rng: &mut Rng) -> String {
    format!(
        "Money {{ amount := {}, currency := {} }}",
        rng.pick(&DECIMALS),
        rng.pick(&["\"EUR\"", "\"SEK\""])
    )
}

fn option_int(rng: &mut Rng) -> &'static str {
    if rng.chance(40) {
        "none"
    } else {
        rng.pick(&INTS)
    }
}

fn line(rng: &mut Rng, key: Key, k: usize) -> String {
    let note = if rng.chance(50) {
        "none"
    } else {
        rng.pick(&TEXTS)
    };
    // An entity is made by a constructor (SPEC.md §7.25.1); `noted` takes
    // the note as a `String` for the `Option<String>` field.
    let constructor = if note != "none" && rng.chance(50) {
        "noted"
    } else {
        "make"
    };
    format!(
        "Line.{constructor}({}, {}, {note}, {}, {})",
        key_literal(rng, key, k),
        rng.pick(&INTS),
        rng.pick(&DECIMALS),
        option_int(rng)
    )
}

/// A line made in a `let` of its own before the member that uses it (a
/// constructor is called as the whole value of a `let`, SPEC.md §7.16.2):
/// the name of the let.
fn line_let(members: &mut Vec<String>, made: &mut usize, call: String) -> String {
    let name = format!("line{made}");
    *made += 1;
    members.push(format!("let {name} := {call}"));
    name
}

fn lines(rng: &mut Rng, key: Key, members: &mut Vec<String>, made: &mut usize) -> String {
    let n = [0, 1, 2, 3, 3, 3][rng.below(6)];
    let items: Vec<String> = (0..n)
        .map(|k| {
            let call = line(rng, key, k);
            line_let(members, made, call)
        })
        .collect();
    format!("[{}]", items.join(", "))
}

/// The members without the one at `at` and without every later one that
/// reads a let that is then gone.
fn without(members: &[String], at: usize) -> Vec<String> {
    let reads = |member: &str, name: &str| {
        member
            .split(|c: char| !c.is_alphanumeric())
            .any(|word| word == name)
    };
    let mut gone: Vec<String> = Vec::new();
    let mut kept = Vec::new();
    for (k, member) in members.iter().enumerate() {
        let bound = member
            .strip_prefix("let ")
            .and_then(|rest| rest.split(' ').next())
            .map(str::to_string);
        if k == at || gone.iter().any(|name| reads(member, name)) {
            gone.extend(bound);
            continue;
        }
        kept.push(member.clone());
    }
    kept
}

fn list_of(rng: &mut Rng, from: &[&str]) -> String {
    let items: Vec<&str> = (0..rng.below(4)).map(|_| rng.pick(from)).collect();
    format!("[{}]", items.join(", "))
}

/// Writes a command: its members one per line.
fn write_command(dir: &Path, name: &str, members: &[String]) {
    let mut text = format!("command {name}() {{\n");
    for member in members {
        let _ = writeln!(text, "    {member}");
    }
    text.push_str("}\n");
    std::fs::write(dir.join(format!("{name}.command.entia")), text).expect("writes");
}

/// Writes a random program into `dir` and returns its commands: the name
/// and the members.
fn program(rng: &mut Rng, dir: &Path) -> Vec<(String, Vec<String>)> {
    let two_lists = rng.chance(30);
    let entity_dims = match (two_lists, rng.below(4)) {
        (_, 0) => Vec::new(),
        (true, _) => Gen::dims(rng, "e", 1, 2),
        (false, 1) => Gen::dims(rng, "e", 2, 2),
        (false, _) => Gen::dims(rng, "e", 1, 3),
    };
    let dim_count = 1 + rng.below(3);
    let shape = Shape {
        dims: Gen::dims(rng, "p", dim_count, 3),
        entity_dims,
        key: [Key::Text, Key::Int, Key::Date][rng.below(3)],
        lists: if two_lists {
            vec!["lines", "extra"]
        } else {
            vec!["lines"]
        },
    };
    let write = |name: &str, text: String| {
        let file = entia_syntax::file_name_for(&text).unwrap_or(format!("{name}.entia"));
        std::fs::write(dir.join(file), text).expect("writes");
    };
    write(
        "Money",
        "value Money {\n    amount: Decimal\n    currency: String\n}\n".to_string(),
    );
    let key = key_type(shape.key);
    let mut entity = format!(
        "entity Line {{\n    identity id: {key}\n    qty: Int\n    note: Option<String>\n    price: Decimal\n    limit: Option<Int>\n"
    );
    for d in &shape.entity_dims {
        // Every state of an entity may be a start state (SPEC.md §7.1).
        let (field, state) = dim_decl("Line", d, true);
        entity.push_str(&field);
        write("state", state);
    }
    entity.push_str("}\n");
    write("Line", entity);
    // `make` starts an entity in the first state of every dimension;
    // `noted` in a start state picked per program, whose field it supplies
    // from the note (SPEC.md §7.25.1).
    let first: String = shape
        .entity_dims
        .iter()
        .map(|d| format!("        {}: {}\n", d.name, d.states[0].0))
        .collect();
    let picked: String = shape
        .entity_dims
        .iter()
        .map(|d| {
            let (name, why) = &d.states[rng.below(d.states.len())];
            if *why {
                format!(
                    "        {}: {name} {{\n            why := note\n        }}\n",
                    d.name
                )
            } else {
                format!("        {}: {name}\n", d.name)
            }
        })
        .collect();
    for (name, note, starts) in [
        ("make", "Option<String>", &first),
        ("noted", "String", &picked),
    ] {
        write(
            &format!("Line.{name}"),
            format!(
                "constructor Line.{name}(id: Identity<Line>, qty: Int, note: {note}, price: Decimal, limit: Option<Int>) {{\n    return Line {{\n        id := id\n        qty := qty\n        note := note\n        price := price\n        limit := limit\n{starts}    }}\n}}\n"
            ),
        );
    }
    write("Line.drop", "deletion Line.drop() {\n}\n".to_string());
    if !shape.entity_dims.is_empty() {
        let d = &shape.entity_dims[rng.below(shape.entity_dims.len())];
        let of = rng.subset(d.states.len());
        write(
            "Line.dropIf",
            format!(
                "deletion Line.dropIf() {{\n    requires {{\n        allowed: {} is {}\n    }}\n}}\n",
                d.name,
                states(d, &of)
            ),
        );
    }
    let mut aggregate = "aggregate Agg {\n    identity ref: String\n    title: String\n    total: Decimal\n    limit: Option<Int>\n    tags: List<String>\n    amounts: List<Decimal>\n    price: Money\n    friend: Option<Identity<Agg>>\n".to_string();
    for list in &shape.lists {
        let _ = writeln!(aggregate, "    {list}: List<Line>");
    }
    for d in &shape.dims {
        let (field, state) = dim_decl("Agg", d, true);
        aggregate.push_str(&field);
        write("state", state);
    }
    aggregate.push_str("}\n");
    write("Agg", aggregate);

    // The constructor names every start state: the first, or sometimes
    // another.
    let mut create = "constructor Agg.create(ref: Identity<Agg>, title: String, total: Decimal, limit: Option<Int>, tags: List<String>, amounts: List<Decimal>, price: Money, friend: Option<Identity<Agg>>".to_string();
    for list in &shape.lists {
        let _ = write!(create, ", {list}: List<Line>");
    }
    create.push_str(") {\n    return Agg {\n        ref := ref\n        title := title\n        total := total\n        limit := limit\n        tags := tags\n        amounts := amounts\n        price := price\n        friend := friend\n");
    for list in &shape.lists {
        let _ = writeln!(create, "        {list} := {list}");
    }
    for d in &shape.dims {
        let pick = if rng.chance(40) {
            rng.below(d.states.len())
        } else {
            0
        };
        let (state, why) = &d.states[pick];
        let supply = if *why { " { why := title }" } else { "" };
        let _ = writeln!(create, "        {}: {state}{supply}", d.name);
    }
    create.push_str("    }\n}\n");
    write("Agg.create", create);

    let mut g = Gen { rng, shape: &shape };
    let mut helpers = Vec::new();
    for h in 0..g.rng.below(3) {
        let name = format!("helper{h}");
        let mut used = Used::default();
        let body = g.body(&mut used, 1, "    ", &[]);
        let guard = g.guard(&used);
        write(
            &format!("Agg.{name}"),
            format!("private action Agg.{name}({PARAMS}, k: Identity<Line>) {{\n{guard}{body}}}\n"),
        );
        helpers.push(Helper { name, used });
    }
    let action_count = 3 + g.rng.below(5);
    for a in 0..action_count {
        let mut used = Used::default();
        let body = g.body(&mut used, 2, "    ", &helpers);
        let guard = g.guard(&used);
        write(
            &format!("Agg.act{a}"),
            format!("action Agg.act{a}({PARAMS}, k: Identity<Line>) {{\n{guard}{body}}}\n"),
        );
    }
    let wipe_guard = g.guard(&Used::default());
    let wipe = if wipe_guard.is_empty() {
        "deletion Agg.wipe() {\n}\n".to_string()
    } else {
        format!("deletion Agg.wipe() {{\n{}\n}}\n", wipe_guard.trim_end())
    };
    write("Agg.wipe", wipe);

    let rng = g.rng;
    let mut names = Vec::new();
    for c in 0..4 {
        let name = format!("run{c}");
        let mut members = Vec::new();
        let lets = 1 + rng.below(2);
        let mut live = Vec::new();
        let mut made = 0;
        for l in 0..lets {
            let friend = if l > 0 && rng.chance(60) {
                "\"a0\""
            } else {
                "none"
            };
            let mut text = String::new();
            let _ = write!(
                text,
                "let a{l} := Agg.create(\"a{l}\", {}, {}, {}, {}, {}, {}, {friend}",
                rng.pick(&TEXTS),
                rng.pick(&DECIMALS),
                option_int(rng),
                list_of(rng, &TEXTS),
                list_of(rng, &DECIMALS),
                money(rng),
            );
            for _ in &shape.lists {
                let given = lines(rng, shape.key, &mut members, &mut made);
                let _ = write!(text, ", {given}");
            }
            text.push(')');
            members.push(text);
            live.push(l);
        }
        for _ in 0..3 + rng.below(9) {
            if live.is_empty() {
                break;
            }
            let at = rng.below(live.len());
            let target = live[at];
            if rng.chance(4) {
                members.push(format!("a{target}.wipe()"));
                live.remove(at);
                continue;
            }
            let k = [0, 1, 2, 2, 1, 3][rng.below(6)];
            let fresh = [3, 4, 5, 6, 0][rng.below(5)];
            let call = line(rng, shape.key, fresh);
            let given = line_let(&mut members, &mut made, call);
            members.push(format!(
                "a{target}.act{}({}, {}, {}, {}, {}, {}, {})",
                rng.below(action_count),
                rng.pick(&TEXTS),
                rng.pick(&INTS),
                rng.pick(&DECIMALS),
                money(rng),
                given,
                option_int(rng),
                key_literal(rng, shape.key, k),
            ));
        }
        write_command(dir, &name, &members);
        names.push((name, members));
    }
    names
}

fn entia(args: &[&str]) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(args)
        .output()
        .expect("runs");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("entia-run-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("scratch dir");
    dir
}

#[test]
fn webassembly_and_reference_executor_agree() {
    let programs: usize = std::env::var("ENTIA_RUN_PROGRAMS")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(25);
    let reference = std::env::var("ENTIA_REF").ok();
    if reference.is_none() {
        eprintln!("ENTIA_REF not set: skipping the comparison with the Lean executor");
    }
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get());
    // The programs are generated one after another from one random stream,
    // and checked a few at a time; the first `programs` that are accepted,
    // in the order they were generated, are run.
    // A program: its seed, its folder and its commands with their members.
    type Generated = (usize, PathBuf, Vec<(String, Vec<String>)>);
    let mut chosen: Vec<Generated> = Vec::new();
    let mut seed = 0;
    while chosen.len() < programs {
        let mut batch = Vec::new();
        for _ in 0..jobs {
            seed += 1;
            let dir = scratch(&seed.to_string());
            let commands = program(&mut rng, &dir);
            batch.push((seed, dir, commands));
        }
        let accepted = common::in_parallel(&batch, |(_, dir, _)| {
            let path = dir.to_str().expect("utf-8 path");
            // The standard library, and the imports the files need (SPEC.md §1.5).
            assert_eq!(entia(&["library", "add", "standard", path]).0, 0);
            common::add_imports(dir);
            let (code, out, _) = entia(&["check", path]);
            if code != 0 {
                // The generator does not track every rule; a rejected program is skipped.
                assert_eq!(code, 1, "{out}");
                if std::env::var("ENTIA_RUN_DEBUG").is_ok() {
                    eprintln!("rejected: {out}");
                }
            }
            code == 0
        });
        for (program, accepted) in batch.into_iter().zip(accepted) {
            assert!(
                program.0 <= programs * 4 || chosen.len() >= programs,
                "too many generated programs are rejected: {} of {} accepted",
                chosen.len(),
                program.0 - 1
            );
            if accepted && chosen.len() < programs {
                chosen.push(program);
            } else {
                let _ = std::fs::remove_dir_all(&program.1);
            }
        }
    }
    let accepted = chosen.len();
    // The programs generated up to the last one run (a batch checks a few more).
    let seed = chosen.last().map_or(seed, |program| program.0);
    // Each program runs its commands in order; a few programs run at once.
    let tallies = common::in_parallel(&chosen, |(seed, dir, commands)| {
        let (seed, path) = (*seed, dir.to_str().expect("utf-8 path"));
        let (mut runs, mut ok, mut steps) = (0, 0, 0);
        let mut failures = BTreeSet::new();
        for (command, members) in commands {
            // A failed run is repeated without the member that failed, so
            // that runs get long; every run is compared.
            let mut members = members.clone();
            for _ in 0..4 {
                let (code, out, err) = entia(&["run", path, command, "--trace", "--compact"]);
                let result: serde_json::Value = serde_json::from_str(&out).unwrap_or_else(|e| {
                    panic!("program {seed} in {path}, {command}: no JSON ({e}): {out}{err}")
                });
                let failed = result["result"] == "failed";
                assert_eq!(code, i32::from(failed), "program {seed}, {command}");
                assert!(failed || result["result"] == "ok", "{out}");
                runs += 1;
                if failed {
                    let name = result["failure"]["name"].as_str().expect("a failure name");
                    failures.insert(name.to_string());
                } else {
                    ok += 1;
                    steps += members.len();
                }
                if let Some(reference) = &reference {
                    let (ref_code, ref_out, ref_err) = entia(&[
                        "--audit",
                        "--executor",
                        reference,
                        "run",
                        path,
                        command,
                        "--trace",
                        "--compact",
                    ]);
                    let expected: serde_json::Value =
                        serde_json::from_str(&ref_out).unwrap_or_else(|e| {
                            panic!("program {seed} in {path}, {command}: the reference printed no JSON ({e}): {ref_out}{ref_err}")
                        });
                    assert_eq!(
                        result, expected,
                        "program {seed} in {path}, {command}:\nWebAssembly: {out}\nLean: {ref_out}"
                    );
                    assert_eq!(code, ref_code, "program {seed}, {command}");
                }
                if !failed {
                    break;
                }
                // Every member is one call: step `n` is member `n`.
                let step = result["failure"]["step"].as_u64().expect("a step") as usize;
                members = without(&members, step - 1);
                write_command(dir, command, &members);
            }
        }
        if std::env::var("ENTIA_RUN_KEEP").is_err() {
            let _ = std::fs::remove_dir_all(dir);
        }
        (runs, ok, steps, failures)
    });
    let (mut runs, mut ok, mut steps) = (0, 0, 0);
    let mut failures = BTreeSet::new();
    for (r, o, s, f) in tallies {
        runs += r;
        ok += o;
        steps += s;
        failures.extend(f);
    }
    eprintln!(
        "{accepted} programs accepted of {seed} generated; {runs} runs, {ok} ok with {steps} members; failures seen: {failures:?}"
    );
    // The test must exercise both outcomes.
    assert!(ok > 0 && ok < runs, "{ok} of {runs} runs succeeded");
}
