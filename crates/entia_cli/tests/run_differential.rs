//! Differential test of running commands (PLAN.md W1b): random programs
//! with values, entities, owned lists, states set with given and kept
//! fields, field and list edits, changes by key, `for each`, `if`, `when`,
//! `var`, early `return`, several places at once, `requires`,
//! called actions and deletions, each with random commands, are run
//! on WebAssembly (`entia run`) and, when `ENTIA_REF` names the Lean
//! reference program (`proofs/.lake/build/bin/entia-ref`), by the Lean
//! executor (`entia --audit --executor`); results (with the trace) and exit
//! codes must be identical. No run may be in a state, or call an action, that a
//! warning says no run gets to (SPEC.md §7.9). `scripts/check.sh` sets
//! `ENTIA_REF`. Without it, only the WebAssembly run is checked.
//!
//! `ENTIA_RUN_PROGRAMS` sets the number of programs (default 12, four
//! commands each, a failed command run again up to three times without
//! the member that failed and what reads what it made). Every member is
//! one call, an entity a call is given being made in a `let` before it, or
//! an `if` that makes the command fail. Calls whose needs the build cannot
//! show are taken out before a program is run (SPEC.md §7.15.1).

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

const PARAMS: &str = "s: String, n: Int, d: Decimal, m: Money, line: Line, o: Option<Int>";

struct Gen<'g> {
    rng: &'g mut Rng,
    shape: &'g Shape,
    /// The `Int` names in scope, each with whether it is a `var`.
    ints: Vec<(String, bool)>,
    /// How many names were made: each is used once in its action.
    names: usize,
    /// How many more lines and blocks the action may get: a long one takes
    /// minutes to prove, and every run proves its program again.
    left: usize,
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

/// `not` before a condition; before a test with `is` it is `is not` (SPEC.md
/// §7.61.1).
fn opposite(cond: &str) -> String {
    match cond.split_once(" is ") {
        Some((place, states)) if is_test(place, states) => match states.strip_prefix("not ") {
            Some(states) => format!("{place} is {states}"),
            None => format!("{place} is not {states}"),
        },
        _ => format!("not ({cond})"),
    }
}

/// Whether `place is states` is one test and nothing more.
fn is_test(place: &str, states: &str) -> bool {
    let names = states.strip_prefix("not ").unwrap_or(states);
    !place.contains(' ') && names.split(" or ").all(|name| !name.contains([' ', '(']))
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

    /// The lines, at `indent`, that set the dimension `d` of `place` to one
    /// of its states: often under a test of the one before, whose field the
    /// new one is then given now and then (SPEC.md §7.12.3).
    fn set_state(&mut self, place: &str, d: &Dim, indent: &str) -> String {
        let place = format!("{place}.{}", d.name);
        let (target, field) = d.states[self.rng.below(d.states.len())].clone();
        let set = |why: &str| match field {
            true => format!("{place} := {target} {{ why := {why} }}"),
            false => format!("{place} := {target}"),
        };
        if self.rng.chance(20) {
            // Back to what it was, or to that with another field.
            self.names += 1;
            let kept = format!("kept{}", self.names);
            let back = match d.states.iter().all(|(_, field)| *field) && self.rng.chance(50) {
                true => format!("{kept} with {{ why := s }}"),
                false => kept.clone(),
            };
            return format!(
                "{indent}let {kept} := {place}\n{indent}{}\n{indent}{place} := {back}\n",
                set("s")
            );
        }
        if self.rng.chance(50) {
            return format!("{indent}{}\n", set("s"));
        }
        let before = self.rng.subset(d.states.len());
        let kept = format!("{place}.why");
        let why = match before.iter().all(|s| d.states[*s].1) && self.rng.chance(60) {
            true => &kept,
            false => "s",
        };
        format!(
            "{indent}if {place} is {} {{\n{indent}    {}\n{indent}}}\n",
            states(d, &before),
            set(why)
        )
    }

    fn cond(&mut self, depth: usize, entity: bool) -> String {
        let shape = self.shape;
        match self.rng.below(if depth == 0 { 4 } else { 7 }) {
            0 if !shape.dims.is_empty() => {
                let d = &shape.dims[self.rng.below(shape.dims.len())];
                let of = self.rng.subset(d.states.len());
                format!("self.{} is {}", d.name, states(d, &of))
            }
            1 if !shape.entity_dims.is_empty() => {
                let d = &shape.entity_dims[self.rng.below(shape.entity_dims.len())];
                let of = self.rng.subset(d.states.len());
                let list = shape.lists[self.rng.below(shape.lists.len())];
                let test = format!("lambda y => y.{} is {}", d.name, states(d, &of));
                match self.rng.pick(&["all", "any", "no"]) {
                    "no" => format!("not (self.{list} |> any({test}))"),
                    quantifier => format!("self.{list} |> {quantifier}({test})"),
                }
            }
            2 if entity && !shape.entity_dims.is_empty() => {
                let d = &shape.entity_dims[self.rng.below(shape.entity_dims.len())];
                let of = self.rng.subset(d.states.len());
                format!("x.{} is {}", d.name, states(d, &of))
            }
            // What only the run knows, when `n` is given a parameter.
            3 => format!("n > {}", self.rng.below(3)),
            4 => opposite(&self.cond(depth - 1, entity)),
            // The left operand is an atom: a condition that starts with `(`
            // after `if` would read as a call (SPEC.md §3).
            5 => format!(
                "{} and ({})",
                self.cond(0, entity),
                self.cond(depth - 1, entity)
            ),
            6 => format!(
                "{} or ({})",
                self.cond(0, entity),
                self.cond(depth - 1, entity)
            ),
            _ if !shape.dims.is_empty() => {
                let d = &shape.dims[0];
                format!("self.{} is {}", d.name, d.states[0].0)
            }
            _ => format!(
                "self.{} |> all(lambda y => y.qty is Nothing)",
                shape.lists[0]
            ),
        }
    }

    /// Whether the action may get one more line or block, which it takes.
    fn more(&mut self) -> bool {
        let more = self.left > 0;
        self.left = self.left.saturating_sub(1);
        more
    }

    /// A name for a `let`, a `var` or a loop, now and then that of a field:
    /// the field is `self.title` (SPEC.md §7.12.11).
    fn name(&mut self) -> String {
        const FIELDS: [&str; 7] = ["title", "total", "limit", "price", "size", "tags", "qty"];
        self.names += 1;
        match FIELDS.get(self.names - 1) {
            Some(field) if self.rng.chance(40) => field.to_string(),
            _ => format!("v{}", self.names),
        }
    }

    /// An `Int`: `n`, a name in scope, or one more than it.
    fn int(&mut self) -> String {
        if self.ints.is_empty() || self.rng.chance(40) {
            return "n".to_string();
        }
        let at = self.rng.below(self.ints.len());
        let name = self.ints[at].0.clone();
        match self.rng.chance(30) {
            true => format!("{name} + 1"),
            false => name,
        }
    }

    /// A block between `{ }` of its own: what it names ends with it.
    fn block(
        &mut self,
        depth: usize,
        indent: &str,
        body: &dyn Fn(&mut Self, usize, &str) -> (String, bool),
    ) -> (String, bool) {
        let ints = self.ints.len();
        let made = body(self, depth, &format!("{indent}    "));
        self.ints.truncate(ints);
        made
    }

    /// A line any body may have, of `body`s where it has blocks: a `var`, a
    /// new value for one, a loop over numbers, a `when`, an early `return`
    /// (SPEC.md §7.17.2). The second is whether it returns on every way.
    fn any_line(
        &mut self,
        depth: usize,
        indent: &str,
        body: &dyn Fn(&mut Self, usize, &str) -> (String, bool),
    ) -> (String, bool) {
        let mut out = String::new();
        let vars: Vec<String> = (self.ints.iter())
            .filter(|(_, var)| *var)
            .map(|(name, _)| name.clone())
            .collect();
        match self.rng.below(if depth == 0 { 3 } else { 6 }) {
            0 if !vars.is_empty() => {
                let var = &vars[self.rng.below(vars.len())];
                let value = self.int();
                let _ = writeln!(out, "{indent}{var} := {value}");
            }
            0 | 1 => {
                let (word, value) = (self.rng.pick(&["var", "var", "let"]), self.int());
                let name = self.name();
                let _ = writeln!(out, "{indent}{word} {name} := {value}");
                self.ints.push((name, word == "var"));
            }
            2 if self.rng.chance(20) => {
                let _ = writeln!(out, "{indent}return");
                return (out, true);
            }
            3 => {
                let (name, to) = (self.name(), 1 + self.rng.below(3));
                let _ = writeln!(out, "{indent}for each {name} in 1 to {to} {{");
                self.ints.push((name, false));
                out.push_str(&self.block(depth - 1, indent, body).0);
                self.ints.pop();
                let _ = writeln!(out, "{indent}}}");
            }
            4 => {
                let name = self.name();
                let _ = writeln!(
                    out,
                    "{indent}let {name} := self.size\n{indent}when {name} {{"
                );
                let mut returns = true;
                for (case, grams) in [("Small", true), ("Large", false)] {
                    let _ = writeln!(out, "{indent}    is {case} {{");
                    if grams {
                        self.ints.push((format!("{name}.grams"), false));
                    }
                    let (arm, ends) = self.block(depth - 1, &format!("{indent}    "), body);
                    if grams {
                        self.ints.pop();
                    }
                    returns &= ends;
                    let _ = writeln!(out, "{arm}{indent}    }}");
                }
                let _ = writeln!(out, "{indent}}}");
                return (out, returns);
            }
            5 => {
                let name = self.name();
                let _ = writeln!(out, "{indent}let {name} := self.limit");
                let _ = writeln!(out, "{indent}if {name} is none {{");
                let (then, a) = self.block(depth - 1, indent, body);
                let _ = writeln!(out, "{then}{indent}}} else {{");
                self.ints.push((name, false));
                let (otherwise, b) = self.block(depth - 1, indent, body);
                self.ints.pop();
                let _ = writeln!(out, "{otherwise}{indent}}}");
                return (out, a && b);
            }
            _ => {}
        }
        (out, false)
    }

    /// The members of a `for each` body, and whether they return on every
    /// way.
    fn each_body(&mut self, depth: usize, indent: &str) -> (String, bool) {
        let shape = self.shape;
        let mut out = String::new();
        for _ in 0..self.rng.below(4) {
            if !self.more() {
                break;
            }
            match self.rng.below(8) {
                0 | 1 if !shape.entity_dims.is_empty() => {
                    let d = self.rng.below(shape.entity_dims.len());
                    out.push_str(&self.set_state("x", &shape.entity_dims[d], indent));
                }
                2 => {
                    let (field, value) = self.entity_edit();
                    let _ = writeln!(out, "{indent}x.{field} := {value}");
                }
                3 | 4 if depth > 0 => {
                    let _ = writeln!(out, "{indent}if {} {{", self.cond(1, true));
                    let (then, mut ends) = self.block(depth - 1, indent, &Self::each_body);
                    out.push_str(&then);
                    if self.rng.chance(60) {
                        let _ = writeln!(out, "{indent}}} else {{");
                        let (otherwise, too) = self.block(depth - 1, indent, &Self::each_body);
                        out.push_str(&otherwise);
                        ends &= too;
                    } else {
                        ends = false;
                    }
                    let _ = writeln!(out, "{indent}}}");
                    if ends {
                        return (out, true);
                    }
                }
                5 | 6 => {
                    let (line, ends) = self.any_line(depth, indent, &Self::each_body);
                    out.push_str(&line);
                    if ends {
                        return (out, true);
                    }
                }
                _ => {}
            }
        }
        (out, false)
    }

    fn entity_edit(&mut self) -> (&'static str, String) {
        match self.rng.below(4) {
            0 => ("qty", self.int()),
            1 => ("note", "s".to_string()),
            2 => ("price", "d".to_string()),
            _ if self.rng.chance(50) => ("limit", self.int()),
            _ => ("limit", "o".to_string()),
        }
    }

    /// A body: each line changes what the lines above it left, so a field,
    /// a dimension or a list may be changed any number of times.
    /// The second is whether it returns on every way: nothing follows it.
    fn body(&mut self, depth: usize, indent: &str, helpers: &[String]) -> (String, bool) {
        let shape = self.shape;
        let inside = |g: &mut Self, depth: usize, indent: &str| g.body(depth, indent, helpers);
        let mut out = String::new();
        for _ in 0..1 + self.rng.below(4) {
            if !self.more() {
                break;
            }
            match self.rng.below(16) {
                0 | 1 if !shape.dims.is_empty() => {
                    let d = self.rng.below(shape.dims.len());
                    out.push_str(&self.set_state("self", &shape.dims[d], indent));
                }
                2 => {
                    // Several places at once: every value is what it was
                    // before the line.
                    let int = self.int();
                    let changes = [
                        ("title", "s".to_string()),
                        ("total", "d".to_string()),
                        ("limit", int.clone()),
                        ("limit", "o".to_string()),
                        ("price", "m".to_string()),
                        ("size", format!("Small {{ grams := {int} }}")),
                        ("size", "Large".to_string()),
                    ];
                    let (at, more) = (self.rng.below(7), 1 + self.rng.below(6));
                    let (field, value) = &changes[at];
                    let (other, second) = &changes[(at + more) % 7];
                    let _ = match other == field || self.rng.chance(60) {
                        true => writeln!(out, "{indent}self.{field} := {value}"),
                        false => writeln!(
                            out,
                            "{indent}self.{field}, self.{other} := {value}, {second}"
                        ),
                    };
                }
                3 => {
                    let (field, value) = if self.rng.chance(50) {
                        ("tags", "s")
                    } else {
                        ("amounts", "d")
                    };
                    let operation = self.rng.pick(&["append", "remove"]);
                    let _ = writeln!(out, "{indent}self.{field}.{operation}({value})");
                }
                4 | 5 => {
                    // One entity by key.
                    let list = shape.lists[self.rng.below(shape.lists.len())];
                    for _ in 0..1 + self.rng.below(3) {
                        if self.rng.chance(60) && !shape.entity_dims.is_empty() {
                            let d = self.rng.below(shape.entity_dims.len());
                            let one = format!("self.{list}[k]");
                            out.push_str(&self.set_state(&one, &shape.entity_dims[d], indent));
                        } else {
                            let (field, value) = self.entity_edit();
                            let _ = writeln!(out, "{indent}self.{list}[k].{field} := {value}");
                        }
                    }
                }
                6 => {
                    let list = shape.lists[self.rng.below(shape.lists.len())];
                    if self.rng.chance(20) {
                        // What a function chose of new entities is new.
                        let name = self.name();
                        let _ = writeln!(
                            out,
                            "{indent}let {name} := [line] |> where(lambda l => not (self.{list} |> \
                             any(lambda y => y.id = l.id)))\n{indent}if count({name}) > 0 \
                             {{\n{indent}    self.{list}.append({name} |> at(0))\n{indent}}}"
                        );
                    } else if self.rng.chance(40) {
                        let _ = writeln!(out, "{indent}self.{list}.append(line)");
                    } else {
                        // Through a deletion (SPEC.md §7.25.2): `dropIf`
                        // has a `requires` on the entity's states.
                        let picked = !shape.entity_dims.is_empty() && self.rng.chance(60);
                        let (deletion, given) = match picked {
                            true => ("dropIf", String::new()),
                            false => ("drop", self.int()),
                        };
                        let _ = writeln!(out, "{indent}self.{list}[k].{deletion}({given})");
                    }
                }
                7 | 8 => {
                    let l = self.rng.below(shape.lists.len());
                    let filter = if self.rng.chance(30) {
                        format!(" where {}", self.cond(1, true))
                    } else {
                        String::new()
                    };
                    let _ = writeln!(
                        out,
                        "{indent}for each x in self.{}{filter} {{",
                        shape.lists[l]
                    );
                    out.push_str(&self.block(2, indent, &Self::each_body).0);
                    let _ = writeln!(out, "{indent}}}");
                }
                9 | 10 if depth > 0 => {
                    let _ = writeln!(out, "{indent}if {} {{", self.cond(2, false));
                    let (then, mut ends) = self.block(depth - 1, indent, &inside);
                    out.push_str(&then);
                    if self.rng.chance(30) {
                        let _ = writeln!(out, "{indent}}} else if {} {{", self.cond(1, false));
                        let (then, too) = self.block(depth - 1, indent, &inside);
                        out.push_str(&then);
                        ends &= too;
                    }
                    if self.rng.chance(60) {
                        let _ = writeln!(out, "{indent}}} else {{");
                        let (otherwise, too) = self.block(depth - 1, indent, &inside);
                        out.push_str(&otherwise);
                        ends &= too;
                    } else {
                        ends = false;
                    }
                    let _ = writeln!(out, "{indent}}}");
                    if ends {
                        return (out, true);
                    }
                }
                11 if !helpers.is_empty() => {
                    let h = &helpers[self.rng.below(helpers.len())];
                    let int = self.int();
                    let _ = writeln!(out, "{indent}self.{h}(s, {int}, d, m, line, o, k)");
                }
                12..=14 => {
                    let (line, ends) = self.any_line(depth, indent, &inside);
                    out.push_str(&line);
                    if ends {
                        return (out, true);
                    }
                }
                15 => {
                    // An entity read as a value, where it is there, or left
                    // to the call.
                    let list = shape.lists[self.rng.below(shape.lists.len())];
                    if self.rng.chance(50) {
                        let _ = writeln!(out, "{indent}self.limit := self.{list}[k].qty");
                        continue;
                    }
                    let _ = writeln!(
                        out,
                        "{indent}if self.{list} |> any(lambda y => y.id = k) {{\n{indent}    \
                         self.limit := self.{list}[k].qty\n{indent}}}"
                    );
                }
                _ => {}
            }
        }
        (out, false)
    }

    /// A `requires` block of a rule on one dimension, one on what is given,
    /// both or none, with the blank line after it. The second is often one
    /// that a round of a loop breaks: `small` of the number of the round.
    fn guard(&mut self) -> String {
        let shape = self.shape;
        let mut rules = self.states_rule();
        if self.rng.chance(30) {
            let list = shape.lists[self.rng.below(shape.lists.len())];
            let _ = match self.rng.below(3) {
                0 => writeln!(
                    rules,
                    "        there: self.{list} |> any(lambda y => y.id = k)"
                ),
                _ => writeln!(rules, "        small: n < {}", 2 + self.rng.below(5)),
            };
        }
        match rules.is_empty() {
            true => rules,
            false => format!("    requires {{\n{rules}    }}\n\n"),
        }
    }

    /// The rule on one dimension, or nothing.
    fn states_rule(&mut self) -> String {
        let shape = self.shape;
        if shape.dims.is_empty() || !self.rng.chance(30) {
            return String::new();
        }
        let d = &shape.dims[self.rng.below(shape.dims.len())];
        let of = self.rng.subset(d.states.len());
        format!("        allowed: self.{} is {}\n", d.name, states(d, &of))
    }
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

/// An identity a command gives: often its parameter `key`, which only the
/// run knows, so that the build cannot tell that the call fails.
fn key_given(rng: &mut Rng, key: Key, k: usize) -> String {
    if key != Key::Date && rng.chance(50) {
        "Identity<Line> { value := key }".to_string()
    } else {
        key_literal(rng, key, k)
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
        key_given(rng, key, k),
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

/// The members without the ones at `at` and without every later one that
/// reads a let that is then gone.
fn without(members: &[String], at: &BTreeSet<usize>) -> Vec<String> {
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
        if at.contains(&k) || gone.iter().any(|name| reads(member, name)) {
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

/// A command: its name, what its parameters are (`more: Int` and, where a
/// parameter may have the type of the key, `key`), the values it is run
/// with, and its members.
#[derive(Clone)]
struct Run {
    name: String,
    /// The imports in front, once `add_imports` has put them there.
    imports: String,
    params: String,
    arguments: Vec<String>,
    members: Vec<String>,
}

impl Run {
    fn file(&self, dir: &Path) -> PathBuf {
        dir.join(format!("{}.command.entia", self.name))
    }

    /// Writes the command, its members one per line.
    fn write(&self, dir: &Path) {
        let mut text = format!(
            "{}command {}({}) {{\n",
            self.imports, self.name, self.params
        );
        for member in &self.members {
            let _ = writeln!(text, "    {member}");
        }
        text.push_str("}\n");
        std::fs::write(self.file(dir), text).expect("writes");
    }
}

/// Takes the calls out whose needs the build cannot show (SPEC.md §7.15.1:
/// `E0310`, `E0311`), and whether the program is accepted then.
fn settle(dir: &Path, runs: &mut [Run]) -> bool {
    let path = dir.to_str().expect("utf-8 path");
    for run in runs.iter_mut() {
        let text = std::fs::read_to_string(run.file(dir)).expect("reads");
        let at = text.find("command ").expect("a command");
        run.imports = text[..at].to_string();
    }
    for _ in 0..8 {
        let (code, out, _) = entia(&["check", path, "--format", "json"]);
        if code == 0 {
            return true;
        }
        assert_eq!(code, 1, "{out}");
        let report: serde_json::Value = serde_json::from_str(&out).expect("JSON report");
        let mut failing = vec![BTreeSet::new(); runs.len()];
        for d in report["diagnostics"].as_array().expect("diagnostics") {
            if d["severity"] == "warning" {
                continue;
            }
            let file = d["file"].as_str().expect("file");
            let run = runs
                .iter()
                .position(|r| file.ends_with(&format!("{}.command.entia", r.name)));
            match (run, d["code"].as_str()) {
                (Some(run), Some("E0310" | "E0311")) => {
                    let line = d["span"]["start"]["line"].as_u64().expect("line") as usize;
                    failing[run].insert(line - 2 - runs[run].imports.lines().count());
                }
                _ => {
                    // The generator does not track every rule; a rejected program is skipped.
                    if std::env::var("ENTIA_RUN_DEBUG").is_ok() {
                        eprintln!("rejected: {d}");
                    }
                    return false;
                }
            }
        }
        for (run, at) in runs.iter_mut().zip(&failing) {
            if !at.is_empty() {
                run.members = without(&run.members, at);
                run.write(dir);
            }
        }
    }
    false
}

/// Writes a random program into `dir` and returns its commands.
fn program(rng: &mut Rng, dir: &Path) -> Vec<Run> {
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
    write("Size", "value Size is Small or Large\n".to_string());
    write("Small", "value Small {\n    grams: Int\n}\n".to_string());
    write("Large", "value Large\n".to_string());
    write(
        "Refused",
        "value Refused {\n    given: Int\n}\n".to_string(),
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
        .map(|d| format!("        {} := {}\n", d.name, d.states[0].0))
        .collect();
    let picked: String = shape
        .entity_dims
        .iter()
        .map(|d| {
            let (name, why) = &d.states[rng.below(d.states.len())];
            if *why {
                format!(
                    "        {} := {name} {{\n            why := note\n        }}\n",
                    d.name
                )
            } else {
                format!("        {} := {name}\n", d.name)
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
    write(
        "Line.drop",
        "deletion Line.drop(more: Int) {\n    if self.qty > more {\n        return\n    }\n    var sum := self.qty\n    for each step in 1 to 2 {\n        sum := sum + step\n    }\n}\n".to_string(),
    );
    if !shape.entity_dims.is_empty() {
        let d = &shape.entity_dims[rng.below(shape.entity_dims.len())];
        let of = rng.subset(d.states.len());
        write(
            "Line.dropIf",
            format!(
                "deletion Line.dropIf() {{\n    requires {{\n        allowed: self.{} is {}\n    }}\n}}\n",
                d.name,
                states(d, &of)
            ),
        );
    }
    let mut aggregate = "aggregate Agg {\n    identity ref: String\n    title: String\n    total: Decimal\n    limit: Option<Int>\n    tags: List<String>\n    amounts: List<Decimal>\n    price: Money\n    size: Size\n    friend: Option<Identity<Agg>>\n".to_string();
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
    create.push_str(") {\n    return Agg {\n        ref := ref\n        title := title\n        total := total\n        limit := limit\n        tags := tags\n        amounts := amounts\n        price := price\n        size := Large\n        friend := friend\n");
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
        let _ = writeln!(create, "        {} := {state}{supply}", d.name);
    }
    create.push_str("    }\n}\n");
    write("Agg.create", create);

    let mut g = Gen {
        rng,
        shape: &shape,
        ints: Vec::new(),
        names: 0,
        left: 0,
    };
    let mut helpers = Vec::new();
    for h in 0..g.rng.below(3) {
        let name = format!("helper{h}");
        g.left = 6;
        let body = g.body(1, "    ", &[]).0;
        g.ints.clear();
        let guard = g.guard();
        write(
            &format!("Agg.{name}"),
            format!("action Agg.{name}({PARAMS}, k: Identity<Line>) {{\n{guard}{body}}}\n"),
        );
        helpers.push(name);
    }
    let action_count = 3 + g.rng.below(3);
    for a in 0..action_count {
        g.left = 10;
        let body = g.body(2, "    ", &helpers).0;
        g.ints.clear();
        let guard = g.guard();
        write(
            &format!("Agg.act{a}"),
            format!("action Agg.act{a}({PARAMS}, k: Identity<Line>) {{\n{guard}{body}}}\n"),
        );
    }
    let rule = g.states_rule();
    let wipe = match rule.is_empty() {
        true => "deletion Agg.wipe() {\n}\n".to_string(),
        false => format!("deletion Agg.wipe() {{\n    requires {{\n{rule}    }}\n}}\n"),
    };
    write("Agg.wipe", wipe);

    let rng = g.rng;
    let mut runs = Vec::new();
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
                if rng.chance(50) {
                    "more"
                } else {
                    rng.pick(&INTS)
                },
                rng.pick(&DECIMALS),
                money(rng),
                given,
                option_int(rng),
                key_given(rng, shape.key, k),
            ));
        }
        let mut params = "more: Int".to_string();
        let mut arguments = vec![rng.below(4).to_string()];
        if shape.key != Key::Date {
            let _ = write!(params, ", key: {key}");
            arguments.push(match shape.key {
                Key::Text => format!("L{}", rng.below(4)),
                _ => format!("1{}", rng.below(4)),
            });
        }
        // What a call needs is proved, so a run fails only where the
        // command says so (or on an `Overflow`).
        if rng.chance(30) {
            let at = rng.below(members.len() + 1);
            members.insert(
                at,
                "if more > 1 { fail Refused { given := more } }".to_string(),
            );
        }
        let run = Run {
            name,
            imports: String::new(),
            params,
            arguments,
            members,
        };
        run.write(dir);
        runs.push(run);
    }
    runs
}

fn entia<S: AsRef<std::ffi::OsStr>>(args: &[S]) -> (i32, String, String) {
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

/// What the warnings on the program in `path` say no run gets to.
fn never(path: &str) -> Vec<String> {
    let (_, out, _) = entia(&["check", path, "--format", "json"]);
    let report: serde_json::Value = serde_json::from_str(&out).expect("JSON report");
    (report["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter())
    .filter(|d| matches!(d["code"].as_str(), Some("W0301" | "W0302")))
    .map(|d| d["message"].as_str().expect("message").to_string())
    .collect()
}

/// The states and actions of a run, as `never` begins to speak of them: a
/// state of an entity with the list the entity is in.
fn reached(result: &serde_json::Value) -> Vec<(String, String)> {
    let list = |v: &serde_json::Value| v.as_array().cloned().unwrap_or_default();
    let mut out = Vec::new();
    let mut states = |of: &serde_json::Value, by: &str| {
        for (dim, value) in of.as_object().into_iter().flatten() {
            if let Some(state) = value["state"].as_str() {
                out.push((format!("state `{state}` of `{dim}`"), by.to_string()));
            }
        }
    };
    let steps = list(&result["trace"]);
    let after = steps.iter().map(|step| step["aggregate"].clone());
    for aggregate in after.chain(list(&result["aggregates"])) {
        let Some(name) = aggregate["aggregate"].as_str() else {
            continue;
        };
        states(&aggregate, "reached");
        for (field, value) in aggregate.as_object().into_iter().flatten() {
            for entity in list(value) {
                states(&entity, &format!("by an entity of `{name}.{field}`"));
            }
        }
    }
    out.extend(steps.iter().map(|step| {
        let action = step["action"].as_str().expect("action");
        (format!("action `{action}`"), String::new())
    }));
    out
}

#[test]
fn webassembly_and_reference_executor_agree() {
    let programs: usize = std::env::var("ENTIA_RUN_PROGRAMS")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(12);
    let reference = std::env::var("ENTIA_REF").ok();
    if reference.is_none() {
        eprintln!("ENTIA_REF not set: skipping the comparison with the Lean executor");
    }
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get());
    // The programs are generated one after another from one random stream,
    // and checked a few at a time; the first `programs` that are accepted,
    // in the order they were generated, are run.
    // A program: its seed, its folder and its commands.
    type Generated = (usize, PathBuf, Vec<Run>);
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
        let accepted = common::in_parallel(&batch, |(_, dir, commands)| {
            let path = dir.to_str().expect("utf-8 path");
            // The standard library, and the imports the files need (SPEC.md §1.5).
            assert_eq!(entia(&["library", "add", "standard", path]).0, 0);
            common::add_imports(dir);
            let mut commands = commands.clone();
            settle(dir, &mut commands).then_some(commands)
        });
        for (program, accepted) in batch.into_iter().zip(accepted) {
            assert!(
                program.0 <= programs * 4 || chosen.len() >= programs,
                "too many generated programs are rejected: {} of {} accepted",
                chosen.len(),
                program.0 - 1
            );
            match accepted {
                Some(commands) if chosen.len() < programs => {
                    chosen.push((program.0, program.1, commands));
                }
                _ => {
                    let _ = std::fs::remove_dir_all(&program.1);
                }
            }
        }
    }
    let accepted = chosen.len();
    // The programs generated up to the last one run (a batch checks a few more).
    let seed = chosen.last().map_or(seed, |program| program.0);
    // Each program runs its commands in order; a few programs run at once.
    let tallies = common::in_parallel(&chosen, |(seed, dir, commands)| {
        let (seed, path) = (*seed, dir.to_str().expect("utf-8 path"));
        let (mut runs, mut ok, mut steps, mut warned) = (0, 0, 0, 0);
        let mut failures = BTreeSet::new();
        let never = never(path);
        for run in commands {
            // A failed run is repeated without the member that failed, so
            // that runs get long; every run is compared.
            let mut run = run.clone();
            let command = run.name.clone();
            let arguments = run.arguments.clone();
            let arguments: Vec<&str> = arguments.iter().map(String::as_str).collect();
            let with = |call: &[&'_ str]| -> Vec<String> {
                let rest = ["--trace", "--compact"];
                let all = call.iter().chain(&arguments).chain(&rest);
                all.map(|a| a.to_string()).collect()
            };
            for _ in 0..4 {
                let (code, out, err) = entia(&with(&["run", path, &command]));
                let result: serde_json::Value = serde_json::from_str(&out).unwrap_or_else(|e| {
                    panic!("program {seed} in {path}, {command}: no JSON ({e}): {out}{err}")
                });
                let failed = result["result"] == "failed";
                assert_eq!(code, i32::from(failed), "program {seed}, {command}");
                assert!(failed || result["result"] == "ok", "{out}");
                for (what, by) in reached(&result) {
                    let wrong = (never.iter()).find(|n| n.starts_with(&what) && n.ends_with(&by));
                    assert!(
                        wrong.is_none(),
                        "program {seed} in {path}, {command}: {wrong:?}"
                    );
                }
                warned += never.len();
                runs += 1;
                if failed {
                    let name = result["failure"]["name"].as_str().expect("a failure name");
                    failures.insert(name.to_string());
                } else {
                    ok += 1;
                    steps += run.members.len();
                }
                if let Some(reference) = &reference {
                    let (ref_code, ref_out, ref_err) = entia(&with(&[
                        "--audit",
                        "--executor",
                        reference,
                        "run",
                        path,
                        &command,
                    ]));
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
                // Every member is one call, so step `n` is member `n`, but
                // for the one that fails by itself, which is no step.
                let refuses = run.members.iter().position(|m| m.contains("fail "));
                match result["failure"]["step"].as_u64() {
                    Some(step) => {
                        let step = step as usize - 1;
                        let at = step + usize::from(refuses.is_some_and(|r| r <= step));
                        run.members = without(&run.members, &BTreeSet::from([at]));
                    }
                    // Then it lets the run go on.
                    None => {
                        let member = &mut run.members[refuses.expect("a step or a `fail`")];
                        *member = member.replace("more > 1 ", "more > 100 ");
                    }
                }
                run.write(dir);
                // Without it, a later call may fail on every run.
                assert!(
                    settle(dir, std::slice::from_mut(&mut run)),
                    "program {seed} in {path}, {command} is rejected after a failed run"
                );
            }
        }
        if std::env::var("ENTIA_RUN_KEEP").is_err() {
            let _ = std::fs::remove_dir_all(dir);
        }
        (runs, ok, steps, warned, failures)
    });
    let (mut runs, mut ok, mut steps, mut warned) = (0, 0, 0, 0);
    let mut failures = BTreeSet::new();
    for (r, o, s, w, f) in tallies {
        runs += r;
        ok += o;
        steps += s;
        warned += w;
        failures.extend(f);
    }
    eprintln!(
        "{accepted} programs accepted of {seed} generated; {runs} runs, {ok} ok with {steps} members, {warned} warnings held against them; failures seen: {failures:?}"
    );
    // The test must exercise both outcomes.
    assert!(ok > 0 && ok < runs, "{ok} of {runs} runs succeeded");
}
