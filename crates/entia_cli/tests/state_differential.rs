//! The state checker on random programs (SPEC.md §11.2): their rules read
//! states only, and their bodies have every form (a state set, `if`, `for each`
//! inside `for each`, changes by identity, appends, drops, `requires`). Every
//! run an error shows must break its rule when the Lean executor runs it
//! (`replay.rs`), and no state or action of such a run may have a warning that
//! says it is never reached. `scripts/check.sh` sets `ENTIA_REF`; without it,
//! the runs are only checked to be commands a program can have.
//!
//! `ENTIA_STATE_PROGRAMS` sets the number of programs (default 60).

mod common;
#[path = "common/replay.rs"]
mod replay;

use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

/// xorshift64*: deterministic, dependency-free.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) % n as u64) as usize
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

/// A place whose state a body may read and set: its text, and its level
/// (the aggregate, a line, a parcel).
type Place = (&'static str, usize);

/// Per level: its dimension and the states of it.
const DIMS: [(&str, &[&str]); 3] = [
    ("stage", &["Draft", "Placed", "Closed"]),
    ("status", &["Open", "Picked", "Shipped"]),
    ("mark", &["Fresh", "Used"]),
];
/// Per level: the list it owns, and a name for one entity of it.
const LISTS: [(&str, &str); 2] = [("lines", "line"), ("parcels", "parcel")];

struct Gen<'g>(&'g mut Rng);

impl Gen<'_> {
    fn state(&mut self, level: usize) -> &'static str {
        let states = DIMS[level].1;
        states[self.0.below(states.len())]
    }

    fn dim(place: Place) -> String {
        format!("{}.{}", place.0, DIMS[place.1].0)
    }

    fn list(place: Place) -> String {
        format!("{}.{}", place.0, LISTS[place.1].0)
    }

    /// A test of the states of a place, or of those of the entities it owns.
    fn test(&mut self, place: Place) -> String {
        if place.1 < 2 && self.0.chance(45) {
            let of = ["all", "any"][self.0.below(2)];
            let one = (["one", "part"][place.1], place.1 + 1);
            let test = self.is(one);
            return format!("{} |> {of}(lambda {} => {test})", Self::list(place), one.0);
        }
        self.is(place)
    }

    fn is(&mut self, place: Place) -> String {
        let (a, b) = (self.state(place.1), self.state(place.1));
        let dim = Self::dim(place);
        let is = ["is", "is", "is", "is not"][self.0.below(4)];
        match a == b || self.0.chance(60) {
            true => format!("{dim} {is} {a}"),
            false => format!("{dim} {is} {a} or {b}"),
        }
    }

    fn rule(&mut self, place: Place) -> String {
        let (a, b) = (self.is(place), self.test(place));
        match self.0.below(4) {
            0 => format!("{a} or {b}"),
            1 => format!("({b}) implies {a}"),
            _ => format!("({a}) implies {b}"),
        }
    }

    /// Lines for the innermost of `places`, those around it before it.
    fn body(&mut self, places: &[Place], depth: usize, out: &mut String) {
        let pad = "    ".repeat(depth + 1);
        for _ in 0..1 + self.0.below(3) {
            let place = *places.last().expect("a place");
            match self.0.below(if depth < 4 { 9 } else { 3 }) {
                0..=2 => {
                    // Mostly one that a test allows, so that runs go on.
                    let from = self.state(place.1);
                    let to = self.state(place.1);
                    if from == to {
                        continue;
                    }
                    let dim = Self::dim(place);
                    if self.0.chance(15) {
                        // Back to what it was, where that is allowed.
                        let kept = format!("kept{}", out.len());
                        let _ = writeln!(
                            out,
                            "{pad}let {kept} := {dim}\n{pad}if {dim} is {from} {{\n\
                             {pad}    {dim} := {to}\n{pad}}}\n{pad}{dim} := {kept}"
                        );
                    } else if self.0.chance(80) {
                        let _ = writeln!(
                            out,
                            "{pad}if {dim} is {from} {{\n{pad}    {dim} := {to}\n{pad}}}"
                        );
                    } else {
                        let _ = writeln!(out, "{pad}{dim} := {to}");
                    }
                }
                3 | 4 => {
                    let seen = places[self.0.below(places.len())];
                    let _ = writeln!(out, "{pad}if {} {{", self.test(seen));
                    self.body(places, depth + 1, out);
                    if self.0.chance(40) {
                        let _ = writeln!(out, "{pad}}} else {{");
                        self.body(places, depth + 1, out);
                    }
                    let _ = writeln!(out, "{pad}}}");
                }
                // Over the list of the one loop around it; only states are set in
                // it.
                5 | 6 if places.len() == 2 && depth == 1 && self.0.chance(30) => {
                    let (list, name) = (Self::list(places[0]), "other");
                    let _ = writeln!(out, "{pad}for each {name} in {list} {{");
                    self.body(&[places[0], place, (name, place.1)], 4, out);
                    let _ = writeln!(out, "{pad}}}");
                }
                5 | 6 if place.1 < 2 => {
                    let one = (LISTS[place.1].1, place.1 + 1);
                    let _ = writeln!(out, "{pad}for each {} in {} {{", one.0, Self::list(place));
                    let mut inside = places.to_vec();
                    inside.push(one);
                    self.body(&inside, depth + 1, out);
                    let _ = writeln!(out, "{pad}}}");
                }
                7 if place.1 < 2 => {
                    let new = ["newLine", "newParcel"][place.1];
                    let _ = writeln!(out, "{pad}{}.append({new})", Self::list(place));
                }
                8 if place.1 < 2 => {
                    let one = format!(
                        "{}[{}]",
                        Self::list(place),
                        ["someLine", "someParcel"][place.1]
                    );
                    let (from, to) = (self.state(place.1 + 1), self.state(place.1 + 1));
                    let _ = match from == to {
                        true => writeln!(out, "{pad}{one}.drop()"),
                        false => {
                            writeln!(out, "{pad}{one}.{} := {to}", DIMS[place.1 + 1].0)
                        }
                    };
                }
                _ => {}
            }
        }
    }
}

/// The program `rng` gives, in `dir`.
fn program(rng: &mut Rng, dir: &Path) {
    let mut gen_ = Gen(rng);
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).expect("writes");
    let owners = ["Order", "Line", "Parcel"];
    let shapes = ["Stage", "Status", "Mark"];
    for (level, (dim, states)) in DIMS.iter().enumerate() {
        let mut state = format!("state {} {{\n", shapes[level]);
        for (k, name) in states.iter().enumerate() {
            let start = if k == 0 { "start " } else { "" };
            let _ = writeln!(state, "    {start}{name} {{ }}");
        }
        state.push_str("\n    transitions {\n");
        for to in *states {
            let from: Vec<&str> = states.iter().copied().filter(|s| s != to).collect();
            let _ = writeln!(state, "        {} to {to}", from.join(" or "));
        }
        state.push_str("    }\n}\n");
        write(&format!("{}.state.entia", shapes[level]), state);
        let owner = owners[level];
        let concept = if level == 0 { "aggregate" } else { "entity" };
        let list = match level {
            2 => String::new(),
            _ => format!("    {}: List<{}>\n", LISTS[level].0, owners[level + 1]),
        };
        let mut rules = String::new();
        for k in 0..gen_.0.below(2) {
            let _ = writeln!(
                rules,
                "        rule{k}: {}",
                // A declaration's rule reads its own names.
                gen_.rule(("own", level)).replace("own.", "")
            );
        }
        if !rules.is_empty() {
            rules = format!("\n    invariants {{\n{rules}    }}\n");
        }
        write(
            &format!("{owner}.{concept}.entia"),
            format!(
                "{concept} {owner} {{\n    identity key: String\n{list}\n    {dim}: {}\n{rules}}}\n",
                shapes[level]
            ),
        );
        let (param, field) = match level {
            2 => (String::new(), String::new()),
            _ => (
                format!(", {0}: List<{1}>", LISTS[level].0, owners[level + 1]),
                format!("        {0} := {0}\n", LISTS[level].0),
            ),
        };
        write(
            &format!("{owner}.create.constructor.entia"),
            format!(
                "constructor {owner}.create(key: Identity<{owner}>{param}) {{\n    return {owner} \
                 {{\n        key := key\n{field}        {dim} := {}\n    }}\n}}\n",
                states[0]
            ),
        );
        if level > 0 {
            write(
                &format!("{owner}.drop.deletion.entia"),
                format!("deletion {owner}.drop() {{\n}}\n"),
            );
        }
    }
    for k in 0..2 + gen_.0.below(2) {
        let mut body = String::new();
        if gen_.0.chance(40) {
            let _ = writeln!(
                body,
                "    requires {{\n        allowed: {}\n    }}\n",
                gen_.test(("self", 0))
            );
        }
        gen_.body(&[("self", 0)], 0, &mut body);
        let params: Vec<&str> = [
            ("newLine", "newLine: Line"),
            ("someLine", "someLine: Identity<Line>"),
            ("newParcel", "newParcel: Parcel"),
            ("someParcel", "someParcel: Identity<Parcel>"),
        ]
        .into_iter()
        .filter(|(name, _)| body.contains(name))
        .map(|(_, param)| param)
        .collect();
        write(
            &format!("Order.act{k}.action.entia"),
            format!("action Order.act{k}({}) {{\n{body}}}\n", params.join(", ")),
        );
    }
}

/// The report on the program in `dir`, without the lines that set a state from
/// none that may become it (`E0294`): the generator does not follow which one
/// a dimension is in.
fn allowed(dir: &Path) -> Value {
    loop {
        let report = replay::check(dir.to_str().expect("utf-8 path"));
        let mut lines: BTreeMap<&str, BTreeSet<u64>> = BTreeMap::new();
        for d in report["diagnostics"].as_array().expect("diagnostics") {
            if d["code"] == "E0294" {
                let line = d["span"]["start"]["line"].as_u64().expect("line");
                let file = d["file"].as_str().expect("file");
                lines.entry(file).or_default().insert(line);
            }
        }
        if lines.is_empty() {
            return report;
        }
        for (file, wrong) in lines {
            let text = std::fs::read_to_string(dir.join(file)).expect("reads");
            let kept = text.lines().zip(1..).filter(|(_, n)| !wrong.contains(n));
            let kept: String = kept.map(|(line, _)| format!("{line}\n")).collect();
            std::fs::write(dir.join(file), kept).expect("writes");
        }
    }
}

/// The states and actions that a warning says no run gets to, but that a run
/// an error shows does. No two levels of these programs share the name of a
/// state.
fn contradicted(report: &Value) -> Vec<String> {
    let list = |v: &Value| v.as_array().cloned().unwrap_or_default();
    let diagnostics = list(&report["diagnostics"]);
    let mut seen = Vec::new();
    for step in diagnostics.iter().flat_map(|d| list(&d["path"])) {
        let action = step["action"].as_str().expect("action");
        seen.push(format!("action `{action}` is never"));
        for change in list(&step["moves"]) {
            for state in [&change["from"], &change["to"]] {
                if let Some(state) = state.as_str().filter(|_| change["dimension"].is_string()) {
                    seen.push(format!("state `{state}` of"));
                }
            }
        }
    }
    (diagnostics.iter())
        .filter(|d| d["severity"] == "warning")
        .filter_map(|d| d["message"].as_str())
        .filter(|m| seen.iter().any(|s| m.starts_with(s)))
        .map(str::to_string)
        .collect()
}

#[test]
fn every_run_shown_breaks_its_rule() {
    let programs: usize = std::env::var("ENTIA_STATE_PROGRAMS")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(60);
    let reference = std::env::var("ENTIA_REF").ok();
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut dirs = Vec::new();
    for k in 0..programs {
        let dir = std::env::temp_dir().join(format!("entia-states-{k}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("folder");
        program(&mut rng, &dir);
        dirs.push(dir);
    }
    let found = common::in_parallel(&dirs, |dir| {
        let path = dir.to_str().expect("utf-8 path");
        assert_eq!(replay::entia(&["library", "add", "standard", path]).0, 0);
        common::add_imports(dir);
        let report = allowed(dir);
        let wrong = contradicted(&report);
        assert!(
            wrong.is_empty(),
            "{path}: a run gets to what these say none does: {wrong:?}"
        );
        let runs = replay::replay(dir, &report, reference.as_deref());
        let _ = std::fs::remove_dir_all(dir);
        let codes: Vec<String> = (report["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter())
        .filter(|d| d["severity"] == "error")
        .map(|d| d["code"].as_str().expect("code").to_string())
        .collect();
        // A rule that no run breaks may need one more to be proved (SPEC.md
        // §7.44.3).
        let other = (codes.iter())
            .find(|c| !["E0300", "E0310", "E0311"].contains(&c.as_str()))
            .cloned();
        (runs, codes.is_empty(), other)
    });
    let refused = found.iter().filter(|(runs, ..)| *runs > 0).count();
    let runs: usize = found.iter().map(|(runs, ..)| runs).sum();
    let accepted = found.iter().filter(|(_, accepted, _)| *accepted).count();
    let other: Vec<&String> = found.iter().filter_map(|(.., o)| o.as_ref()).collect();
    println!(
        "{programs} programs: {refused} refused with {runs} runs, {accepted} accepted; other \
         errors: {other:?}"
    );
    assert!(
        refused * 5 >= programs && refused * 5 <= programs * 4,
        "{refused}"
    );
    assert!(accepted * 5 >= programs, "{accepted}");
    assert!(other.len() * 5 <= programs, "{other:?}");
}
