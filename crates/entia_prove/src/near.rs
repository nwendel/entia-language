//! The facts nearest to what is asked (SPEC.md §7.43.5).

use std::collections::{HashMap, HashSet};

use crate::{goal_of, names_of};

/// How many times as often as its least used name a name of a fact may be used to
/// lead to the fact.
const OFTEN: usize = 2;

/// `script` with only the facts nearest to its goal: those the goal leads to, and
/// those these lead to. A name leads to the facts it is one of the least used names
/// of. So a rule about other parts of a value is left out, also where it shares a
/// name that much is said of, such as how many items a list has. `None` when that
/// leaves every fact.
pub(crate) fn nearest(script: &str) -> Option<String> {
    let (lines, kept, _) = near(script)?;
    if kept.iter().all(|kept| *kept) {
        return None;
    }
    let mut out = String::with_capacity(script.len());
    for (line, _) in lines.iter().zip(&kept).filter(|(_, kept)| **kept) {
        out.push_str(line);
        out.push('\n');
    }
    out.push_str(goal_of(script));
    out.push('\n');
    Some(out)
}

/// `script` with only the facts that speak of no list as a whole.
pub(crate) fn alone(script: &str) -> String {
    let goal = goal_of(script);
    let facts = script.trim_end().strip_suffix(goal).unwrap_or(script);
    let mut out = String::with_capacity(script.len());
    let quantified = |line: &str| line.contains("(forall ") || line.contains("(exists ");
    for line in facts.lines() {
        if !(line.starts_with("(assert ") && quantified(line)) {
            out.push_str(line);
            out.push('\n');
        }
    }
    out.push_str(goal);
    out.push('\n');
    out
}

/// The names that the goal of `script` leads to, its own among them.
pub(crate) fn led_to(script: &str) -> Option<HashSet<&str>> {
    near(script).map(|(_, _, seen)| seen)
}

/// The lines of `script` before its goal, which of them stay, and the names the goal
/// leads to.
fn near(script: &str) -> Option<(Vec<&str>, Vec<bool>, HashSet<&str>)> {
    let body = script.trim_end();
    let start = body.rfind("\n(assert (not ")? + 1;
    let (facts, goal) = body.split_at(start);
    let mut declared: HashSet<&str> = HashSet::new();
    // What is written out where its name is read.
    let mut stands_for: HashMap<&str, Vec<&str>> = HashMap::new();
    let mut lines: Vec<(&str, bool)> = Vec::new();
    for line in facts.lines() {
        let is_fact = line.starts_with("(assert ");
        lines.push((line, is_fact));
        if is_fact || !line.starts_with('(') {
            continue;
        }
        let mut names = names_of(line);
        let Some(name) = names.next() else { continue };
        declared.insert(name);
        if line.starts_with("(define-fun ") {
            stands_for.insert(name, names.collect());
        }
    }
    let read = |text| {
        let mut names: HashSet<&str> = HashSet::new();
        let mut left: Vec<&str> = names_of(text).collect();
        while let Some(name) = left.pop() {
            if declared.contains(name)
                && names.insert(name)
                && let Some(more) = stands_for.get(name)
            {
                left.extend(more);
            }
        }
        names
    };
    let named: Vec<HashSet<&str>> = (lines.iter())
        .map(|(line, is_fact)| match is_fact {
            true => read(line),
            false => HashSet::new(),
        })
        .collect();
    let mut used: HashMap<&str, usize> = HashMap::new();
    for name in named.iter().flatten() {
        *used.entry(name).or_default() += 1;
    }
    let mut leads_to: HashMap<&str, Vec<usize>> = HashMap::new();
    for (at, names) in named.iter().enumerate() {
        let least = names.iter().map(|name| used[name]).min().unwrap_or(0);
        for name in names.iter().filter(|name| used[*name] <= OFTEN * least) {
            leads_to.entry(name).or_default().push(at);
        }
    }
    // What names nothing that is declared stays.
    let mut kept: Vec<bool> = named.iter().map(HashSet::is_empty).collect();
    let mut seen = read(goal);
    let mut left: Vec<&str> = seen.iter().copied().collect();
    while let Some(name) = left.pop() {
        for at in leads_to.remove(name).unwrap_or_default() {
            if !std::mem::replace(&mut kept[at], true) {
                left.extend(named[at].iter().filter(|name| seen.insert(name)));
            }
        }
    }
    let lines = lines.into_iter().map(|(line, _)| line).collect();
    Some((lines, kept, seen))
}
