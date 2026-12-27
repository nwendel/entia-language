//! What the two sides of an `if` have in common, said once (SPEC.md
//! §7.46.11). After a row of changes, each under an `if` of its own, a value
//! is what it was before the last one, or that with something done to it.
//! Written as `(ite c (f x) x)` it holds `x` twice, and so everything before
//! it: every `if` doubles the term, and has the solver go through the ones
//! before it once for each side. Here `x` is written once, with only what
//! differs under the condition.

use super::parts;

/// `cond` turned around.
fn not(cond: &str) -> String {
    match parts(cond).as_deref() {
        Some(["not", of]) => of.to_string(),
        _ => format!("(not {cond})"),
    }
}

/// The numbers `term` adds, each with whether it is taken away.
fn added<'t>(term: &'t str, less: bool, out: &mut Vec<(bool, &'t str)>) {
    let adds = term.starts_with("(+ ") || term.starts_with("(- ");
    match adds.then(|| parts(term)).flatten().as_deref() {
        Some(["+", all @ ..]) => all.iter().for_each(|t| added(t, less, out)),
        Some(["-", of]) if parts(of).is_some() || of.starts_with('|') => added(of, !less, out),
        Some(["-", first, rest @ ..]) if !rest.is_empty() => {
            added(first, less, out);
            rest.iter().for_each(|t| added(t, !less, out));
        }
        _ => out.push((less, term)),
    }
}

/// The sum of `all`, which [`added`] gave.
fn sum(all: &[(bool, &str)], zero: &str) -> String {
    let mut terms = all.iter().map(|(less, term)| match less {
        true => format!("(- {term})"),
        false => term.to_string(),
    });
    match all.len() {
        0 => zero.to_string(),
        1 => terms.next().expect("one"),
        _ => {
            let first = terms.next().expect("the first");
            (all[1..].iter()).fold(first, |sum, (less, term)| match less {
                true => format!("(- {sum} {term})"),
                false => format!("(+ {sum} {term})"),
            })
        }
    }
}

/// `if cond then a else b`, of terms of the sort `sort`.
pub(super) fn either(cond: &str, a: &str, b: &str, sort: &str) -> String {
    if a == b {
        return a.to_string();
    }
    // One of the two is an `if` that gives the other on one side: then it is
    // the longer one. (Long terms are read only where that can be.)
    let holds = |whole: &str, side: &str| whole.len() > side.len() && whole.starts_with("(ite ");
    if holds(a, b)
        && let Some(["ite", c, x, y]) = parts(a).as_deref()
    {
        if *y == b {
            return either(&format!("(and {cond} {c})"), x, b, sort);
        }
        if *x == b {
            return either(&format!("(and {cond} {})", not(c)), y, b, sort);
        }
    }
    if holds(b, a)
        && let Some(["ite", c, x, y]) = parts(b).as_deref()
    {
        if *x == a {
            return either(&format!("(or {cond} {c})"), a, y, sort);
        }
        if *y == a {
            return either(&format!("(or {cond} {})", not(c)), a, x, sort);
        }
    }
    let zero = match sort {
        "Int" => "0",
        // As `0`, with no digits after the point: a number has as many digits
        // with it as without (`digits`).
        "Real" => "(to_real 0)",
        _ => return format!("(ite {cond} {a} {b})"),
    };
    // What both add.
    let (mut left, mut right) = (Vec::new(), Vec::new());
    added(a, false, &mut left);
    added(b, false, &mut right);
    let mut both = Vec::new();
    left.retain(|term| match right.iter().position(|t| t == term) {
        Some(at) => {
            both.push(right.remove(at));
            false
        }
        None => true,
    });
    let digit = |t: &(bool, &str)| t.1.starts_with(|c: char| c.is_ascii_digit());
    if both.iter().all(digit) {
        return format!("(ite {cond} {a} {b})");
    }
    let differs = format!("(ite {cond} {} {})", sum(&left, zero), sum(&right, zero));
    both.push((false, &differs));
    sum(&both, zero)
}

#[cfg(test)]
mod tests {
    use super::either;

    /// What `term` is where the names in `is` have those numbers (a truth
    /// value is 0 or 1).
    fn worked_out(term: &str, is: &[(&str, i64)]) -> i64 {
        let of = |t: &str| worked_out(t, is);
        match super::parts(term).as_deref() {
            None => (is.iter().find(|(name, _)| *name == term))
                .map_or_else(|| term.parse().expect("a number"), |(_, n)| *n),
            Some(["ite", c, a, b]) => match of(c) {
                0 => of(b),
                _ => of(a),
            },
            Some(["and", all @ ..]) => i64::from(all.iter().all(|t| of(t) != 0)),
            Some(["or", all @ ..]) => i64::from(all.iter().any(|t| of(t) != 0)),
            Some(["not", a]) => 1 - of(a),
            Some(["+", all @ ..]) => all.iter().map(|t| of(t)).sum(),
            Some(["-", a]) => -of(a),
            Some(["-", a, rest @ ..]) => of(a) - rest.iter().map(|t| of(t)).sum::<i64>(),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn an_if_means_what_its_sides_do() {
        let terms = [
            "|x|",
            "7",
            "(+ |x| 1)",
            "(+ |x| |y|)",
            "(- |x| |y|)",
            "(- (+ |x| |y|) |x|)",
            "(- |y|)",
            "(+ (- |y|) |x|)",
            "(ite |d| |x| |y|)",
            "(ite |d| |y| |x|)",
            "(ite (not |d|) (+ |x| |y|) |x|)",
        ];
        for a in terms {
            for b in terms {
                let written = either("|c|", a, b, "Int");
                for way in 0..4 {
                    let is = [("|c|", way & 1), ("|d|", way >> 1), ("|x|", 5), ("|y|", -3)];
                    let side = if way & 1 == 1 { a } else { b };
                    assert_eq!(
                        worked_out(&written, &is),
                        worked_out(side, &is),
                        "{written}"
                    );
                }
            }
        }
    }

    /// SPEC.md §7.46.11.
    #[test]
    fn a_row_does_not_double() {
        let after = |row: usize| {
            (0..row).fold("|x|".to_string(), |x, k| {
                either(&format!("|c{k}|"), &format!("(+ {x} |a{k}|)"), &x, "Int")
            })
        };
        let (short, long) = (after(20).len(), after(40).len());
        assert!(long < 3 * short, "{short} then {long}");
    }
}
