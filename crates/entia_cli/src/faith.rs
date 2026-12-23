//! What a build takes on faith (SPEC.md §7.59): every link between "the
//! rules are proved" and "the rules hold when the program runs" that no
//! Lean proof checked for this program, each found from what the check of
//! this program did.

use entia_diagnostics::{Faith, Link};

/// What the check of an accepted program did, as far as the list needs.
pub struct Done {
    /// How many obligations the solver proved.
    pub proofs: usize,
    /// Whether Lean re-proved them (`--certify`).
    pub certify: bool,
    /// The facts the proofs assumed that name no Lean theorem, in plain
    /// words.
    pub unproved_facts: Vec<String>,
    /// The constants whose rules a run checked.
    pub ran_rules: Vec<String>,
    /// The intrinsics the program uses, as an `import` names them.
    pub intrinsics: Vec<String>,
}

/// The list, in the order of SPEC.md §7.59.2.
pub fn list(done: Done) -> Vec<Faith> {
    let mut out = Vec::new();
    let faith = |link, what: &str, names: Vec<String>, until: &str| Faith {
        link,
        what: what.to_string(),
        names,
        until: until.to_string(),
    };
    if done.proofs > 0 && !done.certify {
        let plural = if done.proofs == 1 { "" } else { "s" };
        out.push(faith(
            Link::Solver,
            &format!("Z3's answers to {} proof{plural}", done.proofs),
            Vec::new(),
            "goes with --certify, which has Lean re-prove each",
        ));
    }
    for fact in &done.unproved_facts {
        out.push(faith(
            Link::Fact,
            fact,
            Vec::new(),
            "goes when Lean proves it",
        ));
    }
    if !done.ran_rules.is_empty() {
        out.push(if done.certify {
            faith(
                Link::Constants,
                "the rules of these constants, checked by running them, compiled and in Lean",
                done.ran_rules,
                "goes when they are proved",
            )
        } else {
            faith(
                Link::Constants,
                "the rules of these constants, checked by running them",
                done.ran_rules,
                "goes when they are proved; --certify runs them again in Lean",
            )
        });
    }
    if !done.intrinsics.is_empty() {
        out.push(faith(
            Link::Intrinsics,
            "the compiled code of these intrinsics, tested against the Lean reference",
            done.intrinsics,
            "goes when the code generator is proved",
        ));
    }
    out.push(faith(
        Link::Compiler,
        "the compiler's proof steps, and the formulas it gives the solver",
        Vec::new(),
        "goes when the compiler is proved",
    ));
    out.push(faith(
        Link::Host,
        "Wasmtime and the entia host, which run the compiled module",
        Vec::new(),
        "stays, like Lean's own kernel",
    ));
    out
}

/// The list as `entia build` prints it (SPEC.md §7.59.4).
pub fn text(faith: &[Faith]) -> String {
    let mut out = String::from("Taken on faith, not proved for this program:\n");
    for entry in faith {
        out.push_str(&format!("  {} ({})\n", entry.what, entry.until));
        let mut line = String::new();
        for (k, name) in entry.names.iter().enumerate() {
            let piece = if k + 1 < entry.names.len() {
                format!("{name},")
            } else {
                name.clone()
            };
            if !line.is_empty() && 4 + line.len() + 1 + piece.len() > 78 {
                out.push_str(&format!("    {line}\n"));
                line.clear();
            }
            if !line.is_empty() {
                line.push(' ');
            }
            line.push_str(&piece);
        }
        if !line.is_empty() {
            out.push_str(&format!("    {line}\n"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn done() -> Done {
        Done {
            proofs: 9,
            certify: false,
            unproved_facts: Vec::new(),
            ran_rules: Vec::new(),
            intrinsics: vec![
                "function length(String)".into(),
                "function trim(String)".into(),
            ],
        }
    }

    #[test]
    fn the_links_in_order() {
        let mut d = done();
        d.unproved_facts = vec!["a fact".into()];
        d.ran_rules = vec!["Int.limit".into()];
        let links: Vec<Link> = list(d).iter().map(|f| f.link).collect();
        assert_eq!(
            links,
            [
                Link::Solver,
                Link::Fact,
                Link::Constants,
                Link::Intrinsics,
                Link::Compiler,
                Link::Host
            ]
        );
    }

    #[test]
    fn certify_takes_the_solver_off() {
        let mut d = done();
        d.certify = true;
        assert!(list(d).iter().all(|f| f.link != Link::Solver));
    }

    #[test]
    fn printed() {
        let text = text(&list(done()));
        assert!(text.starts_with(
            "Taken on faith, not proved for this program:\n  Z3's answers to 9 proofs ("
        ));
        assert!(text.contains("\n    function length(String), function trim(String)\n"));
    }

    #[test]
    fn long_lists_wrap() {
        let mut d = done();
        d.intrinsics = (0..20).map(|k| format!("function f{k}(String)")).collect();
        let text = text(&list(d));
        assert!(text.lines().all(|l| l.len() <= 120));
        assert!(
            text.lines()
                .filter(|l| l.starts_with("    function"))
                .count()
                > 1
        );
    }
}
