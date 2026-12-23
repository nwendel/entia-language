//! Every fact the proofs assume that names a Lean theorem (`FACTS`, SPEC.md
//! §7.59.2) is proved: Lean finds the theorem in the built `proofs/` and
//! it rests on no `sorry`. A build lists a fact as taken on faith only
//! while it names none, so a name here that Lean does not prove would take
//! a fact off that list wrongly.
//!
//! Runs where the Lean proofs are built, as the differential tests do:
//! when `ENTIA_REF` is set (the `reference` step of `scripts/check.sh`).

use std::path::Path;
use std::process::Command;

#[test]
fn every_fact_named_theorem_is_proved() {
    let named: Vec<&str> = entia_prove::FACTS.iter().filter_map(|f| f.lean).collect();
    if std::env::var_os("ENTIA_REF").is_none() {
        eprintln!("ENTIA_REF not set: skipping the check of the facts' Lean theorems");
        return;
    }
    let proofs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../proofs");
    let file = std::env::temp_dir().join(format!("entia-facts-{}.lean", std::process::id()));
    let mut text = String::from("import Entia\n");
    for name in &named {
        text.push_str(&format!("#print axioms {name}\n"));
    }
    std::fs::write(&file, text).expect("the Lean file is written");
    let output = Command::new("lake")
        .args(["env", "lean"])
        .arg(&file)
        .current_dir(&proofs)
        .output()
        .expect("lake runs");
    let _ = std::fs::remove_file(&file);
    let said = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "Lean did not accept the facts' theorems:\n{said}"
    );
    for name in named {
        let line = said
            .lines()
            .find(|l| l.starts_with(&format!("'{name}' ")))
            .unwrap_or_else(|| panic!("Lean said nothing of `{name}`:\n{said}"));
        assert!(
            !line.contains("sorryAx"),
            "`{name}` rests on `sorry`: {line}"
        );
    }
}
