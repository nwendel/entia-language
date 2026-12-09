//! End-to-end checks of the `entia` command line (SPEC.md §8.1, §10.2).

use std::path::PathBuf;
use std::process::Command;

fn entia(args: &[&str]) -> (i32, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(args)
        .output()
        .expect("runs");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
    )
}

/// An empty program with the standard library (SPEC.md §1.5.5).
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("entia-cli-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("scratch dir");
    let (code, out) = entia(&["library", "add", "standard", dir.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}");
    dir
}

#[test]
fn usage_errors_exit_2() {
    assert_eq!(entia(&[]).0, 2);
    assert_eq!(entia(&["--executor"]).0, 2);
    assert_eq!(entia(&["--audit", "--executor", " ", "run", ".", "x"]).0, 2);
    assert_eq!(entia(&["build", "a", "b"]).0, 2);
    assert_eq!(entia(&["format", "--bogus"]).0, 2);
}

#[test]
fn help_and_version_exit_0() {
    let (code, out) = entia(&["help"]);
    assert_eq!(code, 0);
    assert!(out.contains("entia run <command>"), "{out}");
    let (code, out) = entia(&["--version"]);
    assert_eq!(code, 0);
    assert!(out.starts_with("entia "), "{out}");
}

fn entia_in(dir: &std::path::Path, args: &[&str]) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(args)
        .current_dir(dir)
        .output()
        .expect("runs");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// SPEC.md §1.2, §12.1: the folder defaults to the current one.
#[test]
fn the_current_folder_is_the_default() {
    let orders = PathBuf::from(example("orders"));
    let (code, out, _) = entia_in(&orders, &["check"]);
    assert_eq!(code, 0, "{out}");
    let (code, out, _) = entia_in(&orders, &["run", "shipOrder", "--compact"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains(r#""result":"ok""#), "{out}");
    // Without a command, the commands are listed.
    let (code, _, err) = entia_in(&orders, &["run"]);
    assert_eq!(code, 2);
    assert!(
        err.contains("cancelConfirmed, shipOrder, shipTooEarly"),
        "{err}"
    );
    let parent = orders.parent().unwrap();
    let (code, _, err) = entia_in(parent, &["run", "orders"]);
    assert_eq!(code, 2);
    assert!(err.contains("entia run orders cancelConfirmed"), "{err}");
    // `entia build` names the module after the folder.
    let dir = scratch("build-default");
    let copy = dir.join("shop");
    copy_tree(&orders, &copy);
    let (code, out, err) = entia_in(&copy, &["build"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.starts_with("wrote shop.wasm"), "{out}");
    assert!(copy.join("shop.wasm").exists());
    // A folder without .entia files says so instead of building nothing.
    let empty = scratch("build-empty");
    let (code, _, err) = entia_in(&empty, &["build"]);
    assert_eq!(code, 2);
    assert!(
        err.contains("no .entia files in the current folder"),
        "{err}"
    );
}

fn copy_tree(from: &std::path::Path, to: &std::path::Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let path = entry.unwrap().path();
        let target = to.join(path.file_name().unwrap());
        if path.is_dir() {
            copy_tree(&path, &target);
        } else {
            std::fs::copy(&path, &target).unwrap();
        }
    }
}

#[test]
fn check_reports_json_and_exit_code() {
    let dir = scratch("check");
    std::fs::write(dir.join("uses.entia"), "use standard.Decimal\n").unwrap();
    std::fs::write(
        dir.join("Money.value.entia"),
        "value Money {\n    amount: Decimel\n}\n",
    )
    .unwrap();
    let (code, out) = entia(&["check", dir.to_str().unwrap(), "--format", "json"]);
    assert_eq!(code, 1);
    assert!(out.contains("\"code\": \"E0201\""), "{out}");
    assert!(out.contains("\"text\": \"Decimal\""), "{out}");
    std::fs::write(
        dir.join("Money.value.entia"),
        "value Money {\n    amount: Decimal\n}\n",
    )
    .unwrap();
    assert_eq!(entia(&["check", dir.to_str().unwrap()]).0, 0);
}

#[test]
fn format_rewrites_and_check_mode_detects() {
    let dir = scratch("format");
    let file = dir.join("Money.value.entia");
    std::fs::write(&file, "value Money{amount:Decimal}").unwrap();
    let path = dir.to_str().unwrap();
    assert_eq!(entia(&["format", "--check", path]).0, 1);
    assert_eq!(entia(&["format", path]).0, 0);
    assert_eq!(
        std::fs::read_to_string(&file).unwrap(),
        "value Money {\n    amount: Decimal\n}\n"
    );
    assert_eq!(entia(&["format", "--check", path]).0, 0);
    std::fs::write(&file, "value Money { amount Decimal }").unwrap();
    let (code, out) = entia(&["format", path]);
    assert_eq!(code, 1);
    assert!(out.contains("E0100"), "{out}");
}

#[test]
fn check_reports_counterexample_and_core_exports_ir() {
    let dir = scratch("states");
    std::fs::write(
        dir.join("Task.aggregate.entia"),
        "aggregate Task {\n    lifecycle: state { Open {}, Done {} }\n    invariants { staysOpen: lifecycle is Open }\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Task.finish.action.entia"),
        "action Task.finish() {\n    lifecycle: Open -> Done\n}\n",
    )
    .unwrap();
    let path = dir.to_str().unwrap();
    let (code, out) = entia(&["check", path]);
    assert_eq!(code, 1);
    assert!(out.contains("error[E0300]"), "{out}");
    assert!(
        out.contains("    Task.finish { lifecycle: Open -> Done }"),
        "{out}"
    );
    let (code, out) = entia(&["core", path]);
    assert_eq!(code, 0);
    let ir: serde_json::Value = serde_json::from_str(&out).expect("Core IR is JSON");
    assert_eq!(ir["aggregates"][0]["actions"][0]["guard"]["lit"], true);
    assert_eq!(ir["aggregates"][0]["actions"][0]["name"], "finish");
    assert_eq!(
        ir["aggregates"][0]["actions"][0]["body"][0]["move"]["target"],
        1
    );
    assert_eq!(ir["aggregates"][0]["invariants"][0]["expr"]["is"][1][0], 0);
    assert_eq!(entia(&["--model-checker"]).0, 2);
    let (code, _) = entia(&["--model-checker", "/nonexistent/checker", "check", path]);
    assert_eq!(code, 2);
}

#[test]
fn fix_migrates_transitions_into_action_files() {
    let dir = scratch("fix");
    std::fs::create_dir_all(dir.join("work")).unwrap();
    std::fs::write(dir.join("work/uses.entia"), "use standard.String\n").unwrap();
    std::fs::write(
        dir.join("work/Task.aggregate.entia"),
        "aggregate Task {\n    lifecycle: state { Open {}, Done { note: String } }\n\n    transitions {\n        lifecycle: Open -> Done\n    }\n\n    invariants { open: lifecycle is Open | Done }\n}\n",
    )
    .unwrap();
    let path = dir.to_str().unwrap();
    let (code, out) = entia(&["check", path]);
    assert_eq!(code, 1);
    assert!(out.contains("error[E0220]"), "{out}");
    let (code, out) = entia(&["fix", path]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("migrated: work/Task.toDone.action.entia"),
        "{out}"
    );
    assert_eq!(
        std::fs::read_to_string(dir.join("work/Task.aggregate.entia")).unwrap(),
        "aggregate Task {\n    lifecycle: state {\n        Open {\n        }\n        Done {\n            note: String\n        }\n    }\n\n    invariants {\n        open: lifecycle is Open | Done\n    }\n}\n"
    );
    assert_eq!(
        std::fs::read_to_string(dir.join("work/Task.toDone.action.entia")).unwrap(),
        "action Task.toDone(note: String) {\n    lifecycle: Open -> Done {\n        note := note\n    }\n}\n"
    );
    assert_eq!(entia(&["check", path]).0, 0);
    // An existing file stops the migration before anything is written.
    std::fs::write(
        dir.join("work/Task.aggregate.entia"),
        "aggregate Task {\n    lifecycle: state { Open {}, Done {} }\n    transitions { lifecycle: Open -> Done }\n}\n",
    )
    .unwrap();
    let (code, _) = entia(&["fix", path]);
    assert_eq!(code, 2);
    assert!(
        std::fs::read_to_string(dir.join("work/Task.aggregate.entia"))
            .unwrap()
            .contains("transitions")
    );
}

fn example(name: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    dir.join(name).to_str().unwrap().to_string()
}

#[test]
fn run_prints_the_result_in_member_order() {
    let orders = example("orders");
    let (code, out) = entia(&["run", &orders, "shipOrder", "--compact"]);
    assert_eq!(code, 0, "{out}");
    // SPEC.md §12.4: the order of the members is fixed.
    assert!(
        out.starts_with(
            "{\"command\":\"shipOrder\",\"result\":\"ok\",\"aggregates\":[{\"aggregate\":\"Order\",\
             \"id\":\"Order/1\",\"number\":\"A-1001\",\"note\":\"call before delivery\",\"tags\":[\"web\",\"priority\"],\
             \"lines\":[{\"lineId\":\"L1\",\"quantity\":3,\"status\":{\"state\":\"Shipped\"}},"
        ),
        "{out}"
    );
    let (code, out) = entia(&["run", &orders, "shipTooEarly"]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.starts_with("{\n  \"command\": \"shipTooEarly\",\n  \"result\": \"failed\",\n  \"failure\": {\n    \"step\": 5,"),
        "{out}"
    );
    assert!(out.contains("\"aggregates\": []"), "{out}");
    assert_eq!(entia(&["run", &orders, "noSuchCommand"]).0, 2);
    assert_eq!(entia(&["run", &orders]).0, 2);
}

#[test]
fn run_refuses_a_rejected_program() {
    let dir = scratch("run-rejected");
    std::fs::write(
        dir.join("demo.command.entia"),
        "command demo() {\n    x.go()\n}\n",
    )
    .unwrap();
    let (code, out) = entia(&["run", dir.to_str().unwrap(), "demo"]);
    assert_eq!(code, 1);
    assert!(out.contains("E0240"), "{out}");
}

#[test]
fn build_writes_a_module() {
    let dir = scratch("build");
    let out = dir.join("orders.wasm");
    let (code, text) = entia(&["build", &example("orders"), "-o", out.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(
        text.contains("3 command(s): cancelConfirmed, shipOrder, shipTooEarly"),
        "{text}"
    );
    let module = std::fs::read(&out).unwrap();
    assert_eq!(&module[..4], b"\0asm");
}

#[test]
fn core_run_prints_the_run_form() {
    let (code, out) = entia(&["core", &example("orders"), "--run"]);
    assert_eq!(code, 0);
    assert!(out.contains("\"commands\""), "{out}");
    assert!(out.contains("\"guards\""), "{out}");
}

/// Regression (W1b review): a carriage return was printed as `\u000d`,
/// the reference executor prints `\r` (SPEC §12.4).
#[test]
fn run_escapes_strings_as_the_spec_says() {
    let dir = scratch("run-escapes");
    std::fs::write(dir.join("uses.entia"), "use standard.String\n").unwrap();
    std::fs::write(
        dir.join("B.aggregate.entia"),
        "aggregate B {\n    t: String\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("B.open.action.entia"),
        "action B.open(t: String) new {\n    t := t\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("c.command.entia"),
        "command c() {\n    let b := B.open(\"a\\u{d}b\\tc\\nd\\u{1f}e\\\"f\\\\g\")\n}\n",
    )
    .unwrap();
    let (code, out) = entia(&["run", dir.to_str().unwrap(), "c", "--compact"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains(r#""t":"a\rb\tc\nd\u001fe\"f\\g""#), "{out}");
}

/// SPEC.md §8.1: `entia format` without a path formats the current folder.
#[test]
fn format_defaults_to_the_current_folder() {
    let dir = scratch("format-default");
    std::fs::write(dir.join("Money.value.entia"), "value Money{amount:Decimal}").unwrap();
    let (code, _, _) = entia_in(&dir, &["format", "--check"]);
    assert_eq!(code, 1);
    let (code, _, _) = entia_in(&dir, &["format"]);
    assert_eq!(code, 0);
    let (code, _, _) = entia_in(&dir, &["format", "--check"]);
    assert_eq!(code, 0);
}

#[test]
fn run_runs_a_function_without_parameters() {
    let money = example("money");
    let (code, out) = entia(&["run", &money, "demoMoney", "--compact"]);
    assert_eq!(code, 0, "{out}");
    // SPEC.md §12.8: the order of the members is fixed.
    assert_eq!(
        out.trim_end(),
        "{\"function\":\"demoMoney\",\"result\":\"ok\",\"value\":{\"amount\":\"112.50\",\"currency\":\"SEK\"}}"
    );
    // A function with parameters is not an entry point.
    assert_eq!(entia(&["run", &money, "add"]).0, 2);
    let dir = scratch("run-overflow");
    std::fs::write(
        dir.join("uses.entia"),
        "use standard {\n    \"+\"\n    Int\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("tooBig.function.entia"),
        "function tooBig(): Int {\n    return 9223372036854775807 + 1\n}\n",
    )
    .unwrap();
    let (code, out) = entia(&["run", dir.to_str().unwrap(), "tooBig", "--compact"]);
    assert_eq!(code, 1, "{out}");
    assert_eq!(
        out.trim_end(),
        "{\"function\":\"tooBig\",\"result\":\"failed\",\"failure\":{\"name\":\"Overflow\"}}"
    );
}

/// SPEC.md §10.1: a proof error names its rule and gives the breaking
/// inputs as fields.
#[cfg(feature = "prover")]
#[test]
fn proof_errors_carry_rule_and_example() {
    let (code, out) = entia(&["check", &example("money-errors"), "--format", "json"]);
    assert_eq!(code, 1, "{out}");
    let compact: String = out.split_whitespace().collect();
    assert!(
        compact
            .contains("\"rule\":{\"kind\":\"requires\",\"name\":\"sameCurrency\",\"of\":\"add\"}"),
        "{out}"
    );
    assert!(
        compact.contains(
            "\"rule\":{\"kind\":\"invariant\",\"name\":\"notNegative\",\"of\":\"Money\"}"
        ),
        "{out}"
    );
    assert!(
        compact.contains("\"example\":[{\"name\":\"a.amount\",\"value\":\"0.0\"}"),
        "{out}"
    );
}

/// SPEC.md §1.5.5: `entia new` starts a program with the standard library;
/// `entia library add` refuses to overwrite it and `update` replaces it.
#[test]
fn new_and_library_write_the_standard_library() {
    let base = std::env::temp_dir().join(format!("entia-cli-new-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let shop = base.join("shop");
    let (code, out) = entia(&["new", shop.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}");
    let int = shop.join(".entia/libraries/standard/Int.value.entia");
    assert!(int.is_file());
    assert_eq!(entia(&["new", shop.to_str().unwrap()]).0, 2);
    let path = shop.to_str().unwrap();
    assert_eq!(entia(&["library", "add", "standard", path]).0, 2);
    assert_eq!(entia(&["library", "add", "payments", path]).0, 2);
    std::fs::write(&int, "intrinsic value Int {\n}\n// changed\n").unwrap();
    std::fs::write(shop.join("uses.entia"), "use standard.Int\n").unwrap();
    std::fs::write(
        shop.join("one.function.entia"),
        "function one(): Int {\n    return 1\n}\n",
    )
    .unwrap();
    let (code, out) = entia(&["check", path]);
    assert_eq!(code, 1);
    assert!(out.contains("error[E0266]"), "{out}");
    assert_eq!(entia(&["library", "update", "standard", path]).0, 0);
    assert_eq!(entia(&["check", path]).0, 0);
}

/// SPEC.md §1.5.4: `entia fix` adds the missing imports and removes the
/// unused ones.
#[test]
fn fix_adds_and_removes_imports() {
    let dir = scratch("fix-imports");
    std::fs::write(
        dir.join("one.function.entia"),
        "function one(): Int {\n    return 1 + 0\n}\n",
    )
    .unwrap();
    let path = dir.to_str().unwrap();
    let (code, out) = entia(&["check", path]);
    assert_eq!(code, 1);
    assert!(out.contains("error[E0262]"), "{out}");
    assert_eq!(entia(&["fix", path]).0, 0);
    assert_eq!(
        std::fs::read_to_string(dir.join("one.function.entia")).unwrap(),
        "use standard {\n    \"+\"\n    Int\n}\n\nfunction one(): Int {\n    return 1 + 0\n}\n"
    );
    assert_eq!(entia(&["check", path]).0, 0);
    std::fs::write(
        dir.join("one.function.entia"),
        "use standard {\n    \"+\"\n    Int\n}\n\nfunction one(): Int {\n    return 1\n}\n",
    )
    .unwrap();
    let (code, out) = entia(&["check", path]);
    assert_eq!(code, 1);
    assert!(out.contains("error[E0263]"), "{out}");
    assert_eq!(entia(&["fix", path]).0, 0);
    assert_eq!(
        std::fs::read_to_string(dir.join("one.function.entia")).unwrap(),
        "use standard.Int\n\nfunction one(): Int {\n    return 1\n}\n"
    );
    assert_eq!(entia(&["check", path]).0, 0);
}
