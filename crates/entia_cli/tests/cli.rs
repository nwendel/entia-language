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
/// Each call has its own folder: tests run at the same time, and two of
/// them may copy the same case.
fn scratch(name: &str) -> PathBuf {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let k = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("entia-cli-{name}-{}-{k}", std::process::id()));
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

/// What `run` gives and how long it took, with no other timed run beside it:
/// a budget is of the work, not of how many tests share the machine.
fn timed<T>(run: impl FnOnce() -> T) -> (T, std::time::Duration) {
    static ONE: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _one = ONE.lock().unwrap_or_else(|failed| failed.into_inner());
    let started = std::time::Instant::now();
    let given = run();
    (given, started.elapsed())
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
    // What the build takes on faith comes first (SPEC.md §7.59.1).
    assert!(
        out.starts_with("Taken on faith, not proved for this program:\n"),
        "{out}"
    );
    assert!(
        out.lines().last().unwrap().starts_with("wrote shop.wasm"),
        "{out}"
    );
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
    std::fs::write(
        dir.join("imports.entia"),
        "import standard {\n    value Decimal\n}\n",
    )
    .unwrap();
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
        dir.join("imports.entia"),
        "import standard {\n    value String\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Task.aggregate.entia"),
        "aggregate Task {\n    identity code: String\n    lifecycle: TaskLifecycle\n    invariants { staysOpen: lifecycle is Open }\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("TaskLifecycle.state.entia"),
        "state TaskLifecycle { start Open {}, Done {}, transitions { Open to Done } }\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Task.finish.action.entia"),
        "action Task.finish() {\n    self.lifecycle := Done\n}\n",
    )
    .unwrap();
    let path = dir.to_str().unwrap();
    let (code, out) = entia(&["check", path]);
    assert_eq!(code, 1);
    assert!(out.contains("error[E0300]"), "{out}");
    assert!(
        out.contains("    `task.finish()` { lifecycle: Open to Done }"),
        "{out}"
    );
    let (code, out) = entia(&["core", path]);
    assert_eq!(code, 0);
    let ir: serde_json::Value = serde_json::from_str(&out).expect("Core IR is JSON");
    let task = &ir["bodies"][0];
    assert_eq!(task["owner"], "Task");
    assert_eq!(task["actions"][0]["name"], "finish");
    assert_eq!(task["invariants"][0]["name"], "staysOpen");
    assert_eq!(task["invariants"][0]["data"], false);
}

/// What is not there has no parts, so an example shows none (SPEC.md §10.4): also
/// of a value that contains itself.
#[test]
fn an_example_shows_no_parts_of_what_is_none() {
    let dir = scratch("no-parts");
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    type Option\n    value Int\n    operator \">=\"(Int, Int)\n    operator \"<\"(Int, Int)\n    \
         operator \"or\"(Bool, Bool)\n}\n",
    );
    write(
        "Tree.value.entia",
        "value Tree {\n    n: Int\n    left: Option<Tree>\n\n    invariants {\n        \
         smaller: left is none or left.n < n\n    }\n}\n",
    );
    write(
        "f.function.Tree.Tree.entia",
        "function f(a: Tree, b: Tree): Int {\n    ensures {\n        more: result >= b.n\n    }\n\n    \
         if a.left is none {\n        return a.n\n    }\n    return b.n\n}\n",
    );
    let (code, out) = entia(&["check", dir.to_str().unwrap()]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("error[E0310]"), "{out}");
    assert!(out.contains("a.left is set = false"), "{out}");
    assert!(!out.contains("a.left.n"), "{out}");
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
             \"number\":\"A-1001\",\"note\":\"call before delivery\",\"tags\":[\"web\",\"priority\"],\
             \"lines\":[{\"lineId\":\"L1\",\"quantity\":3,\"status\":{\"state\":\"Shipped\"}},"
        ),
        "{out}"
    );
    let (code, out) = entia(&["run", &orders, "shipTooEarly", "false"]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.starts_with("{\n  \"command\": \"shipTooEarly\",\n  \"result\": \"failed\",\n  \"failure\": {\n    \"name\": \"NotPicked\"\n  }"),
        "{out}"
    );
    assert!(out.contains("\"aggregates\": []"), "{out}");
    assert_eq!(entia(&["run", &orders, "noSuchCommand"]).0, 2);
    assert_eq!(entia(&["run", &orders]).0, 2);
}

/// examples/stress has commands with and without a `uses` block. One
/// without runs although the module imports the host functions of the
/// others (they are never called).
#[test]
fn the_stress_example_runs_its_flows() {
    let stress = example("stress");
    let (code, out) = entia(&["check", &stress]);
    assert_eq!(code, 0, "{out}");
    for flow in [
        "placeOrder",
        "happyPath",
        "cancelPlaced",
        "cancelAuthorized",
        "refundInParts",
        "lostParcel",
        "paymentDeclined",
    ] {
        let (code, out) = entia(&["run", &stress, flow, "--compact"]);
        assert_eq!(code, 0, "{flow}: {out}");
    }
    for (flow, given, failure) in [
        ("outOfStock", "12", "OutOfStock"),
        ("cancelPaid", "true", "HoldsMoney"),
        ("shipUnpaid", "false", "NotPaid"),
        ("refundTooMuch", "1000", "MoreThanCaptured"),
    ] {
        let (code, out) = entia(&["run", &stress, flow, given, "--compact"]);
        assert_eq!(code, 1, "{flow}: {out}");
        assert!(
            out.contains(&format!("\"failure\":{{\"name\":\"{failure}\"")),
            "{flow}: {out}"
        );
    }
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
fn core_prints_the_run_form() {
    let (code, out) = entia(&["core", &example("orders")]);
    assert_eq!(code, 0);
    assert!(out.contains("\"commands\""), "{out}");
    assert!(out.contains("\"bodies\""), "{out}");
}

/// Regression (W1b review): a carriage return was printed as `\u000d`,
/// the reference executor prints `\r` (SPEC §12.4).
#[test]
fn run_escapes_strings_as_the_spec_says() {
    let dir = scratch("run-escapes");
    std::fs::write(
        dir.join("imports.entia"),
        "import standard {\n    value String\n}\n\nimport standard.entities {\n    type Identity\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("B.aggregate.entia"),
        "aggregate B {\n    identity k: String\n    t: String\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("B.open.constructor.entia"),
        "constructor B.open(k: Identity<B>, t: String) {\n    return B {\n        k := k\n        t := t\n    }\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("c.command.entia"),
        "command c() {\n    let b := B.open(\"k\", \"a\\u{d}b\\tc\\nd\\u{1f}e\\\"f\\\\g\")\n}\n",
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
        dir.join("imports.entia"),
        "import standard {\n    value Int\n    operator \"+\"(Int, Int)\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("tooBig.function.entia"),
        "function tooBig(): Int {\n    return grow(93000000000000)\n}\n",
    )
    .unwrap();
    // More rounds than the build reads through (SPEC.md §7.62.3).
    std::fs::write(
        dir.join("grow.function.Int.entia"),
        "function grow(n: Int): Int {\n    var x := n\n    for each i in 1 to 100000 {\n        x := x + n\n    }\n    return x\n}\n",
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
    std::fs::write(
        shop.join("imports.entia"),
        "import standard {\n    value Int\n}\n",
    )
    .unwrap();
    std::fs::write(
        shop.join("one.function.entia"),
        "function one(): Int {\n    return 1\n}\n",
    )
    .unwrap();
    assert_eq!(entia(&["library", "update", "standard", path]).0, 0);
    assert!(
        !std::fs::read_to_string(&int)
            .unwrap()
            .contains("// changed")
    );
    assert_eq!(entia(&["check", path]).0, 0);
}

/// SPEC.md §1.5.5: like `dotnet build` restoring packages, `entia check`,
/// `run` and `build` add `.entia/libraries/standard` when it is missing
/// and replace it when it is not the tool's, and say so on stderr.
#[test]
fn check_run_and_build_restore_the_standard_library() {
    let base = std::env::temp_dir().join(format!("entia-cli-restore-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    std::fs::write(
        base.join("imports.entia"),
        "import standard {\n    value Int\n}\n",
    )
    .unwrap();
    std::fs::write(
        base.join("one.function.entia"),
        "function one(): Int {\n    return 1\n}\n",
    )
    .unwrap();
    let path = base.to_str().unwrap();
    let standard = base.join(".entia/libraries/standard");
    let int = standard.join("Int.value.entia");
    let entia_err = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_entia"))
            .args(args)
            .output()
            .expect("runs");
        (
            output.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&output.stdout).into_owned(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    // Missing: added, and the JSON report on stdout stays JSON.
    let (code, out, err) = entia_err(&["check", path, "--format", "json"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(
        serde_json::from_str::<serde_json::Value>(&out).is_ok(),
        "{out}"
    );
    assert!(err.contains("added .entia"), "{err}");
    assert!(int.is_file());
    // Present: nothing said, nothing written.
    let (code, _, err) = entia_err(&["check", path]);
    assert_eq!(code, 0);
    assert!(!err.contains("standard"), "{err}");
    // Changed, or a file too many: replaced.
    std::fs::write(&int, "intrinsic value Int {\n}\n// changed\n").unwrap();
    std::fs::write(standard.join("extra.entia"), "value Extra {\n}\n").unwrap();
    let (code, out, err) = entia_err(&["check", path]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(err.contains("updated .entia"), "{err}");
    assert!(!std::fs::read_to_string(&int).unwrap().contains("changed"));
    assert!(!standard.join("extra.entia").exists());
    // Line endings of a Windows checkout (`\r\n`) are no difference.
    let crlf = std::fs::read_to_string(&int).unwrap().replace('\n', "\r\n");
    std::fs::write(&int, &crlf).unwrap();
    let (code, _, err) = entia_err(&["check", path]);
    assert_eq!(code, 0);
    assert!(!err.contains("standard"), "{err}");
    assert_eq!(std::fs::read_to_string(&int).unwrap(), crlf);
    // `build` and `run` restore too.
    std::fs::remove_dir_all(&standard).unwrap();
    let wasm = base.join("out.wasm");
    let (code, out, err) = entia_err(&["build", path, "-o", wasm.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(err.contains("added .entia"), "{err}");
    std::fs::remove_dir_all(&standard).unwrap();
    let (code, out, err) = entia_err(&["run", path, "one"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(err.contains("added .entia"), "{err}");
    assert!(int.is_file());
    let _ = std::fs::remove_dir_all(&base);
}

/// `--certify` without the Lean it needs stops with exit code 2 and says
/// how to get it (SPEC.md §7.48.3).
#[test]
fn certify_says_when_lean_is_missing() {
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(["check", &example("money"), "--certify"])
        .env("ENTIA_LEAN", "/nonexistent/lean")
        .output()
        .expect("runs");
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("--certify needs Lean 4.24.0"), "{stderr}");
}

/// A stand-in for Lean that says it is 4.24.0 and then does `on_proofs`
/// with the proofs it is given.
#[cfg(unix)]
fn fake_lean(name: &str, on_proofs: &str) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let path = std::env::temp_dir().join(format!("entia-fake-lean-{name}-{}", std::process::id()));
    std::fs::write(
        &path,
        format!(
            "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"Lean (version 4.24.0, test)\"; exit 0; fi\n\
             cat > /dev/null\n{on_proofs}\n"
        ),
    )
    .expect("write");
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    path
}

/// A conformance case's program, with the standard library, in a scratch
/// folder.
#[cfg(unix)]
fn case_program(case: &str) -> PathBuf {
    let dir = scratch(&case.replace('/', "-"));
    let from = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance")
        .join(case)
        .join("src");
    copy_tree(&from, &dir);
    dir
}

#[cfg(unix)]
fn certify_with(lean: &std::path::Path, dir: &std::path::Path) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(["check", dir.to_str().unwrap(), "--certify"])
        .env("ENTIA_LEAN", lean)
        .output()
        .expect("runs");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// Lean that stops before the end (a crash, here exit code 134 with
/// nothing printed) never lets a program through: the whole run fails
/// (SPEC.md §7.48.1).
#[cfg(unix)]
#[test]
fn certify_fails_when_lean_stops() {
    let lean = fake_lean("crash", "exit 134");
    let (code, out, err) = certify_with(&lean, &case_program("functions/ensures"));
    assert_eq!(code, 2, "{out}{err}");
    assert!(
        err.contains("Lean stopped before checking every proof"),
        "{err}"
    );
}

/// Lean that ends well but says nothing about the theorems re-checks none
/// of them: a proof counts only when Lean names the axioms it rests on. So
/// every obligation the solver proved comes back as `E0314`, from each
/// place that proves: functions, a function that ends, the steps of
/// actions and constructors. (A call in a command that always fails is a
/// rejection, and a rejected program is not re-checked, SPEC.md §7.16.4.)
#[cfg(unix)]
#[test]
fn certify_rechecks_every_kind_of_proof() {
    let lean = fake_lean("silent", "exit 0");
    let mut messages = String::new();
    for case in ["functions/ensures", "entities/data-invariants-proved"] {
        let (code, out, err) = certify_with(&lean, &case_program(case));
        assert_eq!(code, 1, "{out}{err}");
        messages.push_str(&out);
    }
    for kind in [
        "the solver proved the promise `bigger` of `grow`,",
        "the solver proved that `total` always ends,",
        "of `OrderLine`, after `Order.ship`,",
    ] {
        assert!(messages.contains(kind), "no E0314 for {kind}:\n{messages}");
    }
    assert!(
        !messages
            .lines()
            .any(|l| l.contains("error[") && !l.contains("E0314")),
        "{messages}"
    );
}

/// A function called with the same arguments in two rules of a value and
/// again in a function body is read once (SPEC.md §7.43.5): the theorems
/// Lean is given name one copy of its loop, not one per call. Before,
/// `found` of `first` in the questionnaire's `answeredValues` related three
/// copies, which made Lean's re-check of it go past its budget. The
/// stand-in for Lean keeps what it is given and checks nothing.
#[cfg(unix)]
#[test]
fn certify_reads_the_same_call_once() {
    use std::os::unix::fs::PermissionsExt;
    let dir = scratch("same-call-read-once-lean");
    let given = dir.join("given");
    std::fs::create_dir_all(&given).expect("folder");
    let lean = dir.join("lean.sh");
    std::fs::write(
        &lean,
        format!(
            "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"Lean (version 4.24.0, test)\"; exit 0; fi\n\
             cat > \"$(mktemp '{}/run.XXXXXX')\"\n",
            given.display()
        ),
    )
    .expect("write");
    std::fs::set_permissions(&lean, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    let program = case_program("functions/same-call-read-once-proved");
    let output = Command::new(env!("CARGO_BIN_EXE_entia"))
        .args(["check", program.to_str().unwrap(), "--certify"])
        .env("ENTIA_LEAN", &lean)
        .env("ENTIA_CACHE", dir.join("cache"))
        .output()
        .expect("runs");
    let out = String::from_utf8_lossy(&output.stdout);
    // Nothing is re-checked by the stand-in; every obligation was stated.
    assert!(out.contains("error[E0314]"), "{out}");
    let mut theorems = 0;
    for entry in std::fs::read_dir(&given).expect("readable") {
        let text = std::fs::read_to_string(entry.expect("entry").path()).expect("text");
        for theorem in text.split("\ntheorem ").skip(1) {
            theorems += 1;
            let mut families: Vec<&str> = theorem
                .match_indices("«rank ")
                .map(|(i, _)| {
                    let rest = &theorem[i..];
                    &rest[..rest.find('»').map_or(rest.len(), |e| e + '»'.len_utf8())]
                })
                .collect();
            families.sort_unstable();
            families.dedup();
            // Its rounds append where the question is asked; the other loop,
            // of `pickedOptions`, appends in every round.
            families.retain(|f| theorem.contains(&format!(".asked» ({f}")));
            assert!(
                families.len() <= 1,
                "copies of `askedQuestions`' loop {families:?} in:\ntheorem {theorem}"
            );
        }
    }
    assert!(theorems > 0, "Lean was given no theorem");
}

/// Lean that ends well but says nothing of the constants re-checks none of
/// them: each constant whose run checked its rules is `E0314` (SPEC.md
/// §7.42.6.3).
#[cfg(unix)]
#[test]
fn certify_rechecks_every_constant() {
    let lean = fake_lean("silent-constants", "exit 0");
    let (code, out, err) = certify_with(&lean, &case_program("constants/run-checks-proved"));
    assert_eq!(code, 1, "{out}{err}");
    // The case's six, and the two of the standard library it has.
    let names = [
        "Int.fine",
        "Int.usesFine",
        "Int.never",
        "Int.title",
        "Score.top",
        "Score.more",
        "Int.zero",
        "Decimal.zero",
    ];
    assert_eq!(
        out.lines()
            .filter(|l| l.contains("error[E0314] the run of `"))
            .count(),
        names.len(),
        "{out}"
    );
    for name in names {
        assert!(
            out.contains(&format!(
                "the run of `{name}` checked its rules, but Lean's reference run of it does not agree: Lean gave no answer"
            )),
            "no E0314 for {name}:\n{out}"
        );
    }
    assert!(
        !out.lines()
            .any(|l| l.contains("error[") && !l.contains("E0314")),
        "{out}"
    );
}

/// A loop whose literal numbers are too far apart to read round by round
/// (their difference does not fit in an `Int`) is read as for any numbers
/// (SPEC.md §7.42.6.1), not run round by round: a regression of N4, where
/// the difference wrapped and the check never ended. Not a conformance
/// case: Lean does not re-check that reading (`E0314` with `--certify`).
#[test]
fn loops_too_long_to_read_round_by_round() {
    let dir = scratch("huge-range");
    let files = [
        (
            "imports.entia",
            "import standard {\n    value Int\n    operator \"=\"(Item, Item)\n    operator \">=\"(Int, Int)\n}\n",
        ),
        (
            "Box.value.entia",
            "value Box {\n    size: Int\n\n    invariants {\n        found: inRange(size) >= 1\n    }\n}\n",
        ),
        (
            "inRange.function.Int.entia",
            "function inRange(size: Int): Int {\n    for each step in -9223372036854775807 to 9223372036854775807 {\n        if step = size {\n            return 1\n        }\n    }\n    return 0\n}\n",
        ),
        (
            "Box.five.constant.entia",
            "constant Box.five: Box := Box {\n    size := 5\n}\n",
        ),
    ];
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let (code, out) = entia(&["check", dir.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}");
}

/// The run of a constant that checks its rules has a budget (SPEC.md
/// §7.42.6.2): a rule whose loop would run over every `Int` is not run to
/// the end, the constant is proved as written instead, and what the
/// proof shows false or cannot show is reported as before.
#[test]
fn constants_too_long_to_run_are_proved() {
    let dir = scratch("too-long-to-run");
    let files = [
        (
            "imports.entia",
            "import standard {\n    value Int\n    operator \"=\"(Item, Item)\n    operator \">=\"(Int, Int)\n    operator \"and\"(Bool, Bool)\n}\n",
        ),
        (
            "Box.value.entia",
            "value Box {\n    size: Int\n\n    invariants {\n        found: inRange(size) >= 1 and size >= 6\n    }\n}\n",
        ),
        (
            "inRange.function.Int.entia",
            "function inRange(size: Int): Int {\n    for each step in -9223372036854775807 to 9223372036854775807 {\n        if step = size {\n            return 1\n        }\n    }\n    return 0\n}\n",
        ),
        (
            "Box.five.constant.entia",
            "constant Box.five: Box := Box {\n    size := 5\n}\n",
        ),
    ];
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let ((code, out), took) = timed(|| entia(&["check", dir.to_str().unwrap()]));
    assert_eq!(code, 1, "{out}");
    assert!(
        out.contains("Box.five.constant.entia:1:27: error[E0310]"),
        "{out}"
    );
    assert!(took < std::time::Duration::from_secs(60));
}

/// The search for a run names what each call leaves (SPEC.md §7.47.5): an
/// action with `if`s in `if`s in a loop is answered in moments. Before,
/// the terms were written out, 25 times longer with every call, and the
/// four calls looked at took over a minute.
#[test]
fn runs_of_an_action_with_many_ifs_are_searched_quickly() {
    let dir = scratch("run-many-ifs");
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/invariants/reach-run-many-ifs/src");
    for file in std::fs::read_dir(src).unwrap() {
        let file = file.unwrap();
        if file.file_type().unwrap().is_file() {
            std::fs::copy(file.path(), dir.join(file.file_name())).unwrap();
        }
    }
    let ((code, out), took) = timed(|| entia(&["check", dir.to_str().unwrap()]));
    assert_eq!(code, 1, "{out}");
    assert!(took < std::time::Duration::from_secs(30), "{:?}", took);
}

/// A place that no run comes to never fails (SPEC.md §7.62.1): items are
/// removed in a row, some of them again, each under an `if` that it is
/// there. That the last ones are not there any more takes a longer proof
/// than those of what fails had, and the `sum` after them was said to
/// always fail. Not a conformance case: Lean would read over a megabyte
/// to check these proofs again.
#[test]
fn nothing_is_said_to_fail_where_no_run_comes() {
    let dir = scratch("no-run-comes");
    let files = [
        (
            "Line.create.constructor.entia",
            r#"constructor Line.create(id: Identity<Line>, qty: Int) {
    return Line {
        id := id
        qty := qty
        max := qty
    }
}
"#,
        ),
        (
            "Line.drop.deletion.entia",
            r#"deletion Line.drop() {
}
"#,
        ),
        (
            "Line.entity.entia",
            r#"entity Line {
    identity id: Int
    qty: Int
    max: Int
}
"#,
        ),
        (
            "Order.add.action.entia",
            r#"action Order.add(line: Line) {
    requires {
        new: self.lines |> all(lambda l => l.id /= line.id)
    }

    self.lines.append(line)
    self.recount()
}
"#,
        ),
        (
            "Order.aggregate.entia",
            r#"aggregate Order {
    identity key: String
    total: Int
    lines: List<Line>
}
"#,
        ),
        (
            "Order.create.constructor.entia",
            r#"constructor Order.create(key: Identity<Order>) {
    return Order {
        key := key
        total := 0
        lines := []
    }
}
"#,
        ),
        (
            "Order.recount.action.entia",
            r#"action Order.recount() {
    self.total := self.lines |> sum(lambda l => l.qty)
}
"#,
        ),
        (
            "Order.remove.action.entia",
            r#"action Order.remove(k: Identity<Line>) {
    if self.lines |> any(lambda l => l.id = k) {
        self.lines[k].drop()
        self.recount()
    }
}
"#,
        ),
        (
            "Order.removeThree.action.entia",
            r#"action Order.removeThree(k: Identity<Line>, m: Identity<Line>, n: Identity<Line>) {
    self.removeTwo(k, m)
    self.removeTwo(m, n)
    self.removeTwo(n, k)
}
"#,
        ),
        (
            "Order.removeTwo.action.entia",
            r#"action Order.removeTwo(k: Identity<Line>, m: Identity<Line>) {
    self.remove(k)
    self.remove(m)
}
"#,
        ),
        (
            "imports.entia",
            r#"import standard {
    value Int
    value String
    operator "/="(Item, Item)
    operator "="(Item, Item)
}

import standard.collections {
    type List
    function all(List, function)
    function any(List, function)
    function sum(List, function)
}

import standard.entities {
    type Identity
}
"#,
        ),
    ];
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let (code, out) = entia(&["check", dir.to_str().unwrap()]);
    assert_eq!((code, out.trim()), (0, "accepted: 0 diagnostic(s)"));
}

/// A list built round by round is named each round (SPEC.md §7.42.6.1,
/// Y2a): a plain-Entia `distinct` (append when not contained) read on a
/// constant of 80 keys is proved in moments. Before, a list that might
/// have been appended to doubled each round, and 14 keys ran out of
/// memory.
#[test]
fn lists_built_round_by_round_stay_small() {
    let dir = scratch("built-lists");
    let entries: Vec<String> = (1..=80)
        .map(|k| format!("        Entry {{\n            key := \"k{k}\"\n            text := \"t{k}\"\n        }}"))
        .collect();
    let constant = format!(
        "constant Translation.english := Translation {{\n    texts := [\n{}\n    ]\n}}\n",
        entries.join(",\n")
    );
    let files = [
        (
            "imports.entia",
            "import standard {\n    value Int\n    value String\n    operator \"=\"(Item, Item)\n    operator \"not\"(Bool)\n}\n\nimport standard.collections {\n    type List\n    function append(List, Item)\n    function contains(List, Item)\n    function count(List)\n    function select(List, function)\n}\n",
        ),
        (
            "Entry.value.entia",
            "value Entry {\n    key: String\n    text: String\n}\n",
        ),
        (
            "Translation.value.entia",
            "value Translation {\n    texts: List<Entry>\n}\n",
        ),
        ("Translation.english.constant.entia", constant.as_str()),
        (
            "distinct.function.List.entia",
            "function distinct(items: List<String>): List<String> {\n    var seen: List<String> := []\n    for each item in items {\n        if not (seen |> contains(item)) {\n            seen := seen |> append(item)\n        }\n    }\n    return seen\n}\n",
        ),
        (
            "keysOnce.function.Int.entia",
            "function keysOnce(n: Int): Int {\n    requires {\n        once: count(Translation.english.texts |> select(lambda entry => entry.key) |> distinct()) = count(Translation.english.texts)\n    }\n\n    return n\n}\n",
        ),
        (
            "main.function.entia",
            "function main(): Int {\n    return keysOnce(1)\n}\n",
        ),
    ];
    for (name, text) in files {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let ((code, out), took) = timed(|| entia(&["check", dir.to_str().unwrap()]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(30), "{:?}", took);
}

/// `entia` in `dir` with the environment variable `ENTIA_PROGRESS` set to
/// `progress`, or without it: (code, stdout, stderr).
fn entia_progress(
    dir: &std::path::Path,
    args: &[&str],
    progress: Option<&str>,
) -> (i32, String, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_entia"));
    command.args(args).current_dir(dir);
    match progress {
        Some(value) => command.env("ENTIA_PROGRESS", value),
        None => command.env_remove("ENTIA_PROGRESS"),
    };
    let output = command.output().expect("runs");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// SPEC.md §12.1.1: a line on stderr says what the tool does, and it is
/// taken away before the output; stdout is the same with or without it.
#[test]
fn the_tool_shows_what_it_is_doing() {
    let orders = PathBuf::from(example("orders"));
    let plain = entia_progress(&orders, &["run", "shipOrder", "--compact"], None);
    assert_eq!(plain.0, 0, "{}", plain.2);
    // Not a terminal: no line.
    assert!(!plain.2.contains("Checking"), "{}", plain.2);
    let shown = entia_progress(&orders, &["run", "shipOrder", "--compact"], Some("always"));
    assert_eq!(shown.0, 0, "{}", shown.2);
    assert_eq!(shown.1, plain.1);
    assert!(shown.2.starts_with("\rChecking... "), "{:?}", shown.2);
    assert!(shown.2.contains("\rCompiling... "), "{:?}", shown.2);
    // Taken away: the last thing on stderr blanks the line and goes back.
    assert!(shown.2.ends_with(" \r"), "{:?}", shown.2);
    let never = entia_progress(&orders, &["check"], Some("never"));
    assert_eq!(never.0, 0, "{}", never.1);
    assert!(never.2.is_empty(), "{:?}", never.2);
    // `entia check` shows it too, and the proofs say how far they are.
    let dir = scratch("progress");
    std::fs::write(
        dir.join("imports.entia"),
        "import standard {\n    value Int\n    operator \">=\"(Int, Int)\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("same.function.Int.entia"),
        "function same(n: Int): Int {\n    requires {\n        notNegative: n >= 0\n    }\n\n    return n\n}\n",
    )
    .unwrap();
    let (code, out, err) = entia_progress(&dir, &["check"], Some("always"));
    assert_eq!(code, 0, "{out}{err}");
    assert!(err.contains("\rProving "), "{err:?}");
    assert!(err.ends_with(" \r"), "{err:?}");
    assert!(!out.contains('\r'), "{out:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// SPEC.md §12.1.1: Ctrl+C stops the tool while it proves. The solver
/// used to catch it, give up the one proof it was on and go on.
#[cfg(unix)]
#[test]
fn ctrl_c_stops_the_proofs() {
    use std::os::unix::process::ExitStatusExt;
    let dir = scratch("ctrl-c");
    std::fs::write(
        dir.join("imports.entia"),
        "import standard {\n    value Int\n    value Bool\n    operator \"+\"(Int, Int)\n    \
         operator \"*\"(Int, Int)\n    operator \">\"(Int, Int)\n    operator \"=\"(Item, Item)\n    \
         operator \"and\"(Bool, Bool)\n    operator \"not\"(Bool)\n}\n",
    )
    .unwrap();
    // Proofs the solver works on until its budget runs out (each about
    // half a second): enough of them to be proving at any machine's speed.
    for k in 0..40 {
        std::fs::write(
            dir.join(format!("cube{k}.function.Int.Int.Int.entia")),
            format!(
                "function cube{k}(x: Int, y: Int, z: Int): Bool {{\n    requires {{\n        \
                 positive: x > 0 and y > 0 and z > 0\n    }}\n    ensures {{\n        \
                 fermat: result\n    }}\n\n    return not (x * x * x + y * y * y = z * z * z)\n}}\n"
            ),
        )
        .unwrap();
    }
    let mut child = Command::new(env!("CARGO_BIN_EXE_entia"))
        .arg("check")
        .current_dir(&dir)
        .env("ENTIA_PROGRESS", "always")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("runs");
    // Ctrl+C only once the solver works: before, it always stopped the tool.
    let mut err = child.stderr.take().expect("piped");
    let mut seen = Vec::new();
    let mut byte = [0u8; 1];
    while !String::from_utf8_lossy(&seen).contains("Proving") {
        use std::io::Read;
        assert_eq!(err.read(&mut byte).expect("reads"), 1, "no proofs began");
        seen.push(byte[0]);
    }
    std::thread::sleep(std::time::Duration::from_millis(200));
    let sent = Command::new("kill")
        .args(["-INT", &child.id().to_string()])
        .status()
        .expect("kill runs");
    assert!(sent.success());
    let started = std::time::Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("waits") {
            break status;
        }
        if started.elapsed() > std::time::Duration::from_secs(5) {
            let _ = child.kill();
            panic!("entia check went on after Ctrl+C");
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    // Stopped by the signal, not finished with a report.
    assert_eq!(status.signal(), Some(2), "{status:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.62): looking for what
/// always fails takes no longer than a few questions, however many branches
/// a body has.
#[test]
fn many_branches_stay_within_budget() {
    let dir = scratch("many-branches");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    value Int\n    operator \"+\"(Int, Int)\n    operator \"<\"(Int, \
         Int)\n    operator \"=\"(Item, Item)\n}\n"
            .to_string(),
    );
    let changes: String = (0..200)
        .map(|k| format!("    if x < {k} {{\n        x := x + n\n    }}\n"))
        .collect();
    write(
        "changes.function.Int.entia",
        format!("function changes(n: Int): Int {{\n    var x := n\n{changes}    return x\n}}\n"),
    );
    let returns: String = (0..200)
        .map(|k| format!("    if n = {k} {{\n        return n + {k}\n    }}\n"))
        .collect();
    write(
        "returns.function.Int.entia",
        format!("function returns(n: Int): Int {{\n{returns}    return 1\n}}\n"),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(10), "{:?}", took);
}

/// The same where the body reads a list: each question the solver gives up on
/// is asked of a new one, so there is an end to how many are asked.
#[test]
fn many_branches_after_a_list_stay_within_budget() {
    let dir = scratch("many-branches-list");
    std::fs::write(
        dir.join("imports.entia"),
        "import standard {\n    value Int\n    operator \"+\"(Int, Int)\n    operator \"<\"(Int, \
         Int)\n}\n\nimport standard.collections {\n    type List\n    function where(List, \
         function)\n    function count(List)\n}\n",
    )
    .unwrap();
    let changes: String = (0..200)
        .map(|k| format!("    if x < {k} {{\n        x := x + n\n    }}\n"))
        .collect();
    std::fs::write(
        dir.join("changes.function.List.Int.entia"),
        format!(
            "function changes(xs: List<Int>, n: Int): Int {{\n    let kept := xs |> \
             where(lambda x => n < x)\n    var x := count(kept)\n{changes}    return x\n}}\n"
        ),
    )
    .unwrap();
    let started = std::time::Instant::now();
    let (code, out, _) = entia_in(&dir, &["check"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        started.elapsed() < std::time::Duration::from_secs(25),
        "{:?}",
        started.elapsed()
    );
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.28.2): that two orders of a
/// store are not the same is asked for each pair of names, and for each order
/// that a called command changes, however many calls it takes to reach them.
/// Where there are too many calls the program is refused without asking about
/// each.
#[test]
fn many_orders_apart_stay_within_budget() {
    let dir = scratch("many-orders-apart");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    let uses = "    uses {\n        MemoryDb\n    }\n\n";
    write(
        "imports.entia",
        "import standard {\n    value Int\n    operator \"*\"(Int, Int)\n    operator \"+\"(Int, \
         Int)\n    operator \"<\"(Int, Int)\n}\nimport standard.entities {\n    type \
         Identity\n}\nimport standard.storage {\n    effect MemoryDb\n}\n"
            .to_string(),
    );
    write(
        "Order.aggregate.entia",
        "aggregate Order {\n    identity number: Int\n    total: Int\n}\n".to_string(),
    );
    write(
        "Order.add.action.entia",
        "action Order.add() {\n    self.total := self.total + 1\n}\n".to_string(),
    );
    write(
        "oid.function.Int.entia",
        "function oid(n: Int): Identity<Order> {\n    return Identity<Order> { value := n }\n}\n"
            .to_string(),
    );
    // Every pair of 40 names, told apart by their numbers.
    let gets: String = (0..40)
        .map(|k| format!("    let o{k} := MemoryDb.get(oid(id.value + {k}))\n"))
        .collect();
    let adds: String = (0..40).map(|k| format!("    o{k}.add()\n")).collect();
    write(
        "names.command.entia",
        format!("command names(id: Identity<Order>) {{\n{uses}{gets}{adds}}}\n"),
    );
    // 2 to the power of 8 calls, told apart by a test, and of 11: too many.
    write(
        "m1.command.entia",
        format!(
            "command m1(id: Identity<Order>) {{\n{uses}    let o := MemoryDb.get(id)\n    if \
             id.value < 5000 {{\n        o.add()\n    }}\n}}\n"
        ),
    );
    for k in 2..=12 {
        write(
            &format!("m{k}.command.entia"),
            format!(
                "command m{k}(id: Identity<Order>) {{\n{uses}    m{0}(id)\n    m{0}(oid(id.value * \
                 3 + {1}))\n}}\n",
                k - 1,
                1 << k
            ),
        );
    }
    let calls = |k: usize| {
        format!(
            "command calls(): Int {{\n{uses}    let order := MemoryDb.get(oid(5000))\n    \
             m{k}(oid(0))\n    return order.total\n}}\n"
        )
    };
    for (k, accepted) in [(9, true), (12, false)] {
        write("calls.command.entia", calls(k));
        let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
        assert_eq!(code == 0, accepted, "{out}");
        assert_eq!(
            out.matches("error[").count(),
            1 - usize::from(accepted),
            "{out}"
        );
        assert!(took < std::time::Duration::from_secs(20), "{:?}", took);
    }
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.61.3): a body that sets very
/// many places, each to a value of several parts, is read about as fast as one
/// that tells nothing.
#[test]
fn many_set_places_stay_within_budget() {
    let dir = scratch("many-set-places");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    type Option\n    value Int\n}\n".to_string(),
    );
    write("Cash.value.entia", "value Cash\n".to_string());
    write(
        "Card.value.entia",
        "value Card {\n    number: Int\n    exp: Option<Int>\n}\n".to_string(),
    );
    write(
        "Payment.value.entia",
        "value Payment is Cash or Card\n".to_string(),
    );
    write(
        "Box.value.entia",
        "value Box {\n    of: Option<Int>\n    pay: Payment\n}\n".to_string(),
    );
    let places: String = (0..300)
        .map(|k| {
            format!(
                "    let v{k} := Box {{ of := {k}, pay := Card {{ number := 3, exp := 4 }} }}\n    \
                 s := v{k}.of else 2\n"
            )
        })
        .collect();
    write(
        "f.function.entia",
        format!("function f(): Int {{\n    var s := 0\n{places}    return s\n}}\n"),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(5), "{:?}", took);
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.65.4): loops down the children of
/// the children of a tree, eight in one another, take no time that grows by a factor
/// for each: with a promise that is true, and with one that is false.
#[test]
fn loops_down_a_tree_stay_within_budget() {
    let dir = scratch("loops-down-a-tree");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    value Int\n    operator \"<\"(Int, Int)\n    operator \">=\"(Int, Int)\n    \
         operator \"or\"(Bool, Bool)\n}\n\nimport standard.collections {\n    type List\n    \
         function all(List, function)\n}\n"
            .to_string(),
    );
    write(
        "Tree.value.entia",
        "value Tree {\n    n: Int\n    children: List<Tree>\n\n    invariants {\n        \
         smaller: children |> all(lambda child => child.n < n)\n    }\n}\n"
            .to_string(),
    );
    let deep = 8;
    let into: String = (1..=deep)
        .map(|k| format!("for each v{k} in v{}.children {{\n", k - 1))
        .collect();
    let out = "}\n".repeat(deep);
    let body = |promise: &str| {
        format!(
            "function f(v0: Tree): Int {{\n    ensures {{\n        r: {promise}\n    }}\n\n\
             {into}return v{deep}.n\n{out}    return 0\n}}\n"
        )
    };
    write("f.function.Tree.entia", body("result >= 0 or result < 1"));
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(10), "{:?}", took);
    write("f.function.Tree.entia", body("result >= 1 or result < 0"));
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("error[E0310]"), "{out}");
    assert!(took < std::time::Duration::from_secs(30), "{:?}", took);
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.12.3): a state is set to one of
/// very many, which only the run knows, line after line, and it takes little
/// more than one that is written there.
#[test]
fn states_from_values_stay_within_budget() {
    let dir = scratch("states-from-values");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    let states: Vec<String> = (0..8).map(|k| format!("S{k}")).collect();
    let each = |line: &dyn Fn(&String) -> String| states.iter().map(line).collect::<String>();
    write(
        "imports.entia",
        "import standard {\n    value Int\n    value String\n}\nimport standard.collections {\n    \
         type List\n}\nimport standard.entities {\n    type Identity\n}\n"
            .to_string(),
    );
    write(
        "Life.state.entia",
        format!(
            "state Life {{\n{}\n    transitions {{\n{}    }}\n}}\n",
            each(&|s| format!("    start {s} {{\n        a: Int\n    }}\n")),
            each(&|s| format!("        {} to {s}\n", states.join(" or "))),
        ),
    );
    write(
        "Line.entity.entia",
        "entity Line {\n    identity id: String\n    life: Life\n}\n".to_string(),
    );
    write(
        "Order.aggregate.entia",
        "aggregate Order {\n    identity id: String\n    life: Life\n    other: Life\n    \
         lines: List<Line>\n}\n"
            .to_string(),
    );
    write(
        "Order.create.constructor.entia",
        "constructor Order.create(id: Identity<Order>, life: Life, other: Life) {\n    return \
         Order {\n        id := id\n        life := life\n        other := other\n        \
         lines := []\n    }\n}\n"
            .to_string(),
    );
    // One of eight in each of eight dimensions: 16,777,216 ways to start.
    let every = |line: &dyn Fn(usize) -> String| (0..8).map(line).collect::<String>();
    write(
        "Wide.aggregate.entia",
        format!(
            "aggregate Wide {{\n    identity id: String\n{}}}\n",
            every(&|k| format!("    d{k}: Life\n")),
        ),
    );
    write(
        "Wide.create.constructor.entia",
        format!(
            "constructor Wide.create(id: Identity<Wide>{}) {{\n    return Wide {{\n        id := \
             id\n{}    }}\n}}\n",
            every(&|k| format!(", d{k}: Life")),
            every(&|k| format!("        d{k} := d{k}\n")),
        ),
    );
    write(
        "Order.set.action.entia",
        format!(
            "action Order.set(to: Life) {{\n    var kept := self.life\n{}}}\n",
            "    kept := self.life\n    self.life := to\n    self.life, self.other := kept, \
             self.life\n    for each line in self.lines {\n        line.life := kept\n    }\n"
                .repeat(2),
        ),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(5), "{:?}", took);
}

/// Performance budget (PLAN.md rule 5): what the rounds of a loop leave known
/// is found by reading them again, which adds up over loops in loops and does
/// not multiply (SPEC.md §7.61.3): twelve deep, where each loop loses
/// something, and forty names that each pass on what the next one lost. Both are
/// refused, as the last line reads what is lost, so the proofs are not timed.
#[test]
fn loops_that_forget_stay_within_budget() {
    let dir = scratch("loops-that-forget");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    type Option\n    value Int\n}\n".to_string(),
    );
    let names = |n: usize| -> String {
        (0..n)
            .map(|k| format!("    var v{k}: Option<Int> := 1\n"))
            .collect()
    };
    let mut deep = String::new();
    for k in 0..12 {
        deep += &format!("for each i{k} in 1 to 2 {{\n");
    }
    for k in 0..12 {
        let lost = if k == 11 { "v12 := none\n" } else { "" };
        deep += &format!("v{k} := v{}\n{lost}}}\n", k + 1);
    }
    write(
        "deep.function.entia",
        format!(
            "function deep(): Int {{\n{}{deep}    return v0\n}}\n",
            names(13)
        ),
    );
    let passed: String = (0..39)
        .map(|k| format!("        v{k} := v{}\n", k + 1))
        .collect();
    write(
        "passed.function.entia",
        format!(
            "function passed(): Int {{\n{}    for each i in 1 to 9 {{\n{passed}        \
             v39 := none\n    }}\n    return v0\n}}\n",
            names(40)
        ),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    assert_eq!(out.matches("E0226").count(), 2, "{out}");
    assert!(took < std::time::Duration::from_secs(5), "{:?}", took);
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.46.21): what loops in each
/// other leave is found by reading the inner ones once for each thing that is
/// asked, not once more for each name that changes: sixteen deep, each passing on
/// what the one around it set; and calls in each other, each given a list of what
/// the one in it gives, fourteen deep.
#[test]
fn loops_in_each_other_stay_within_budget() {
    let dir = scratch("loops-in-each-other");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    value Bool\n    value Int\n    operator \"+\"(Int, Int)\n    operator \">\"(Int, Int)\n    operator \">=\"(Int, Int)\n    operator \"=\"(Item, \
         Item)\n}\nimport standard.collections {\n    type List\n    function append(List, Item)\n    function count(List)\n}\n"
            .to_string(),
    );
    let names: String = (0..17).map(|k| format!("    var v{k} := {k}\n")).collect();
    let mut deep = String::new();
    for k in 0..16 {
        deep += &format!("for each i{k} in 1 to n {{\n");
    }
    for k in 0..16 {
        deep += &format!("v{k} := v{}\n}}\n", k + 1);
    }
    write(
        "deep.function.Int.entia",
        format!("function deep(n: Int): Int {{\n{names}{deep}    return v0\n}}\n"),
    );
    write(
        "highest.function.List.entia",
        "function highest(marks: List<Int>): Int {\n    var top := 0\n    for each mark in marks \
         {\n        if mark > top {\n            top := mark\n        }\n    }\n    return \
         top\n}\n"
            .to_string(),
    );
    let calls = format!("{}3{}", "highest([".repeat(14), "])".repeat(14));
    write(
        "same.function.entia",
        format!(
            "function same(): Bool {{\n    ensures {{\n        so: result\n    }}\n\n    return {calls} = \
             {calls}\n}}\n"
        ),
    );
    // Seven lists, each the next one with one item more; and five numbers, each with the
    // next one added, whose examples are not run for long.
    let nested = |depth: usize, line: &dyn Fn(usize) -> String| {
        let rounds: String = (0..depth)
            .map(|k| format!("for each i{k} in 1 to n {{\n"))
            .collect();
        let ends: String = (0..depth).map(|k| format!("{}\n}}\n", line(k))).collect();
        rounds + &ends
    };
    let names = |depth: usize, is: &str| -> String {
        (0..=depth).map(|k| format!("    var v{k}{is}\n")).collect()
    };
    write(
        "lists.function.Int.entia",
        format!(
            "function lists(n: Int): Int {{\n    ensures {{\n        so: result >= 0\n    }}\n\n{}{}    \
             return count(v0)\n}}\n",
            names(7, ": List<Int> := []"),
            nested(7, &|k| format!("v{k} := v{} |> append(n)", k + 1))
        ),
    );
    write(
        "added.function.Int.entia",
        format!(
            "function added(n: Int): Int {{\n    ensures {{\n        so: result >= 0\n    }}\n\n{}{}    \
             return v0\n}}\n",
            names(5, " := 0"),
            nested(5, &|k| format!("v{} := v{} + v{} + 1", 4 - k, 4 - k, 5 - k))
        ),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(10), "{:?}", took);
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.46.25): what a lambda needs takes
/// about as long to prove as the same in a `for each`. A lambda that is not right for
/// anything it may be given is not searched for a proof of that first.
#[test]
fn lambdas_take_no_longer_than_loops() {
    const PICKS: &str = "products |> any(lambda product =>\n            product.key = line.product \
         and product.choices |> any(lambda choice => choice.key = line.choice))";
    let once = "once: products |> areUnique(lambda product => product.key)";
    let check = |name: &str, uses: &str, knows: bool, body: fn(usize) -> String| {
        let dir = scratch(name);
        let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
        write(
            "imports.entia",
            &format!(
                "import standard {{\n    value Bool\n    value Int\n    value String\n    \
                 operator \"and\"(Bool, Bool)\n    operator \"=\"(Item, Item)\n    \
                 operator \"+\"(Int, Int)\n}}\n\nimport standard.collections {{\n    \
                 type List\n    function allPaired(List, List, function)\n    \
                 function any(List, function)\n    function areUnique(List, function)\n    \
                 function first(List, function)\n    function {uses}\n}}\n"
            ),
        );
        write(
            "Choice.value.entia",
            "value Choice {\n    key: String\n    price: Int\n}\n",
        );
        write(
            "Product.value.entia",
            "value Product {\n    key: String\n    choices: List<Choice>\n}\n",
        );
        write(
            "Line.value.entia",
            "value Line {\n    product: String\n    choice: String\n}\n",
        );
        write(
            "eachPicksOne.function.List.List.entia",
            "function eachPicksOne(products: List<Product>, lines: List<Line>): Bool {\n    \
             return products |> allPaired(lines, lambda product, line =>\n        \
             product.key = line.product and product.choices |> any(lambda choice => \
             choice.key = line.choice))\n}\n",
        );
        write(
            "priceOf.function.List.Line.entia",
            &format!(
                "function priceOf(products: List<Product>, line: Line): Int {{\n    requires {{\n        \
                 isChoice: {PICKS}\n        {once}\n    }}\n\n    \
                 let product := products |> first(lambda product => product.key = line.product)\n    \
                 let choice := product.choices |> first(lambda choice => choice.key = line.choice)\n    \
                 return choice.price\n}}\n"
            ),
        );
        let picks = match knows {
            true => "        eachPicksOne: eachPicksOne(products, lines)\n",
            false => "",
        };
        for k in 0..24 {
            write(
                &format!("pricesOf{k}.function.List.List.entia"),
                &format!(
                    "function pricesOf{k}(products: List<Product>, lines: List<Line>): List<Int> {{\n    \
                     requires {{\n{picks}        {once}\n    }}\n\n{}}}\n",
                    body(k)
                ),
            );
        }
        let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
        assert_eq!(code, i32::from(!knows), "{out}");
        took
    };
    let in_loops = |k| {
        format!(
            "    var out: List<Int> := []\n    for each line in lines {{\n        \
             out := out |> append(priceOf(products, line) + {k})\n    }}\n    return out\n"
        )
    };
    let in_lambdas =
        |k| format!("    return lines |> select(lambda line => priceOf(products, line) + {k})\n");
    // Also where what it needs is not known, and the program is refused.
    for (knows, name) in [(true, "right"), (false, "wrong")] {
        let uses = "append(List, Item)";
        let loops = check(&format!("{name}-in-loops"), uses, knows, in_loops);
        let uses = "select(List, function)";
        let lambdas = check(&format!("{name}-in-lambdas"), uses, knows, in_lambdas);
        let allowed = loops * 2 + std::time::Duration::from_secs(1);
        assert!(lambdas < allowed, "{name}: {lambdas:?}, {loops:?} in loops");
    }
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.46.11): what a long body
/// leaves grows with its length, not with the ways through it, also where
/// every line reads what the one above it left.
#[test]
fn long_bodies_stay_within_budget() {
    let dir = scratch("long-bodies");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    value Int\n    value String\n    operator \"+\"(Int, Int)\n    \
         operator \">\"(Int, Int)\n    operator \">=\"(Int, Int)\n    \
         operator \"<\"(Int, Int)\n}\n\nimport standard.entities {\n    type Identity\n}\n"
            .to_string(),
    );
    write(
        "Counter.aggregate.entia",
        "aggregate Counter {\n    identity key: String\n    total: Int\n\n    invariants {\n        \
         positive: total >= 0\n    }\n}\n"
            .to_string(),
    );
    write(
        "Counter.create.constructor.entia",
        "constructor Counter.create(key: Identity<Counter>) {\n    return Counter {\n        \
         key := key\n        total := 0\n    }\n}\n"
            .to_string(),
    );
    let lines: String = (0..40)
        .map(|n| {
            format!(
                "    if self.total > {n} {{\n        self.total := self.total + self.total + {n}\n    }} else {{\n        \
                 self.total := self.total + size\n    }}\n"
            )
        })
        .collect();
    write(
        "Counter.grow.action.entia",
        format!(
            "action Counter.grow(size: Int) {{\n    requires {{\n        some: size >= 0\n    \
             }}\n\n{lines}}}\n"
        ),
    );
    write(
        "demo.command.entia",
        format!(
            "command demo(size: Int) {{\n    let counter := Counter.create(\"C1\")\n    if size < 0 {{\n        \
             return\n    }}\n{}}}\n",
            "    counter.grow(size)\n".repeat(20)
        ),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(20), "{:?}", took);
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.19.8): a row of `if`s takes
/// time that grows with their number, where each changes a field of its own
/// and where all change one total. Three times as many may take six times as
/// long, and not the sixty-five thousand times as many ways through them.
#[test]
fn rows_of_ifs_stay_within_budget() {
    let names = |n: usize| (0..n).map(|k| format!("a{k}")).collect::<Vec<_>>();
    let own_fields = |dir: &std::path::Path, n: usize| {
        let of = |f: &dyn Fn(&String) -> String| names(n).iter().map(f).collect::<String>();
        let fields = of(&|a| format!("    {a}: Int\n"));
        let rules = of(&|a| format!("        {a}Kept: {a} >= 0\n"));
        let lines = of(&|a| {
            format!(
                "    if size > {} {{\n        self.{a} := size - {}\n    }}\n",
                &a[1..],
                &a[1..]
            )
        });
        let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
        write(
            "Order.aggregate.entia",
            format!(
                "aggregate Order {{\n    identity key: String\n{fields}\n    invariants {{\n{rules}    }}\n}}\n"
            ),
        );
        write(
            "Order.set.action.entia",
            format!("action Order.set(size: Int) {{\n{lines}}}\n"),
        );
        write(
            "imports.entia",
            "import standard {\n    value Int\n    value String\n    operator \"-\"(Int, Int)\n    \
             operator \">\"(Int, Int)\n    operator \">=\"(Int, Int)\n}\n"
                .to_string(),
        );
    };
    let one_total = |dir: &std::path::Path, n: usize| {
        let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
        write(
            "Line.entity.entia",
            "entity Line {\n    identity id: Int\n    quantity: Int\n    price: Int\n}\n"
                .to_string(),
        );
        write(
            "Order.aggregate.entia",
            "aggregate Order {\n    identity key: String\n    total: Int\n    lines: List<Line>\n\n    \
             invariants {\n        totalIsSum: total = lines |> sum(lambda line => line.quantity * line.price)\n    \
             }\n}\n"
                .to_string(),
        );
        let given: Vec<String> = names(n).iter().map(|a| format!("{a}: Line")).collect();
        let lines: String = (names(n).iter())
            .map(|a| {
                format!(
                    "    if self.lines |> all(lambda line => line.id /= {a}.id) {{\n        \
                     self.lines.append({a})\n        self.total := self.total + {a}.quantity * {a}.price\n    }}\n"
                )
            })
            .collect();
        write(
            "Order.add.action.entia",
            format!("action Order.add({}) {{\n{lines}}}\n", given.join(", ")),
        );
        write(
            "imports.entia",
            "import standard {\n    value Int\n    value String\n    operator \"+\"(Int, Int)\n    \
             operator \"*\"(Int, Int)\n    operator \"/=\"(Item, Item)\n    operator \"=\"(Item, Item)\n}\n\n\
             import standard.collections {\n    type List\n    function all(List, function)\n    \
             function sum(List, function)\n}\n"
                .to_string(),
        );
    };
    for kind in ["fields", "total"] {
        let took = |n: usize| {
            let dir = scratch(&format!("rows-of-ifs-{kind}-{n}"));
            match kind {
                "fields" => own_fields(&dir, n),
                _ => one_total(&dir, n),
            }
            let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
            assert_eq!(code, 0, "{out}");
            assert!(!out.contains("W0310"), "{out}");
            took
        };
        let (short, long) = (took(8), took(24));
        let allowed = short * 6 + std::time::Duration::from_secs(5);
        assert!(long < allowed, "{kind}: {short:?} for 8, {long:?} for 24");
    }
}

/// An `Order` that keeps the total of its lines, with `body` in an action
/// that is given `params`.
fn order_with_total(dir: &std::path::Path, params: &str, body: &str) {
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write(
        "Line.entity.entia",
        "entity Line {\n    identity id: Int\n    quantity: Int\n    price: Int\n}\n",
    );
    write(
        "Line.create.constructor.entia",
        "constructor Line.create(id: Identity<Line>, quantity: Int, price: Int) {\n    return Line {\n        \
         id := id\n        quantity := quantity\n        price := price\n    }\n}\n",
    );
    write("Line.drop.deletion.entia", "deletion Line.drop() {\n}\n");
    write(
        "Order.aggregate.entia",
        "aggregate Order {\n    identity key: String\n    total: Int\n    lines: List<Line>\n\n    \
         invariants {\n        right: total = lines |> sum(lambda l => l.quantity * l.price)\n    }\n}\n",
    );
    write(
        "Order.create.constructor.entia",
        "constructor Order.create(key: Identity<Order>) {\n    return Order {\n        key := key\n        \
         total := 0\n        lines := []\n    }\n}\n",
    );
    write(
        "Order.t.action.entia",
        &format!("action Order.t({params}) {{\n{body}}}\n"),
    );
    let used = |names: &[(&str, &str)]| -> String {
        (names.iter())
            .filter(|(sign, _)| body.contains(sign))
            .map(|(_, import)| format!("    {import}\n"))
            .collect()
    };
    write(
        "imports.entia",
        &format!(
            "import standard {{\n    value Int\n    value String\n    operator \"*\"(Int, Int)\n{}}}\n\n\
             import standard.collections {{\n    type List\n    function sum(List, function)\n{}}}\n\n\
             import standard.entities {{\n    type Identity\n}}\n",
            used(&[
                (" + ", "operator \"+\"(Int, Int)"),
                (" - ", "operator \"-\"(Int, Int)"),
                (" /= ", "operator \"/=\"(Item, Item)"),
                (" = ", "operator \"=\"(Item, Item)"),
            ]),
            used(&[
                (" all(", "function all(List, function)"),
                (" any(", "function any(List, function)")
            ]),
        ),
    );
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.19.8): a row of `if`s that
/// each remove a line takes time that grows with the row. Read as a whole
/// body, each removal doubles what the sum of the lines says: thirteen once
/// took over a minute.
#[test]
fn rows_of_removals_stay_within_budget() {
    let took = |n: usize| {
        let dir = scratch(&format!("rows-of-removals-{n}"));
        let params: Vec<String> = (0..n).map(|k| format!("k{k}: Identity<Line>")).collect();
        let body: String = (0..n)
            .map(|k| {
                format!(
                    "    if self.lines |> any(lambda l => l.id = k{k}) {{\n        self.lines[k{k}].drop()\n        \
                     self.total := self.lines |> sum(lambda l => l.quantity * l.price)\n    }}\n"
                )
            })
            .collect();
        order_with_total(&dir, &params.join(", "), &body);
        let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
        assert_eq!(code, 0, "{out}");
        took
    };
    let (short, long) = (took(5), took(15));
    let allowed = short * 6 + std::time::Duration::from_secs(5);
    assert!(long < allowed, "{short:?} for 5, {long:?} for 15");
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.19.8): a row of `if`s with a
/// mistake in one of them is refused in a time a person waits for. The runs
/// that may show the mistake are long to write out, and one question about
/// them once took the solver minutes only to read.
#[test]
fn wrong_rows_of_ifs_stay_within_budget() {
    let dir = scratch("wrong-row-of-ifs");
    let remove = |k: &str, more: &str| {
        format!(
            "    if self.lines |> any(lambda l => l.id = {k}) {{\n        \
             self.total := self.total - self.lines[{k}].quantity * self.lines[{k}].price{more}\n        \
             self.lines[{k}].drop()\n    }}\n"
        )
    };
    let add = "    if self.lines |> all(lambda l => l.id /= b.id) {\n        self.lines.append(b)\n        \
               self.total := self.total + b.quantity * b.price\n    }\n";
    let change = "    if self.lines |> any(lambda l => l.id = k) {\n        \
                  self.total := self.total - self.lines[k].quantity * self.lines[k].price + self.lines[k].price * 7\n        \
                  self.lines[k].quantity := 7\n    }\n";
    let body = [
        &remove("k", ""),
        &remove("k", ""),
        add,
        &remove("m", " + 1"),
        &remove("n", ""),
        change,
    ];
    order_with_total(
        &dir,
        "b: Line, k: Identity<Line>, m: Identity<Line>, n: Identity<Line>",
        &body.concat(),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("the invariant `right` of `Order`"), "{out}");
    assert!(took < std::time::Duration::from_secs(75), "{took:?}");
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.43.5): proofs about what a
/// call gives don't read more constants as more of them are written. Read into
/// every proof, 18 more forms once took over 100 seconds.
#[test]
fn more_constants_stay_within_budget() {
    let case = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/commands/form-rules-as-data-proved/src");
    let dir = scratch("many-forms");
    copy_tree(&case, &dir);
    let form = std::fs::read_to_string(dir.join("Form.sleep.constant.entia")).unwrap();
    let mut every = String::from("Form.habits, Form.sleep");
    for k in 0..40 {
        let another = form
            .replace("Form.sleep", &format!("Form.sleep{k}"))
            .replace("\"sleep\"", &format!("\"sleep{k}\""));
        std::fs::write(dir.join(format!("Form.sleep{k}.constant.entia")), another).unwrap();
        every += &format!(", Form.sleep{k}");
    }
    std::fs::write(
        dir.join("Forms.every.constant.entia"),
        format!("constant Forms.every := Forms {{\n    all := [{every}]\n}}\n"),
    )
    .unwrap();
    let started = std::time::Instant::now();
    let (code, out, err) = entia_in(&dir, &["check"]);
    assert_eq!(code, 0, "{out}{err}");
    let took = started.elapsed();
    assert!(took < std::time::Duration::from_secs(60), "{took:?}");
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.46.18): an action that needs a
/// state and leaves it to its callers to know takes no time, however much is said of
/// what the state holds. Eight of them once took 11 seconds, and take one.
#[test]
fn needs_that_callers_know_stay_within_budget() {
    let case = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/commands/form-rules-as-data-proved/src");
    let dir = scratch("many-cancels");
    copy_tree(&case, &dir);
    for gone in ["ask.command", "fill.command", "start.command"] {
        std::fs::remove_file(dir.join(format!("{gone}.entia"))).unwrap();
    }
    let imports = std::fs::read_to_string(dir.join("imports.entia")).unwrap();
    let console = "import standard.console {\n    effect Console\n}\n\n";
    let mut imports = imports.replace(console, "");
    for gone in [
        "operator \"<\"(Int, Int)",
        "operator \"or\"(Bool, Bool)",
        "function sum(List, function)",
        "function withIdentity(Unidentified, Identity)",
    ] {
        imports = imports.replace(&format!("    {gone}\n"), "");
    }
    let mut status = std::fs::read_to_string(dir.join("SentStatus.state.entia")).unwrap();
    for k in 0..8 {
        status = status
            .replace(
                "\n    transitions",
                &format!("    Gone{k} {{\n    }}\n\n    transitions"),
            )
            .replace(
                "Open to Closed\n",
                &format!("Open to Closed\n        Open to Gone{k}\n"),
            );
        let action = format!("action Sent.go{k}() {{\n    self.status := Gone{k}\n}}\n");
        std::fs::write(dir.join(format!("Sent.go{k}.action.entia")), action).unwrap();
    }
    std::fs::write(dir.join("SentStatus.state.entia"), status).unwrap();
    std::fs::write(dir.join("imports.entia"), imports).unwrap();
    let started = std::time::Instant::now();
    let (code, out, err) = entia_in(&dir, &["check"]);
    assert_eq!(code, 0, "{out}{err}");
    let took = started.elapsed();
    assert!(took < std::time::Duration::from_secs(10), "{took:?}");
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.46.18): looking for an example that
/// keeps some rules takes little beside the proof that nothing does, also where neither
/// is found. Asked once for each length of a list, this took 11 seconds, and takes 3.
#[test]
fn rules_without_an_example_stay_within_budget() {
    let dir = scratch("cubes");
    let imports = "import standard {
    value Int
    operator \"*\"(Int, Int)
    operator \"+\"(Int, Int)
    operator \"=\"(Item, Item)
    operator \">\"(Int, Int)
}
";
    std::fs::write(dir.join("imports.entia"), imports).unwrap();
    for k in 0..12 {
        let function = format!(
            "function cubes{k}(a: Int, b: Int, c: Int): Int {{
    requires {{
        cubes: a * a * a + b * b * b = c * c * c + {k}
        apart: a > b
    }}

    return 1
}}
"
        );
        let file = dir.join(format!("cubes{k}.function.Int.Int.Int.entia"));
        std::fs::write(file, function).unwrap();
    }
    let started = std::time::Instant::now();
    let (code, out, err) = entia_in(&dir, &["check"]);
    assert_eq!(code, 0, "{out}{err}");
    let took = started.elapsed();
    assert!(took < std::time::Duration::from_secs(8), "{took:?}");
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.43.5): what is not proved
/// is refused soon, however many calls there are to compare: 18 of one function,
/// each on a list of its own, once took three times as long.
#[test]
fn unproved_calls_on_many_lists_stay_within_budget() {
    let dir = scratch("many-calls-compared");
    let imports = "import standard {
    value Int
    operator \"*\"(Int, Int)
    operator \"+\"(Int, Int)
    operator \"-\"(Int, Int)
    operator \"=\"(Item, Item)
    operator \">\"(Int, Int)
}

import standard.collections {
    type List
    function append(List, Item)
    function where(List, function)
}
";
    std::fs::write(dir.join("imports.entia"), imports).unwrap();
    let score = "function score(xs: List<Int>): Int {
    var sum := 0
    for each x in xs {
        sum := sum * 3 + x
        if sum > 20 {
            return sum - 25
        }
    }
    return sum
}
";
    std::fs::write(dir.join("score.function.List.entia"), score).unwrap();
    for k in 0..9 {
        let kept = format!(
            "function kept{k}(answers: List<Int>): List<Int> {{
    var out: List<Int> := []
    for each answer in answers {{
        if answer * answer > {} * answer {{
            out := out |> append(answer + {k})
        }}
    }}
    return out
}}
",
            k + 2
        );
        std::fs::write(dir.join(format!("kept{k}.function.List.entia")), kept).unwrap();
    }
    let scores = |of: &str| {
        let each: Vec<String> = (0..9).map(|k| format!("score(kept{k}({of}))")).collect();
        each.join(" + ")
    };
    let total = format!(
        "function total(answers: List<Int>, other: List<Int>): Int {{
    requires {{
        alike: (answers |> where(lambda a => a * a > a)) = (other |> where(lambda a => a * a > a))
    }}

    ensures {{
        same: result = {}
    }}

    return {}
}}
",
        scores("other"),
        scores("answers")
    );
    std::fs::write(dir.join("total.function.List.List.entia"), total).unwrap();
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E0311"), "{out}");
    assert!(took < std::time::Duration::from_secs(35), "{took:?}");
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.14.10): a `for each`
/// whose conditions on the loop entity's own lists split its entities is
/// checked quickly, however many ways its body has: 24 of them once ran out
/// of memory.
#[test]
fn loops_with_many_ways_stay_within_budget() {
    let cases = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance/entities");
    let at_limit = scratch("each-classes-eight");
    copy_tree(&cases.join("nested-condition-eight/src"), &at_limit);
    let ((code, out, _), took) = timed(|| entia_in(&at_limit, &["check"]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(5), "{:?}", took);

    let past = scratch("each-classes-past");
    copy_tree(&cases.join("nested-condition-eight/src"), &past);
    let ways = |step: usize| {
        let way = |s: usize| {
            let to = (s + step) % 4;
            format!("if line.status is S{s} {{\nline.status := S{to}\n}}")
        };
        (0..4).map(way).collect::<Vec<_>>().join(" else ")
    };
    std::fs::write(
        past.join("Order.shipSent.action.entia"),
        format!(
            "action Order.shipSent() {{\n    for each line in self.lines {{\n        \
             if line.parcels |> all(lambda parcel => parcel.shipping is Sent) {{\n{0}\n}} \
             else if line.parcels |> any(lambda parcel => parcel.shipping is Sent) {{\n{1}\n}} \
             else {{\n{0}\n}}\n{1}\n    }}\n}}\n",
            ways(1),
            ways(2)
        ),
    )
    .unwrap();
    let imports = std::fs::read_to_string(past.join("imports.entia"))
        .unwrap()
        .replace(
            "    function all(List, function)\n",
            "    function all(List, function)\n    function any(List, function)\n",
        );
    std::fs::write(past.join("imports.entia"), imports).unwrap();
    let ((code, out, _), took) = timed(|| entia_in(&past, &["check"]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(5), "{:?}", took);
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.46.16): what the rounds of a
/// loop keep is guessed in seconds, also where a round has a long row of `if`s
/// (each doubles the ways through it; ten once took minutes), and a promise
/// that no guess proves is refused in seconds too.
#[test]
fn guesses_about_loops_stay_within_budget() {
    let dir = scratch("guessed-loops");
    let imports = "import standard {
    value Int
    operator \"+\"(Int, Int)
    operator \"<=\"(Int, Int)
    operator \">\"(Int, Int)
}

import standard.collections {
    type List
    function all(List, function)
}
";
    std::fs::write(dir.join("imports.entia"), imports).unwrap();
    let highest = |promise: &str| {
        let ifs: Vec<String> = (0..12)
            .map(|k| {
                format!(
                    "        if mark > {k} {{\n            seen{k} := seen{k} + mark\n        }}\n"
                )
            })
            .collect();
        let vars: Vec<String> = (0..12).map(|k| format!("    var seen{k} := 0\n")).collect();
        format!(
            "function highest(marks: List<Int>): Int {{
    ensures {{
        kept: marks |> all(lambda mark => {promise})
    }}

    var best := 0
{}    for each mark in marks {{
        if mark > best {{
            best := mark
        }}
{}    }}
    return best
}}
",
            vars.concat(),
            ifs.concat()
        )
    };
    let file = dir.join("highest.function.List.entia");
    std::fs::write(&file, highest("mark <= result")).unwrap();
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 0, "{out}");
    assert!(took < std::time::Duration::from_secs(10), "{took:?}");
    std::fs::write(&file, highest("mark + mark <= result")).unwrap();
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    assert!(took < std::time::Duration::from_secs(20), "{took:?}");
}

/// Performance budget (PLAN.md rule 5, SPEC.md §7.46.14): a promise that two
/// lists are equal which cannot be proved is refused without looking long for
/// an example: this one once took over 40 seconds.
#[test]
fn unproved_equal_lists_stay_within_budget() {
    let case = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/list-items/equal-lists-not-proved/src");
    let dir = scratch("unproved-equal-lists");
    copy_tree(&case, &dir);
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E0311"), "{out}");
    assert!(took < std::time::Duration::from_secs(30), "{:?}", took);
}

/// Loops over one list inside each other, each changing what the others go
/// on with: what the state checker finds in one round it does not work out
/// again in the next (PLAN.md working rule 10: no limit on loop nesting).
#[test]
fn loops_inside_loops_are_checked() {
    let dir = scratch("nested-loops");
    let files = [
        (
            "imports.entia",
            "import standard {
    value Int
    value String
    operator \"+\"(Int, Int)
}

import standard.collections {
    type List
}

import standard.entities {
    type Identity
}
",
        ),
        (
            "Line.entity.entia",
            "entity Line {
    identity key: String
    quantity: Int
    status: LineStatus
}
",
        ),
        (
            "LineStatus.state.entia",
            "state LineStatus {
    start Open {
    }
    Shipped {
    }

    transitions {
        Open or Shipped to Shipped
        Shipped to Open
    }
}
",
        ),
        (
            "Line.create.constructor.entia",
            "constructor Line.create(key: Identity<Line>, quantity: Int) {
    return Line {
        key := key
        quantity := quantity
        status := Open
    }
}
",
        ),
        (
            "Order.aggregate.entia",
            "aggregate Order {
    identity key: String
    total: Int
    lines: List<Line>
}
",
        ),
        (
            "Order.create.constructor.entia",
            "constructor Order.create(key: Identity<Order>, lines: List<Line>) {
    return Order {
        key := key
        total := 0
        lines := lines
    }
}
",
        ),
        (
            "Order.move.action.entia",
            "action Order.move() {
    for each first in self.lines {
        for each second in self.lines {
            for each third in self.lines {
                third.status := Shipped
            }
            second.status := Open
        }
        first.status := Shipped
    }
}
",
        ),
        (
            "Order.count.action.entia",
            "action Order.count() {
    for each first in self.lines {
        for each second in self.lines {
            for each third in self.lines {
                for each fourth in self.lines {
                    self.total := self.total + fourth.quantity
                }
            }
        }
    }
}
",
        ),
    ];
    for (name, text) in files {
        std::fs::write(dir.join(name), text).expect("write");
    }
    let (code, out, err) = entia_in(&dir, &["check"]);
    assert_eq!(code, 0, "{out}{err}");
}

/// What a report says is of this body and of this place (SPEC.md §7.12.11,
/// §7.14.9, §7.46.5): a deletion is no action, and a place is named as it is
/// written.
#[test]
fn reports_name_the_body_and_the_place() {
    let cases = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance/own");
    let dir = scratch("own-messages");
    copy_tree(&cases.join("read-and-changed/src"), &dir);
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).expect("writes");
    write(
        "Line.gone.deletion.entia",
        "deletion Line.gone() {\n    let a := quantity\n}\n",
    );
    write(
        "Order.shown.action.entia",
        "action Order.shown() {\n    self.title := \"{self.key}\"\n}\n",
    );
    write(
        "Order.picked.action.entia",
        "action Order.picked() {\n    for each line in self.lines {\n        \
         self.total := line.by\n    }\n}\n",
    );
    write(
        "kept.command.entia",
        "command kept(line: Line) {\n    let order := Order.create(\"a\", 1)\n    \
         order.lines.append(line)\n}\n",
    );
    let (_, out, _) = entia_in(&dir, &["check"]);
    for said in [
        "`quantity` is not a parameter or `let` of this deletion",
        "show its value, `{self.key.value}`",
        "`by` is a field of the state `Picked` of `Line`; it is read where a test, `requires` or a line \
         before it says that `status` is in a state that has it",
    ] {
        assert!(out.contains(said), "{said}\n{out}");
    }
    assert!(!out.contains("`this"), "{out}");
    assert!(out.contains("gives a new one"), "{out}");
}

/// The fixes of the names that lack `self.` (SPEC.md §7.12.11), applied,
/// leave none of them.
#[test]
fn fixes_put_self_in_front() {
    let cases = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance/own");
    let dir = scratch("own-fixes");
    copy_tree(&cases.join("bare-names/src"), &dir);
    let missing = || -> Vec<serde_json::Value> {
        let (_, out, _) = entia_in(&dir, &["check", "--format", "json"]);
        let report: serde_json::Value = serde_json::from_str(&out).expect("a report");
        let all = report["diagnostics"].as_array().expect("diagnostics");
        (all.iter())
            .filter(|d| d["code"] == "E0225" || d["code"] == "E0228")
            .cloned()
            .collect()
    };
    // Some show only when what is before them is right.
    for _ in 0..4 {
        let mut edits: Vec<(String, u64, u64, String)> = Vec::new();
        for d in missing() {
            let edit = &d["fix"]["edits"][0];
            let start = &edit["span"]["start"];
            let text = edit["text"].as_str().unwrap_or_else(|| panic!("{d}"));
            assert!(text.starts_with("self."), "{d}");
            edits.push((
                d["file"].as_str().expect("a file").to_string(),
                start["line"].as_u64().expect("a line"),
                start["column"].as_u64().expect("a column"),
                text.to_string(),
            ));
        }
        // From the end, so that the places before stay.
        edits.sort();
        for (file, line, column, text) in edits.iter().rev() {
            let source = std::fs::read_to_string(dir.join(file)).expect("reads");
            let mut lines: Vec<String> = source.lines().map(str::to_string).collect();
            let name = text.trim_start_matches("self.");
            let at = *column as usize - 1;
            lines[*line as usize - 1].replace_range(at..at + name.len(), text);
            std::fs::write(dir.join(file), lines.join("\n") + "\n").expect("writes");
        }
    }
    assert!(missing().is_empty(), "{:?}", missing());
}

/// Performance budget (PLAN.md rule 5, SPEC.md §10.4): finding which part of
/// a constant breaks a rule takes about as long as finding that it does. As
/// text, an error lists the other places that belong to it (§10.1).
#[test]
fn a_wrong_item_of_many_is_found_within_budget() {
    let dir = scratch("wrong-item");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    value String\n    operator \"=\"(Item, \
         Item)\n}\nimport standard.collections {\n    type List\n    function all(List, \
         function)\n    function count(List, function)\n}\n"
            .to_string(),
    );
    write(
        "Keys.value.entia",
        "value Keys {\n    names: List<String>\n\n    invariants {\n        once: names |> \
         all(lambda name => (names |> count(lambda other => other = name)) = 1)\n    }\n}\n"
            .to_string(),
    );
    let names: String = (0..1000)
        .map(|k| format!("        \"q{}\",\n", if k == 999 { 998 } else { k }))
        .collect();
    let names = names.trim_end_matches(",\n");
    write(
        "Keys.all.constant.entia",
        format!("constant Keys.all := Keys {{\n    names := [\n{names}\n    ]\n}}\n"),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    let wrong = "Keys.all.constant.entia:1002:9: error[E0310] the invariant `once` of `Keys` does \
                 not hold here\n    Keys.all.constant.entia:1001:9: together with this\n";
    assert!(out.contains(wrong), "{out}");
    assert!(took < std::time::Duration::from_secs(20), "{:?}", took);
}

/// SPEC.md §10.4: a rule that calls itself about as deep as a run may go
/// (§12.8) is followed too, also in a build of the compiler that uses much of
/// the stack.
#[test]
fn a_deep_rule_points_at_its_part() {
    let dir = scratch("deep-rule");
    let write = |name: &str, text: String| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    value Int\n    operator \"+\"(Int, Int)\n    \
         operator \"-\"(Int, Int)\n    operator \"<=\"(Int, Int)\n    operator \"=\"(Item, \
         Item)\n}\n"
            .to_string(),
    );
    write(
        "steps.function.Int.entia",
        "function steps(n: Int): Int {\n    if n <= 0 {\n        return 0\n    }\n    return 1 + \
         steps(n - 1)\n}\n"
            .to_string(),
    );
    write(
        "Deep.value.entia",
        "value Deep {\n    from: Int\n    size: Int\n\n    invariants {\n        same: \
         steps(from) = size\n    }\n}\n"
            .to_string(),
    );
    write(
        "Deep.wrong.constant.entia",
        "constant Deep.wrong := Deep {\n    from := 990\n    size := 7\n}\n".to_string(),
    );
    let (code, out, err) = entia_in(&dir, &["check"]);
    assert_eq!(code, 1, "{out}{err}");
    let wrong = "Deep.wrong.constant.entia:3:13: error[E0310]";
    assert!(out.contains(wrong), "{out}");
}

/// Performance budget (PLAN.md rule 5, SPEC.md §10.4): a rule that makes a
/// long list item by item is followed without a copy of the list each round.
#[test]
fn a_rule_that_makes_a_long_list_points_within_budget() {
    let dir = scratch("long-list-rule");
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    value Int\n    operator \"<\"(Int, Int)\n}\nimport \
         standard.collections {\n    type List\n    function append(List, Item)\n    function \
         count(List)\n}\n",
    );
    write(
        "Size.value.entia",
        "value Size {\n    n: Int\n    of: Int\n\n    invariants {\n        low: made(n) < of\n    \
         }\n}\n",
    );
    write(
        "made.function.Int.entia",
        "function made(n: Int): Int {\n    var items: List<Int> := []\n    for each k in 1 to n \
         {\n        items := items |> append(k)\n    }\n    return count(items)\n}\n",
    );
    write(
        "Size.big.constant.entia",
        "constant Size.big := Size {\n    n := 30000\n    of := 5\n}\n",
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    let wrong = "Size.big.constant.entia:3:11: error[E0310]";
    assert!(out.contains(wrong), "{out}");
    assert!(took < std::time::Duration::from_secs(5), "{:?}", took);
}

/// Performance budget (PLAN.md rule 5, SPEC.md §10.4): an item of many in a
/// function is found, and the errors of one body share how long finding the
/// parts that break their rules may take.
#[test]
fn errors_with_an_example_point_within_budget() {
    let dir = scratch("example-parts");
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    value Int\n    operator \"+\"(Int, Int)\n    operator \"=\"(Item, Item)\n}\nimport standard.collections {\n    \
         type List\n    function all(List, function)\n}\n",
    );
    write(
        "countOf.function.List.Int.entia",
        "function countOf(items: List<Int>, one: Int): Int {\n    var found := 0\n    for each \
         item in items {\n        if item = one {\n            found := found + 1\n        }\n    \
         }\n    return found\n}\n",
    );
    write(
        "Codes.value.entia",
        "value Codes {\n    codes: List<Int>\n\n    invariants {\n        once: codes |> \
         all(lambda code => (codes |> countOf(code)) = 1)\n    }\n}\n",
    );
    let items: Vec<String> = (0..300)
        .map(|k| match k {
            150 => "n".to_string(),
            k => k.to_string(),
        })
        .collect();
    write(
        "many.function.Int.entia",
        &format!(
            "function many(n: Int): Codes {{\n    return Codes {{\n        codes := [\n            \
             {}\n        ]\n    }}\n}}\n",
            items.join(",\n            ")
        ),
    );
    // The `return` may come in any round, so they are run as far as the budget goes.
    let after: String = (0..8)
        .map(|k| format!("    let codes{k} := Codes {{\n        codes := [n, {k}, {k}]\n    }}\n"))
        .collect();
    write(
        "after.function.Int.entia",
        &format!(
            "function after(n: Int): Int {{\n    var total := 0\n    for each k in 1 to \
             1000000000 {{\n        if total = n {{\n            return 0\n        }}\n        \
             total := total + 1\n    }}\n{after}    return total\n}}\n"
        ),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    let wrong = "many.function.Int.entia:154:13: error[E0310]";
    assert!(out.contains(wrong), "{out}");
    assert_eq!(out.matches("after.function.Int.entia:").count(), 8, "{out}");
    assert!(took < std::time::Duration::from_secs(20), "{:?}", took);
}

/// The same in an action (SPEC.md §7.44.4): the one of 300 items it sets, and the
/// change that breaks each of eight invariants, after 60 calls and a loop that takes
/// too long.
#[test]
fn errors_of_an_action_point_within_budget() {
    let dir = scratch("action-parts");
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write(
        "imports.entia",
        "import standard {\n    value Int\n    operator \"+\"(Int, Int)\n    operator \"=\"(Item, Item)\n    \
         operator \"<=\"(Int, Int)\n}\nimport standard.collections {\n    type List\n    function \
         all(List, function)\n    function count(List, function)\n}\nimport standard.entities \
         {\n    type Identity\n}\n",
    );
    let limits: String = (0..8)
        .map(|k| format!("        most{k}: total <= {k} + 10\n"))
        .collect();
    write(
        "Codes.aggregate.entia",
        &format!(
            "aggregate Codes {{\n    identity id: Int\n    codes: List<Int>\n    total: Int\n    last: Int\n\n    \
             invariants {{\n        once: codes |> all(lambda code => (codes |> count(lambda other \
             => other = code)) = 1)\n{limits}    }}\n}}\n"
        ),
    );
    write(
        "Codes.create.constructor.entia",
        "constructor Codes.create(id: Identity<Codes>) {\n    return Codes {\n        id := id\n        \
         codes := []\n        total := 0\n        last := 0\n    }\n}\n",
    );
    let items: Vec<String> = (0..300)
        .map(|k| match k {
            150 => "n".to_string(),
            k => k.to_string(),
        })
        .collect();
    write(
        "Codes.fill.action.entia",
        &format!(
            "action Codes.fill(n: Int) {{\n    self.codes := [\n        {}\n    ]\n}}\n",
            items.join(",\n        ")
        ),
    );
    write(
        "Codes.note.action.entia",
        "action Codes.note(k: Int) {\n    self.last := k\n}\n",
    );
    write(
        "Codes.add.action.entia",
        &format!(
            "action Codes.add(n: Int) {{\n{}    var rounds := 0\n    for each k in 1 to 1000000000 \
             {{\n        rounds := rounds + 1\n    }}\n    self.total := self.total + n\n}}\n",
            "    self.note(1)\n".repeat(60)
        ),
    );
    let ((code, out, _), took) = timed(|| entia_in(&dir, &["check"]));
    assert_eq!(code, 1, "{out}");
    let wrong = "Codes.fill.action.entia:153:9: error[E0310]";
    assert!(out.contains(wrong), "{out}");
    assert_eq!(out.matches("Codes.add.action.entia:").count(), 8, "{out}");
    assert!(took < std::time::Duration::from_secs(20), "{:?}", took);
}

/// SPEC.md §7.61.4: a test of a refinement's rules is a function inside. What the build
/// says of one is written as in the program.
#[test]
fn a_test_of_a_refinement_is_named_as_it_is_written() {
    let dir = case_program("refinements/asked-in-a-loop");
    let (code, out) = entia(&["check", dir.to_str().unwrap()]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("have to leave `sum is Even`"), "{out}");
    assert!(out.contains("where(lambda n => n is Even)"), "{out}");
}

/// SPEC.md §7.46.22: the rule that a loop would have to keep is written as Entia. Put in
/// the `invariants` of that loop, nothing is wrong with it but that it is not proved.
#[test]
fn a_missing_rule_can_be_written_in_its_loop() {
    let dir = case_program("loops/the-missing-rule-in-words");
    let errors = |dir: &std::path::Path| -> Vec<serde_json::Value> {
        let (_, out) = entia(&["check", dir.to_str().unwrap(), "--format", "json"]);
        let out: serde_json::Value = serde_json::from_str(&out).expect("JSON");
        out["diagnostics"].as_array().expect("a list").clone()
    };
    let mut rules = Vec::new();
    for error in errors(&dir) {
        for place in error["related"].as_array().into_iter().flatten() {
            let message = place["message"].as_str().unwrap();
            let (_, rest) = message.split_once("have to leave `").expect(message);
            let (rule, rest) = rest.split_once("`, w").expect(message);
            let position = (rest.strip_prefix("ith `")).map(|rest| rest.split('`').next().unwrap());
            let line = place["span"]["start"]["line"].as_u64().unwrap() as usize;
            rules.push((
                place["file"].as_str().unwrap().to_string(),
                line,
                rule.to_string(),
                position.map(str::to_string),
            ));
        }
    }
    assert_eq!(rules.len(), 10, "{rules:?}");
    // The last one first: the lines before it stay where they are.
    rules.sort_by(|a, b| b.cmp(a));
    for (file, line, rule, position) in rules {
        let path = dir.join(&file);
        let text = std::fs::read_to_string(&path).unwrap();
        let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
        let keeps = format!("invariants {{\n    named: {rule}\n}}\n");
        let head = lines[line - 1].trim().to_string();
        lines[line - 1] = match position {
            None => format!("{head}\n{keeps}"),
            Some(i) => {
                let head = head.strip_prefix("for each ").unwrap();
                let (item, list) = head.strip_suffix(" {").unwrap().split_once(" in ").unwrap();
                format!(
                    "for each {i} in 0 to count({list}) - 1 {{\n{keeps}\nlet {item} := {list} |> at({i})"
                )
            }
        };
        std::fs::write(&path, lines.join("\n") + "\n").unwrap();
    }
    // What only the rules use is imported, too.
    let imports = dir.join("imports.entia");
    let text = std::fs::read_to_string(&imports).unwrap();
    let list = "    type List\n";
    let more = format!("{list}    function at(List, Int)\n    function take(List, Int)\n");
    std::fs::write(&imports, text.replace(list, &more)).unwrap();
    let errors = errors(&dir);
    assert!(!errors.is_empty());
    for error in errors {
        assert_eq!(error["code"], "E0311", "{error}");
    }
}
