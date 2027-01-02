//! Conformance runner. Implementation-agnostic: it runs any command that
//! implements `check <dir> --format json` (SPEC.md §10) and compares the
//! report with each case's `case.json`; for a case with `run`, also
//! `run <dir> <command> --compact [--trace]` (SPEC.md §12.1). With `--impl` given
//! more than once the first one checks the cases and each of them does the runs.
//! Format: conformance/README.md.

use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const USAGE: &str = "usage: entia-conformance --impl \"<command> [args]\"... [--through <milestone>] [--certify] [--jobs <n>] [--part <k>/<n>] [--verbose] [<cases-dir>]";
const MILESTONES: [&str; 131] = [
    "E0", "E1", "E2", "E3", "E4", "E5", "W1", "E6", "X1", "X2", "X3", "X4", "X5", "X6", "X7", "X8",
    "X10", "X12", "X13", "X14", "D1", "X15", "X16", "X17", "U1", "U2", "S1", "C1", "U3", "A1",
    "S2", "X18", "K1", "I1", "I2", "I3", "I4", "I5", "I6", "I8", "A2", "I9", "R1", "E7", "P1",
    "L1", "L1b", "L2", "Q1", "Q2", "L3", "N1", "L4", "Y1", "F2", "V1", "D2", "V1b", "V2a", "V2b",
    "V3", "V4", "V5", "E8", "V4b", "N2", "N3", "N4", "N5", "X19", "N6", "N7", "Y2a", "L5", "L6",
    "N6b", "Y2b", "L7", "Y3", "Y4", "Y2c", "M1", "M2", "Y2d", "Y5", "L8", "N8", "L9", "X1b", "T1",
    "G1", "G2", "G3", "G4", "V6", "V7", "G5", "G6", "G7", "G8", "G9", "G10", "G11", "G12", "G13",
    "G14", "G15", "G16", "G17", "G18", "G19", "G20", "G21", "G22", "G23", "G24", "G25", "G26",
    "G27", "G28", "G29", "G30", "G31", "G32", "G33", "G34", "G35", "G36", "G37", "G38", "G39",
];

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    milestone: String,
    spec: Vec<String>,
    description: String,
    verdict: String,
    diagnostics: Vec<Expected>,
    /// Commands to run and the result each must print (SPEC.md §12.4).
    #[serde(default)]
    run: Vec<Run>,
    /// What the case says is what `check --certify` gives (SPEC.md §7.48).
    /// Without the runner's `--certify` the case is checked as any other:
    /// only what needs Lean is left out (`expected`, `taken_on_faith`), and
    /// the last line says how many cases that is.
    #[serde(default)]
    certify: bool,
    /// What the check takes on faith (SPEC.md §7.59): each entry's `link`
    /// and `names`, in order; compared when given, and only when the case
    /// is checked as it says (`certify` and the runner's `--certify` agree).
    #[serde(default, rename = "takenOnFaith")]
    taken_on_faith: Option<Vec<FaithEntry>>,
    /// What each command can fail with (SPEC.md §7.60.3), as the report has
    /// it; compared when given.
    #[serde(default, rename = "canFail")]
    can_fail: Option<Value>,
}

#[derive(Deserialize, Serialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
struct FaithEntry {
    link: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    names: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Run {
    command: String,
    #[serde(default)]
    trace: bool,
    /// The JSON result (SPEC.md §12.4); absent when `stdout` is given.
    #[serde(default)]
    output: Option<Value>,
    /// The arguments after the command (SPEC.md §7.26.6).
    #[serde(default)]
    arguments: Vec<String>,
    /// What standard input holds; empty when absent.
    #[serde(default)]
    stdin: String,
    /// The exact standard output, compared as text instead of `output`.
    #[serde(default)]
    stdout: Option<String>,
    /// The exit code; by default 0 for an `ok` result and 1 otherwise.
    #[serde(default)]
    exit: Option<i32>,
    /// What `db.json` in the program's folder holds after the run (SPEC.md
    /// §7.28.6), compared as JSON; `null`: there is no such file.
    #[serde(default, deserialize_with = "present")]
    db: Option<Value>,
    /// `false`: the reference does not say how the run ends (SPEC.md
    /// §7.26.8), so an implementation that runs commands with an external
    /// executor must refuse it (exit code 2).
    #[serde(default = "yes")]
    external: bool,
}

fn yes() -> bool {
    true
}

/// A member that is there, `null` included.
fn present<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<Value>, D::Error> {
    Value::deserialize(d).map(Some)
}

#[derive(Deserialize, Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[serde(deny_unknown_fields)]
struct Expected {
    code: String,
    file: String,
    line: u64,
    #[serde(default)]
    column: Option<u64>,
    #[serde(default)]
    path: Option<Vec<Step>>,
    /// The state an `E0300` reaches (SPEC.md §7.8.1, §7.14.7).
    #[serde(default)]
    found: Option<String>,
    /// The run of an `E0300` or `E0310`, by the dotted names of its calls;
    /// `[]` for none (SPEC.md §7.47.1).
    #[serde(default)]
    calls: Option<Vec<String>>,
    /// The invariants an `E0311` names (SPEC.md §7.47.2).
    #[serde(default)]
    suggested: Option<Vec<String>>,
    /// The other places that belong to it, each as `file:line:column`
    /// (SPEC.md §10.4); `[]` for none.
    #[serde(default)]
    related: Option<Vec<String>>,
}

/// One counterexample step: an action and its moves (SPEC.md §7.8.1).
#[derive(Deserialize, Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[serde(deny_unknown_fields)]
struct Step {
    action: String,
    moves: Vec<MoveStep>,
}

#[derive(Deserialize, Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[serde(deny_unknown_fields)]
struct MoveStep {
    /// The owned list, for a change of its entities (SPEC.md §7.14.7).
    #[serde(default)]
    list: Option<String>,
    #[serde(default)]
    dimension: Option<String>,
    #[serde(default)]
    from: Option<String>,
    #[serde(default)]
    to: Option<String>,
    #[serde(default)]
    entities: Option<String>,
    #[serde(default)]
    edit: Option<String>,
    /// The actions that brought the move in (SPEC.md §7.13.5).
    #[serde(default)]
    via: Vec<String>,
}

struct Options {
    /// The first checks the cases; every one does their runs.
    implementations: Vec<Vec<String>>,
    through: Option<String>,
    verbose: bool,
    /// Every case is checked with `--certify`: what Lean re-checks must not
    /// change a verdict (SPEC.md §7.48).
    certify: bool,
    /// How many cases run at once; each case is independent (its own
    /// program directory), and the report keeps the cases' sorted order.
    jobs: usize,
    /// Which part of how many equal ones of the cases is run: `(0, 1)` is all.
    part: (usize, usize),
    cases: PathBuf,
}

fn main() -> ExitCode {
    let options = match parse_args() {
        Ok(o) => o,
        Err(message) => {
            eprintln!("{message}");
            return ExitCode::from(2);
        }
    };
    match run(&options) {
        Ok(true) => ExitCode::from(0),
        Ok(false) => ExitCode::from(1),
        Err(message) => {
            eprintln!("{message}");
            ExitCode::from(2)
        }
    }
}

fn parse_args() -> Result<Options, String> {
    let mut implementations: Vec<Vec<String>> = Vec::new();
    let mut through = None;
    let mut verbose = false;
    let mut certify = false;
    let mut jobs = None;
    let mut part = (0, 1);
    let mut cases = None;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--impl" => {
                let command = args.next().ok_or(USAGE)?;
                implementations.push(command.split_whitespace().map(String::from).collect());
            }
            "--part" => part = args.next().and_then(|p| parse_part(&p)).ok_or(USAGE)?,
            "--through" => through = Some(args.next().ok_or(USAGE)?),
            "--verbose" => verbose = true,
            "--certify" => certify = true,
            "--jobs" => {
                jobs = Some(
                    args.next()
                        .and_then(|n| n.parse::<usize>().ok())
                        .filter(|n| *n > 0)
                        .ok_or(USAGE)?,
                )
            }
            _ if cases.is_none() => cases = Some(PathBuf::from(arg)),
            _ => return Err(USAGE.to_string()),
        }
    }
    if implementations.is_empty() || implementations.iter().any(Vec::is_empty) {
        return Err(USAGE.to_string());
    }
    Ok(Options {
        implementations,
        through,
        verbose,
        certify,
        jobs: jobs.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get())),
        part,
        cases: cases.unwrap_or_else(|| PathBuf::from("conformance")),
    })
}

/// `2/3`, the second of three parts, as `(1, 3)`.
fn parse_part(text: &str) -> Option<(usize, usize)> {
    let (k, n) = text.split_once('/')?;
    let (k, n): (usize, usize) = (k.parse().ok()?, n.parse().ok()?);
    (1..=n).contains(&k).then(|| (k - 1, n))
}

/// The cases of one of `n` parts, `k` from 0. Each case is in exactly one of
/// them, and cases beside each other, which often take alike, in different ones.
fn part_of<T>(all: Vec<T>, (k, n): (usize, usize)) -> Vec<T> {
    (all.into_iter().enumerate())
        .filter(|(at, _)| at % n == k)
        .map(|(_, case)| case)
        .collect()
}

fn milestone_rank(m: &str) -> Result<usize, String> {
    MILESTONES
        .iter()
        .position(|x| *x == m)
        .ok_or_else(|| format!("unknown milestone `{m}` (known: {MILESTONES:?})"))
}

fn run(options: &Options) -> Result<bool, String> {
    let through = match &options.through {
        Some(t) => t.clone(),
        None => std::fs::read_to_string(options.cases.join("IMPLEMENTED"))
            .map_err(|e| format!("cannot read IMPLEMENTED: {e}"))?
            .trim()
            .to_string(),
    };
    let through_rank = milestone_rank(&through)?;
    let mut case_dirs = Vec::new();
    find_cases(&options.cases, &mut case_dirs).map_err(|e| e.to_string())?;
    case_dirs.sort();
    let all = case_dirs.len();
    let case_dirs = part_of(case_dirs, options.part);
    let loaded: Vec<Result<Case, String>> = case_dirs.iter().map(|dir| load_case(dir)).collect();
    // Those with the most runs first: one that is started last keeps one
    // processor busy after the others are done.
    let mut order: Vec<usize> = (0..case_dirs.len()).collect();
    order.sort_by_key(|&k| std::cmp::Reverse(loaded[k].as_ref().map_or(0, |c| c.run.len())));

    let mut passed = 0;
    let mut failed = Vec::new();
    let mut pending = 0;
    let mut pending_passing = 0;
    let mut per_milestone: BTreeMap<String, usize> = BTreeMap::new();
    let mut without_lean = 0;

    // The cases run `options.jobs` at a time; the outcomes are then read in
    // the cases' sorted order, so the report does not depend on timing.
    type Outcome = Result<Result<(), String>, String>;
    let next = std::sync::atomic::AtomicUsize::new(0);
    let outcomes: Vec<std::sync::Mutex<Option<Outcome>>> = case_dirs
        .iter()
        .map(|_| std::sync::Mutex::new(None))
        .collect();
    std::thread::scope(|scope| {
        for _ in 0..options.jobs.min(case_dirs.len()) {
            scope.spawn(|| {
                loop {
                    let at = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(&k) = order.get(at) else { break };
                    let outcome = match &loaded[k] {
                        Ok(case) => run_case(options, &case_dirs[k], case),
                        Err(why) => Err(why.clone()),
                    };
                    *outcomes[k].lock().expect("not poisoned") = Some(outcome);
                }
            });
        }
    });

    for ((dir, case), outcome) in case_dirs.iter().zip(&loaded).zip(outcomes) {
        let name = dir
            .strip_prefix(&options.cases)
            .unwrap_or(dir)
            .display()
            .to_string();
        let outcome = outcome
            .into_inner()
            .expect("not poisoned")
            .expect("every case ran")
            .map_err(|e| format!("{name}: {e}"))?;
        let case = case.as_ref().map_err(|e| format!("{name}: {e}"))?;
        let rank = milestone_rank(&case.milestone).map_err(|e| format!("{name}: {e}"))?;
        *per_milestone.entry(case.milestone.clone()).or_default() += 1;
        without_lean += usize::from(case.certify && !options.certify);
        let required = rank <= through_rank;
        match (required, outcome) {
            (true, Ok(())) => passed += 1,
            (true, Err(why)) => failed.push((name, why)),
            (false, Ok(())) => {
                pending += 1;
                pending_passing += 1;
            }
            (false, Err(why)) => {
                pending += 1;
                if options.verbose {
                    println!("pending {name} ({}): {why}", case.milestone);
                }
            }
        }
    }

    for (name, why) in &failed {
        println!("FAIL {name}\n{why}\n");
    }
    let milestones: Vec<String> = per_milestone
        .iter()
        .map(|(m, n)| format!("{m}: {n}"))
        .collect();
    println!(
        "through {through}: {passed} passed, {} failed; {pending} pending for later milestones \
         ({pending_passing} already pass); cases per milestone [{}]",
        failed.len(),
        milestones.join(", ")
    );
    if let (k, n @ 2..) = options.part {
        println!(
            "part {} of {n}: {} of the {all} cases",
            k + 1,
            case_dirs.len()
        );
    }
    if without_lean > 0 {
        println!(
            "{without_lean} of these cases are about `--certify` and were checked without it: \
             their proofs were not re-checked by Lean (give --certify for that)"
        );
    }
    Ok(failed.is_empty())
}

fn find_cases(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    if dir.join("case.json").is_file() {
        out.push(dir.to_path_buf());
        return Ok(());
    }
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            find_cases(&path, out)?;
        }
    }
    Ok(())
}

fn load_case(dir: &Path) -> Result<Case, String> {
    let text = std::fs::read_to_string(dir.join("case.json")).map_err(|e| e.to_string())?;
    let case: Case = serde_json::from_str(&text).map_err(|e| format!("case.json: {e}"))?;
    if case.spec.is_empty() || case.description.trim().is_empty() {
        return Err("case.json needs `spec` sections and a `description`".into());
    }
    if case.verdict != "accepted" && case.verdict != "rejected" {
        return Err("verdict must be `accepted` or `rejected`".into());
    }
    if !dir.join("src").is_dir() {
        return Err("case has no src/ directory".into());
    }
    Ok(case)
}

/// The program of a case: its `src/` when that has a `.entia/` folder;
/// otherwise a copy of it with the standard library added by the
/// implementation (`entia library add standard`, SPEC.md §1.5.5), which is
/// removed again when the case is done.
struct Program {
    dir: PathBuf,
}

impl Drop for Program {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn copy_tree(from: &Path, to: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(to)?;
    for entry in std::fs::read_dir(from)? {
        let entry = entry?;
        let target = to.join(entry.file_name());
        if entry.path().is_dir() {
            copy_tree(&entry.path(), &target)?;
        } else {
            std::fs::copy(entry.path(), target)?;
        }
    }
    Ok(())
}

/// A copy of the case's program to check: `entia check` writes its
/// `.entia/libraries/standard` when it is missing or not the tool's
/// (SPEC.md §1.5.5), and the case's own folder stays as committed.
fn program(dir: &Path) -> Result<Program, String> {
    let src = dir.join("src");
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let copy = std::env::temp_dir().join(format!("entia-conformance-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&copy);
    let program = Program { dir: copy.clone() };
    copy_tree(&src, &copy).map_err(|e| format!("cannot copy {}: {e}", src.display()))?;
    Ok(program)
}

/// The verdict and the diagnostics (sorted) that a check must give. Only a
/// check with `--certify` can say `E0314` (SPEC.md §7.48.1), so without it a
/// case is the same without them, and accepted when it says nothing else.
fn expected(case: &Case, certify: bool) -> (&str, Vec<Expected>) {
    let mut expected = case.diagnostics.clone();
    expected.sort();
    if certify || !expected.iter().any(|e| e.code == "E0314") {
        return (&case.verdict, expected);
    }
    expected.retain(|e| e.code != "E0314");
    let verdict = if expected.is_empty() {
        "accepted"
    } else {
        &case.verdict
    };
    (verdict, expected)
}

/// Ok(()) when the implementation's report matches; Err(explanation) otherwise.
fn run_case(options: &Options, dir: &Path, case: &Case) -> Result<Result<(), String>, String> {
    let checked = program(dir)?;
    let first = &options.implementations[0];
    let output = Command::new(&first[0])
        .args(&first[1..])
        .arg("check")
        .arg(&checked.dir)
        .args(["--format", "json"])
        .args(options.certify.then_some("--certify"))
        .output()
        .map_err(|e| format!("cannot run implementation: {e}"))?;
    let report: Value = match serde_json::from_slice(&output.stdout) {
        Ok(v) => v,
        Err(e) => {
            return Ok(Err(format!(
                "  implementation did not print a JSON report ({e}); stderr: {}",
                String::from_utf8_lossy(&output.stderr)
            )));
        }
    };
    let verdict = report["verdict"]
        .as_str()
        .unwrap_or("<missing>")
        .to_string();
    let actual = actual_diagnostics(&report, &case.diagnostics);

    let (expected_verdict, expected) = expected(case, options.certify);
    let mut problems = Vec::new();
    if verdict != expected_verdict {
        problems.push(format!(
            "  verdict: expected {expected_verdict}, found {verdict}"
        ));
    }
    if actual != expected {
        problems.push(format!(
            "  diagnostics:\n    expected {}\n    found    {}",
            render(&expected),
            render(&actual)
        ));
    }
    if let Some(expected) = &case.taken_on_faith
        && case.certify == options.certify
    {
        let found: Vec<FaithEntry> = report["takenOnFaith"]
            .as_array()
            .map(|entries| {
                entries
                    .iter()
                    .map(|e| FaithEntry {
                        link: e["link"].as_str().unwrap_or("<missing>").to_string(),
                        names: e["names"]
                            .as_array()
                            .map(|n| {
                                n.iter()
                                    .filter_map(|n| n.as_str().map(String::from))
                                    .collect()
                            })
                            .unwrap_or_default(),
                    })
                    .collect()
            })
            .unwrap_or_default();
        if found != *expected {
            problems.push(format!(
                "  takenOnFaith:\n    expected {}\n    found    {}",
                serde_json::to_string(&expected).expect("serializes"),
                serde_json::to_string(&found).expect("serializes")
            ));
        }
    }
    if let Some(expected) = &case.can_fail {
        let found = match report.get("canFail") {
            Some(found) => found.clone(),
            None => Value::Array(Vec::new()),
        };
        if found != *expected {
            problems.push(format!(
                "  canFail:\n    expected {expected}\n    found    {found}"
            ));
        }
    }
    let expected_exit = if case.verdict == "accepted" { 0 } else { 1 };
    if output.status.code() != Some(expected_exit) && verdict == case.verdict {
        problems.push(format!(
            "  exit code: expected {expected_exit}, found {:?}",
            output.status.code()
        ));
    }
    let mut checked = Some(checked);
    for implementation in &options.implementations {
        if case.run.is_empty() {
            break;
        }
        // Each starts without the `db.json` that the runs of another left.
        let program = match checked.take() {
            Some(program) => program,
            None => program(dir)?,
        };
        let found = run_commands(implementation, &program, case)?;
        problems.extend(
            found
                .into_iter()
                .map(|problem| match options.implementations.len() {
                    1 => problem,
                    _ => format!("  with {}:\n{problem}", implementation.join(" ")),
                }),
        );
    }
    Ok(if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("\n"))
    })
}

/// What is wrong with the runs of a case's commands by `implementation`.
fn run_commands(
    implementation: &[String],
    program: &Program,
    case: &Case,
) -> Result<Vec<String>, String> {
    let mut problems = Vec::new();
    for run in &case.run {
        let mut command = Command::new(&implementation[0]);
        command
            .args(&implementation[1..])
            .arg("run")
            .arg(&program.dir)
            .arg(&run.command)
            .args(&run.arguments)
            .arg("--compact");
        if run.trace {
            command.arg("--trace");
        }
        let output = feed(command, &run.stdin)?;
        let refused = !run.external && implementation.iter().any(|a| a == "--executor");
        if refused {
            if output.status.code() != Some(2) {
                problems.push(format!(
                    "  run {}: an external executor must refuse it (exit code 2), found {:?}",
                    run.command,
                    output.status.code()
                ));
            }
            continue;
        }
        if let Some(expected) = &run.db {
            let file = program.dir.join("db.json");
            let actual = match std::fs::read(&file) {
                Ok(bytes) => serde_json::from_slice::<Value>(&bytes)
                    .unwrap_or_else(|e| Value::String(format!("not JSON: {e}"))),
                Err(_) => Value::Null,
            };
            if actual != *expected {
                problems.push(format!(
                    "  run {}: db.json:\n    expected {expected}\n    found    {actual}",
                    run.command
                ));
            }
        }
        if let Some(stdout) = &run.stdout {
            let actual = String::from_utf8_lossy(&output.stdout);
            if actual != *stdout {
                problems.push(format!(
                    "  run {}:\n    expected stdout {stdout:?}\n    found           {actual:?}",
                    run.command
                ));
            }
            let expected_exit = run.exit.unwrap_or(0);
            if output.status.code() != Some(expected_exit) {
                problems.push(format!(
                    "  run {}: exit code: expected {expected_exit}, found {:?}; stderr: {}",
                    run.command,
                    output.status.code(),
                    String::from_utf8_lossy(&output.stderr)
                ));
            }
            continue;
        }
        let expected_output = run.output.clone().unwrap_or(Value::Null);
        match serde_json::from_slice::<Value>(&output.stdout) {
            Ok(actual) if actual == expected_output => {
                let expected_exit = run.exit.unwrap_or(if expected_output["result"] == "ok" {
                    0
                } else {
                    1
                });
                if output.status.code() != Some(expected_exit) {
                    problems.push(format!(
                        "  run {}: exit code: expected {expected_exit}, found {:?}",
                        run.command,
                        output.status.code()
                    ));
                }
            }
            Ok(actual) => problems.push(format!(
                "  run {}:\n    expected {}\n    found    {actual}",
                run.command, expected_output
            )),
            Err(e) => problems.push(format!(
                "  run {}: no JSON result ({e}); stderr: {}",
                run.command,
                String::from_utf8_lossy(&output.stderr)
            )),
        }
    }
    Ok(problems)
}

/// Runs the command with `stdin` as its standard input.
fn feed(mut command: Command, stdin: &str) -> Result<std::process::Output, String> {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run implementation: {e}"))?;
    let mut input = child.stdin.take().expect("piped stdin");
    let text = stdin.to_string();
    // Written beside the run, so that a command that stops reading early
    // cannot block it.
    let writer = std::thread::spawn(move || {
        let _ = input.write_all(text.as_bytes());
    });
    let output = child
        .wait_with_output()
        .map_err(|e| format!("cannot run implementation: {e}"))?;
    let _ = writer.join();
    Ok(output)
}

/// Projects the report onto the fields the case pins down: column and path
/// are compared only when the case states them for that code.
fn actual_diagnostics(report: &Value, expected: &[Expected]) -> Vec<Expected> {
    let pins_column = |code: &str| {
        expected
            .iter()
            .any(|e| e.code == code && e.column.is_some())
    };
    let pins_path = |code: &str| expected.iter().any(|e| e.code == code && e.path.is_some());
    let pins_found = |code: &str| expected.iter().any(|e| e.code == code && e.found.is_some());
    let pins_calls = |code: &str| expected.iter().any(|e| e.code == code && e.calls.is_some());
    let pins_suggested = |code: &str| {
        expected
            .iter()
            .any(|e| e.code == code && e.suggested.is_some())
    };
    let pins_related = |code: &str| {
        expected
            .iter()
            .any(|e| e.code == code && e.related.is_some())
    };
    let mut out: Vec<Expected> = report["diagnostics"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default()
        .iter()
        .map(|d| {
            let code = d["code"].as_str().unwrap_or("?").to_string();
            let column =
                pins_column(&code).then(|| d["span"]["start"]["column"].as_u64().unwrap_or(0));
            let path = pins_path(&code)
                .then(|| serde_json::from_value(d["path"].clone()).unwrap_or_default());
            Expected {
                file: d["file"].as_str().unwrap_or("?").to_string(),
                line: d["span"]["start"]["line"].as_u64().unwrap_or(0),
                column,
                path,
                found: pins_found(&code).then(|| d["found"].as_str().unwrap_or("").to_string()),
                calls: pins_calls(&code).then(|| {
                    d["calls"]
                        .as_array()
                        .map(Vec::as_slice)
                        .unwrap_or_default()
                        .iter()
                        .map(|c| c["action"].as_str().unwrap_or("?").to_string())
                        .collect()
                }),
                suggested: pins_suggested(&code).then(|| {
                    d["suggested"]
                        .as_array()
                        .map(Vec::as_slice)
                        .unwrap_or_default()
                        .iter()
                        .map(|c| c.as_str().unwrap_or("?").to_string())
                        .collect()
                }),
                related: pins_related(&code).then(|| {
                    let places = d["related"].as_array().map(Vec::as_slice);
                    let start = |r: &Value| r["span"]["start"].clone();
                    (places.unwrap_or_default().iter())
                        .map(|r| {
                            let file = r["file"].as_str().unwrap_or("?");
                            format!("{file}:{}:{}", start(r)["line"], start(r)["column"])
                        })
                        .collect()
                }),
                code,
            }
        })
        .collect();
    out.sort();
    out
}

fn render(list: &[Expected]) -> String {
    if list.is_empty() {
        return "(none)".into();
    }
    list.iter()
        .map(|e| {
            let column = e.column.map(|c| format!(":{c}")).unwrap_or_default();
            let related = match &e.related {
                Some(places) => format!(" with {}", places.join(" and ")),
                None => String::new(),
            };
            format!("{} {}:{}{}{related}", e.code, e.file, e.line, column)
        })
        .collect::<Vec<_>>()
        .join(", ")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// No case is left out of the parts, or in two of them.
    #[test]
    fn every_case_is_in_one_part() {
        for n in 1..5 {
            let all: Vec<usize> = (0..23).collect();
            let mut parts: Vec<usize> = (0..n).flat_map(|k| part_of(all.clone(), (k, n))).collect();
            parts.sort();
            assert_eq!(parts, all, "{n} parts");
        }
    }

    #[test]
    fn a_part_is_one_of_those_there_are() {
        assert_eq!(parse_part("1/1"), Some((0, 1)));
        assert_eq!(parse_part("2/3"), Some((1, 3)));
        for wrong in ["0/2", "3/2", "1", "1/0", "a/2", "1/2/3"] {
            assert_eq!(parse_part(wrong), None, "{wrong}");
        }
    }
}
