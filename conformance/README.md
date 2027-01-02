# Conformance suite

Implementation-agnostic tests for SPEC.md. The suite, not the compiler code,
is the record of what Entia means (PLAN.md working rule 2).

## Case format

Each case is a directory holding `case.json` and a `src/` program:

```
conformance/<area>/<case-name>/
  case.json
  src/<name>.<concept>.entia ...
```

`case.json`:

```json
{
  "milestone": "E1",
  "spec": ["5.2"],
  "description": "Type names must resolve.",
  "verdict": "rejected",
  "diagnostics": [
    { "code": "E0201", "file": "Order.aggregate.entia", "line": 2, "column": 15 }
  ]
}
```

- `milestone`: the first milestone whose implementation must pass the case
  (`E0`, `E1`, `E2`, `E3`, `E4`, `E5`, `W1`, `E6`, `X1`, `X2`, `X3`, `X4`, `X5`, `X6`, `X7`, `X8`, `X10`, `X12`, `X13`, `X14`, `D1`, `X15`, `X16`, `X17`, `U1`, `U2`, `S1`, `C1`, `U3`, `A1`, `S2`, `X18`, `K1`, `I1`, ..., `A2`, `R1`, `E7`, `P1`, `L1`, `L1b`, `L2`, `Q1`, `Q2`, `L3`, `N1`, `L4`, `Y1`, `F2`, `V1`, `D2`, `V1b`, `V2a`, `V2b`, `V3`, `V4`, `V5`, `E8`, `V4b`, `N2`, `N3`, `N4`, `N5`, `X19`, `N6`, `N7`, `Y2a`, `L5`, `L6`, `N6b`, `Y2b`, `L7`, `Y3`, `Y4`, `Y2c`, `M1`, `M2`, `Y2d`, `Y5`, `L8`, `N8`, `L9`, `X1b`, `T1`, `G1`, `G2`, `G3`, `G4`, `V6`, `V7`, `G5`, `G6`, `G7`, `G8`, `G9`, `G10`, `G11`, `G12`, `G13`, `G14`, `G15`, `G16`, `G17`, `G18`, `G19`, `G20`, `G21`, `G22`, `G23`, `G24`, `G25`, `G26`, `G27`, `G28`, `G29`, `G30`, `G31`, `G32`, `G33`, `G34`, `G35`, `G36`, `G37`, in order). Cases rewritten for a later milestone
  (the E2 transition cases became action cases in E3) carry that milestone.
- `spec`: the SPEC.md sections the case exercises.
- `verdict`: `accepted` or `rejected` (SPEC.md §10.1).
- `diagnostics`: the exact multiset of diagnostics, warnings included.
  `code`, `file` (relative to `src/`, `/`-separated) and `line` are always
  compared. `column` and `path` (the `E0300` counterexample, a list of
  steps `{ "action", "moves": [ { "dimension", "from", "to", "via" } ] }`,
  `from` absent for a creating `new` action, `via` absent unless a called
  action wrote the move; a change of an owned list also has `list`,
  `entities` and for `append` / `remove` an `edit`, SPEC.md §7.14.7) are
  compared when the case gives them, and so are `found` (the state an
  `E0300` reaches), `calls` (the run of an `E0300` or `E0310`, by the
  dotted names of its calls, `[]` for none; SPEC.md §7.47.1) and
  `suggested` (the invariants an `E0311` names, §7.47.2) and `related` (the
  other places that belong to the error, each as `file:line:column`, `[]` for
  none; §10.4).

`entia-conformance --certify` checks every case with `check --certify`
(SPEC.md §7.48: Lean re-checks every proof of the solver; needs Lean 4.24.0,
§7.48.3), and every verdict and diagnostic must stay as the case says. A case
with `"certify": true` is about that. Without the flag it is checked as any
other case, with its verdict, diagnostics and runs, but for what only Lean
can give: an `E0314` it expects is left out (a case that expects nothing
else must be accepted) and its `takenOnFaith` is not compared. The last line
of the run says how many such cases there were. The checks on GitHub run
without the flag while `--certify` is on hold (2026-12-27, PLAN.md).

A case may give `"takenOnFaith": [ { "link": "code", "names": [ ... ] },
... ]` (SPEC.md §7.59): each entry's `link` and `names` of the report,
in order, are compared. Only when the case is checked as it says: with
`--certify` if it has `"certify": true`, without it if not.

A case may also run commands (SPEC.md §12): `"run": [ { "command":
"shipOrder", "trace": false, "output": { ... } } ]`. For each entry the
runner calls `<impl> run <case>/src <command> --compact` (with `--trace`
when `trace` is true) and compares the printed JSON with `output` as JSON
values, and the exit code with the result (0 for `ok`, 1 for `failed`).
The order of the members of the result is pinned by a test of the CLI.
`command` may also name a function without parameters (SPEC.md §12.8); its
`output` is `{ "function", "result", "value" }` or `{ "function", "result",
"failure" }`.

A command that talks to a person (SPEC.md §7.26.6) prints what it writes
before its result, if any (§12.4), so its run entry says what it reads
and writes:
`"arguments"` (the arguments after the command, default none),
`"stdin"` (what standard input holds, default empty) and `"stdout"` (the
exact standard output, compared as text instead of `output`), with
`"exit"` (the exit code: default 0 with `stdout`, and with `output` 0 for
`ok` and 1 otherwise). A usage error is `"stdout": "", "exit": 2`.
`"db"` is what `db.json` in the program's folder holds after the run,
compared as JSON, `null` for no file (SPEC.md §7.28.6); the runs of a case
share one copy of the program, so a store carries over from run to run.
`"external": false` marks a run that the reference does not say the end of
(a rule whose numbers grow past the largest `Int`, SPEC.md §7.26.8): when
the implementation's command line has `--executor`, the runner only checks
that the run is refused with exit code 2.

A case's `src/` is a program without its libraries: the runner checks a
copy of it to which `<impl> library add standard` has added
`.entia/libraries/standard` (SPEC.md §1.5.5). A case whose `src/` has a
`.entia/` folder of its own is checked as it is.

## Running

```
cargo build
target/debug/entia-conformance --impl target/debug/entia
```

The runner calls `<impl> check <case>/src --format json` for every case. Any
command with that interface can be tested. The second implementation is the
Rust front end with, for the run cases, the Lean reference executor and its
audit (SPEC.md §12.7):

```
(cd proofs && lake build)
ref=$PWD/proofs/.lake/build/bin/entia-ref
target/debug/entia-conformance --impl target/debug/entia \
  --impl "target/debug/entia --audit --executor $ref"
```

With `--impl` given more than once, the first one checks every case, and each
of them runs the case's commands, on a copy of the program of its own. `--part 1/2`
is the first half of the cases; together the parts are all of them.
`scripts/check.sh` runs every case on both, and CI each half in a job of its own.

`IMPLEMENTED` names the milestone the implementation has reached. Cases up to
it must pass; later cases run as **pending**. They are reported, not failed,
and track the remaining work like unproved theorems do. `--through <milestone>`
overrides the file; `--verbose` shows why each pending case does not pass yet.

## Adding a case

Every SPEC.md rule gets at least one case, and every bug becomes a case
before it is fixed. Name the case after the behavior, not the bug. Pin
`column` for anything position-sensitive.
