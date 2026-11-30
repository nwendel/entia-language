# Conformance suite

Implementation-agnostic tests for SPEC.md. The suite, not the compiler code,
is the record of what Entia means (PLAN.md working rule 2).

## Case format

Each case is a directory holding `case.json` and a `src/` program:

```
conformance/<area>/<case-name>/
  case.json
  src/<Name>.entia ...
```

`case.json`:

```json
{
  "milestone": "E1",
  "spec": ["5.2"],
  "description": "Type names must resolve.",
  "verdict": "rejected",
  "diagnostics": [
    { "code": "E0201", "file": "Order.entia", "line": 2, "column": 15 }
  ]
}
```

- `milestone`: the first milestone whose implementation must pass the case
  (`E0`, `E1`, `E2`, `E3`, `E4`, `E5`, in order). Cases rewritten for a later milestone
  (the E2 transition cases became action cases in E3) carry that milestone.
- `spec`: the SPEC.md sections the case exercises.
- `verdict`: `accepted` or `rejected` (SPEC.md §10.1).
- `diagnostics`: the exact multiset of diagnostics, warnings included.
  `code`, `file` (relative to `src/`, `/`-separated) and `line` are always
  compared. `column` and `path` (the `E0300` counterexample, a list of
  steps `{ "action", "moves": [ { "dimension", "from", "to", "via" } ] }`,
  `from` absent for a creating `new` action, `via` absent unless a private
  action wrote the move; a change of an owned list also has `list`,
  `entities` and for `append` / `remove` an `edit`, SPEC.md §7.14.7) are
  compared when the case gives them, and so are `found` (the state an
  `E0300` reaches) and `approximate`.

## Running

```
cargo build
target/debug/entia-conformance --impl target/debug/entia
```

The runner calls `<impl> check <case>/src --format json` for every case. Any
command with that interface can be tested. The second implementation is the
Rust front end with the Lean reference model checker (SPEC.md §11.1):

```
(cd proofs && lake build)
target/debug/entia-conformance --impl "target/debug/entia --model-checker proofs/.lake/build/bin/entia-ref"
```

`scripts/check.sh` runs every case on both.

`IMPLEMENTED` names the milestone the implementation has reached. Cases up to
it must pass; later cases run as **pending**. They are reported, not failed,
and track the remaining work like unproved theorems do. `--through E<n>`
overrides the file; `--verbose` shows why each pending case does not pass yet.

## Adding a case

Every SPEC.md rule gets at least one case, and every bug becomes a case
before it is fixed. Name the case after the behavior, not the bug. Pin
`column` for anything position-sensitive.
