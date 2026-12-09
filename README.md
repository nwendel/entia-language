# Entia

A statically typed, declaration-first programming language for line-of-business
applications, designed for AI authorship: strict, provable, one way to do
things, with the same language and types on server and client.

*Entia non sunt multiplicanda praeter necessitatem.*

The six principles that guide the design, in priority order, are in
[docs/CONTEXT.md](docs/CONTEXT.md#core-principles).

## What it is

- A fixed set of concepts: `value`, `aggregate`, `function`, `query`, `command`,
  `job`, `event`, `screen`, `component`, `permission`. Each concept carries
  compiler-enforced rules.
- Declarative facts (aggregates, state machines, permissions, validation,
  scopes, audit), imperative islands (command bodies, update functions) with
  exactly one job each.
- State dimensions with state-carried data; combination invariants are proved
  over the transition graph at compile time, with counterexample paths.
- Permission-based authorization (roles are admin-side data), declared read
  audit, row scopes woven into every query.
- Elm-style client (per-screen model / message union / update), compiled to
  WASM with a thin JS patch-applier runtime.
- Execution substrate: WASM (WasmGC). Effects are host-interface imports, so
  the sandbox enforces at runtime what the compiler proves statically.
  Persistence: RavenDB, behind the host.
- Toolchain in Rust (rowan + salsa + lsp-server lineage). Incremental
  everything; the AI edit->check loop is the primary performance metric.

## Status

Aggregates track, milestones E0 (groundwork), E1 (parse, format, type-check
values and aggregates), E2 (state model checker, with a proved Lean
reference checker), E3 (actions, one per file beside the aggregate, as the
only way to create, change and delete an aggregate), E4 (private actions:
helpers pasted into the actions that call them), E5 (entities owned by an
aggregate, `if` / `for each` in actions, failure) and W1 (running code: a
first subset of `command`, compiled to WebAssembly GC, `entia run` prints
the resulting aggregates as JSON; try [examples/orders](examples/orders))
done, W1b (a Lean reference executor; proofs that running code only
takes steps the model checker examined), and X1 (functions and
expressions; `entia run` also runs a function without parameters; try
[examples/money](examples/money)), and X2 (shapes; try
[examples/shapes](examples/shapes)), and X3 (invariants in values and
`requires` on functions, proved by Z3 when the program is checked), and
X4 (`if` and early `return` in functions, and functions that call
themselves; try [examples/fibonacci](examples/fibonacci)), and X5 (`var`
and `for each` loops in functions, with loop invariants; try
[examples/stock](examples/stock)), and X6 (operators for your own values,
`operator "+"(a: Money, b: Money)`; try
[examples/operators](examples/operators)), and X7 (the built-in types and
operators written in Entia; read [standard](standard)), and X8 (type
parameters, `function pick<Item: Type>(...)`; try
[examples/generics](examples/generics)), and X12 (shapes that ask for
operators and functions, `<Item: Ordered>`; try
[examples/ordered](examples/ordered)). See [PLAN.md](PLAN.md),
[SPEC.md](SPEC.md), and [docs/AUTHORING.md](docs/AUTHORING.md).

## Using the `entia` tool

The `entia` command is a developer tool: it checks, runs and builds
programs. Deployment ships only the `.wasm` file that `entia build` writes.

Install it once (needs [Rust](https://rustup.rs)): on Windows double-click
`install.cmd` (or run `scripts\install.ps1`); elsewhere run
`scripts/install.sh`. It builds the tool and puts `entia` on your PATH; run
it again after pulling changes. Then, in a program's folder:

```
cd examples/orders
entia check              # type and state checks
entia run                # lists the commands
entia run shipOrder      # runs one and prints the result as JSON
entia build              # writes orders.wasm
```

Every command also takes the folder first (`entia run examples/orders
shipOrder`); `entia help` lists the rest.

## Working on the toolchain

Run everything with `scripts/check.sh` (needs Rust; Lean via elan for the
proofs). Without installing, `cargo run -p entia_cli -- run examples/orders
shipOrder` runs the tool from source.

Design notes and decision history live in the Claude doc
"LOB Language - Design Notes" (claude.ai artifact 8zSQmw56vzt4FF42dPnf4B);
the spec in this repo supersedes it as sections are formalized.
