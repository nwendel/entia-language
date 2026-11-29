# Entia — Build Plan

Working rules, phases, and exit criteria. The AI builds; the human steers by
taste, acceptance-by-use, and the phase gates. Nobody reads the compiler code,
so the spec, the conformance suite, and the diagnostics ARE the quality system.

## Working rules

1. Spec first: no feature is implemented before its SPEC.md section exists.
2. Tests are memory: every behavior lands with conformance tests; every bug
   becomes a regression test before it is fixed.
3. One milestone per working session, ending green.
4. Fresh-eyes review: risky pieces get checked by an agent that did not write
   them.
5. Performance budgets are CI-tested invariants, not intentions:
   check after body edit p95 < 200 ms at 5,000 things; impacted-test loop < 2 s;
   incremental relink measured from day one.
6. The AI edit->check loop is the product. The production backend (full WASM
   link + deploy) is never in that loop.

## Phase 0 — Foundations

Goal: the three artifacts that let an unreviewed author be trusted.

- [ ] 0.1 Repo layout: Rust workspace (crates: entia_syntax, entia_ast,
      entia_check, entia_codegen, entia_host_api, entia_cli), CI skeleton
      (build + test on push), rustfmt/clippy config.
- [ ] 0.2 SPEC.md v0: lexical rules, grammar (EBNF) for the vertical-slice
      subset, the kinds and their rules, semantics contract (integers,
      decimals, strings/code points, equality, ordering), diagnostics JSON
      format (code, location, expected/found, suggested fix, cascade
      collapsing).
- [ ] 0.3 Conformance harness: test = program + expected verdict/output,
      implementation-agnostic format, golden-file runner, first trivial cases.
- [ ] 0.4 AI authoring doc (SKILL.md style): how to write Entia, fed to agents.
      Grows with every phase.

Exit: harness runs; spec covers the slice subset; a syntactically valid
example parses on paper.

## Phase 1 — Vertical slice (go/no-go gate)

Goal: one mini-app, end to end, proving every risky joint.

- [ ] 1.1 Lexer + rowan-based error-tolerant parser + canonical formatter.
- [ ] 1.2 Name resolution + type checker for the subset: value, entity with
      one state dimension, command, query, screen, effects, groups (parse
      only).
- [ ] 1.3 Host interface v0 (WIT-ish): Db (RavenDB), Time, Log. Thin host
      prototype (Node or C#) implementing it.
- [ ] 1.4 WASM spike: emit WasmGC for pure functions + one command; run in
      Wasmtime behind the host. VERDICT RECORDED: WasmGC maturity, link
      latency, debugging experience. Fallback path: emit C# against the same
      host interface.
- [ ] 1.5 Client spike: one screen (model/message/update) compiled to WASM in
      the browser, thin JS patch applier, one wire call to the server query.
- [ ] 1.6 Example app "mini-invoices": 1 entity (state dimension with carried
      data), 1 command with precondition, 1 query, 1 screen. Runs.

Exit / gate: the example runs on both sides; reachability of the state graph
is at least hand-checked; WASM verdict decided. If the slice stands, the rest
is breadth, not risk.

## Phase 2 — The checkers (the differentiators)

- [ ] 2.1 Group ownership + dependency DAG (acyclic, `may use`).
- [ ] 2.2 Permission catalog: declarations, implication chains, dead-permission
      warnings, "what does X unlock" query.
- [ ] 2.3 State reachability model checker: combination invariants proved over
      the transition graph; counterexample paths in diagnostics.
- [ ] 2.4 Preconditions evaluated at the command edge; typed rejections; no
      mid-body rule failure.
- [ ] 2.5 Diagnostics v1: structured JSON, root-cause-first, cascades
      collapsed, one-click fixes; token-lean output mode.

## Phase 3 — The loop

- [ ] 3.1 Salsa queries end to end; interface-hash early cutoff (body edit
      re-checks one file).
- [ ] 3.2 Daemon + persistent on-disk cache; `entia check` / `entia test` /
      `entia build` split.
- [ ] 3.3 Test impact analysis (run only tests reachable from changed things).
- [ ] 3.4 Dev server: incremental relink, reload tiers by interface hash
      (body -> relink; additive -> hot with defaults; breaking -> reseed),
      client state reconstruction by message replay.
- [ ] 3.5 Declarative seed data (dev data disposable by design).
- [ ] 3.6 Budget benchmarks wired into CI (synthetic 5,000-thing app).

## Phase 4 — Editor

- [ ] 4.1 LSP over the same front end: diagnostics, completion, hover (types +
      rules + effects), go-to-definition, rename, format-on-save, code
      actions from suggested fixes.
- [ ] 4.2 VS Code extension + tree-sitter grammar.
- [ ] 4.3 Cross-wire navigation (screen call <-> server command), rule-aware
      hover (permissions, transitions on entities).
- Gate: editor parity is release-blocking for everything after this.

## Phase 5 — LOB breadth (each lands with spec + conformance + skills-doc)

- [ ] 5.1 Forms bound to command input types; shared validation; field errors.
- [ ] 5.2 Standard component library (table, form, dialog, nav) + design
      tokens; accessibility baked in.
- [ ] 5.3 context user union: audiences, kind-narrowing in commands,
      exhaustive scopes, `runs as` on jobs; auth flows (OIDC + pluggable
      e-id), populate function.
- [ ] 5.4 Jobs: cron, event, and instance-scheduled actions (`on enter ...
      schedule X at T`).
- [ ] 5.5 Attachments (atomic save, typed streaming, `drops` on transitions).
- [ ] 5.6 Audit (write default, declared read audit with retention); events
      persisted in the command transaction (outbox); cross-group handlers.
- [ ] 5.7 Typed queries: paging/sorting, row-scope weaving, map-reduce index
      declarations; automatic client cache invalidation from command
      entity-write sets.
- [ ] 5.8 Declared migrations (rename/backfill, lazy apply) exercised in dev.
- [ ] 5.9 Deployment declarations -> component composition; per-customer
      sandboxed modules.
- [ ] 5.10 Localization: typed catalogs per locale and audience.
- [ ] 5.11 Wire evolution rules + versioned form/document definitions.
- [ ] 5.12 Record/replay debugger (effect-boundary recording, session replay).

## Phase 6 — Dogfood and measure

- [ ] 6.1 Rebuild a Traxible slice in Entia; gaps become issues.
- [ ] 6.2 Agent benchmarks: edit-success rate, iterations per feature,
      diagnostics quality; syntax A/B where contested.
- [ ] 6.3 Feed results back into SPEC and the authoring doc.

## Open design questions (tracked from the design notes)

Query syntax details; shape-migration syntax; wire versioning; identity
provider plug points; interop fences (JS components, .NET libraries, SOAP);
configuration values; per-customer feature configuration; WasmGC/component
maturity (phase 1 spike decides).
