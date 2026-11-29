# Entia — Complete Design Context

Handoff document for the Entia project. Captures the full design state, decisions
with rationale, codebase validations, prior art, build plan, and open questions
as of 2026-11-29. Repo: `C:\Dev\projects\entia-language`. Companion artifact:
"LOB Language — Design Notes" (claude.ai artifact 8zSQmw56vzt4FF42dPnf4B).

## What Entia is

A statically typed, declaration-first programming language for general
line-of-business (LOB) applications, designed for AI authorship. One language on
server and client; shared types and validation across the wire. Motto: *entia
non sunt multiplicanda praeter necessitatem* (Occam). The human steers by taste
and acceptance-by-use; the AI writes all code; spec + conformance suite +
diagnostics are the entire quality system.

Core principles:
- Facts are declared; sequences are imperative; every imperative island has
  exactly one job (update functions are the only writers of UI state; commands
  the only writers of entities; pure functions compute).
- One way to do things: no macros, no operator overloading, no user build-time
  code, canonical formatter, no abbreviations in names (word-list checked, small
  sanctioned list: id, url, http).
- Everything checkable is checked at compile time. Enforcement hierarchy:
  unrepresentable by types > proven over the graph > checked at the declared
  edge. Nothing below (no mid-body business-rule failures).
- Explicit code over generation; declarative rules fence the explicit code
  (~70% declarative / 30% imperative).
- The AI edit→check loop is the primary performance metric of the language.

## Kinds of things

Every declaration is one of a fixed set, each with compiler-enforced rules:

| Kind | Rules |
| --- | --- |
| value | Immutable, structural equality (Money, DateRange). Embedded in documents. |
| entity | Identity, mutable, tracked, persistable; equality by id; referenced (never embedded) |
| function | Pure, no effects, usable in shared code |
| query | Reads entities/external systems, changes nothing |
| action | The only way an entity is created, changed or deleted: a named, declared action (`action Order.confirm(...)`, `action Order.place(...) new`, `action Order.purge() delete`), one per file, in the entity's owning group; edits fields and/or moves state tags |
| command | Coordinates writes: loads entities, calls declared actions on one or many; never sets fields directly; one transaction; permissions/validation/audit apply here |
| job | Command triggered by schedule, event, or instance-scheduled action |
| event | Immutable record of something that happened |
| screen / component | Client UI (Elm-style) |
| permission | Declared guard referenced by code |

No services: each function/command/query stands alone with its own contract
(one thing per file). Effects are a small fixed capability set (Db, Http, Dom,
Time, Random, Log...) declared in signatures, checked against
shared/server/client placement.

## Groups, files, browsing

- One thing per file, plain text, path = identity, group derived from top-level
  folder. Git/GitHub native — no custom VCS (Unison's codebase store is the
  cautionary tale).
- Groups are coarse business areas (~5–20 per app; ~20 at Blåappen scale), for
  enforcement: entity ownership (only the owning group's commands mutate its
  entities) and declared acyclic dependencies (`may use`). Reads mostly free;
  owning group can mark fields private. Organization/browsing is NOT groups'
  job.
- Browsing is always dynamic: the language server computes views (by group,
  entity, relationship, task); named saved views shareable and double as AI
  context. CI bot summarizes structural changes in PRs (new dependencies,
  loosened permissions).
- Cross-group references are group-qualified at use sites
  (`invoicing.approveInvoice`) — greppable, no aliasing, no re-exports/barrels.

## Syntax

- Braces for blocks (decided 2026-11-29 over significant whitespace: a
  formatter can rebuild layout from braces, while a misindent in whitespace
  syntax is valid code with silently changed meaning — the one failure the
  compile-fix loop never catches). Formatter owns all layout.
- Mandatory trailing commas; diff-stable constructs; prefix multi-line strings
  (Zig-style); parentheses for calls; pipeline `|>`; keywords over symbols.
- No null, no exceptions: Result/Option, exhaustive match, `?` propagation,
  declared closed error sets.
- Everything the LSP knows must be reconstructable from the files alone
  (mandatory signatures, explicit effects) — no with-LSP/without-LSP split.

## Entities and state

- State machines built in, statechart-style. Each state carries its own fields;
  reading state data requires matching the state; transitions are typed
  constructors (moving to Approved demands the approval facts). Shared facts
  live in value bundles that carry forward automatically when names/types line
  up (e.g. `submission: Submission`).
- Multiple independent state dimensions per entity (e.g. lifecycle + payment +
  fulfillment). Dependent sub-machines nest as fields inside the states where
  they exist (depth 2 max; deeper suggests a separate entity). Transitions
  leaving a sub-machine's scope must guard, carry, or explicitly close it.
- Combination invariants over state tags are proof obligations: the compiler
  model-checks reachability over the transition graph and refuses to compile a
  violating program, producing the counterexample path. Guards used in proofs
  reference other dimensions' tags only (decidability).
- Data conditions are declared preconditions, evaluated before the command body,
  surfaced to the client as derived can-checks (disabled buttons with reasons).
- Attachments are first-class: binary blobs saved atomically with the document,
  typed streaming endpoints (HTTP range), `drops <attachment>` on transitions.
- Entity-to-entity fields are references by construction (no `ref` keyword —
  the kind system decides embedded vs referenced). Loading ("include") is
  expressed in queries/commands, not declarations.

Example:

```
entity Order {
  in commerce,
  number: String unique,
  customer: Customer,
  lines: List<OrderLine>,
  rule totalCoversLines,
  lifecycle: state {
    Draft {},
    Placed    { placement: Placement },
    Confirmed { placement: Placement, confirmedBy: User },
    Cancelled { placement: Placement, reason: String },
  }
  payment: state { Unpaid {}, Authorized { authorization: PaymentReference },
    Captured { authorization: PaymentReference, capturedAt: Instant }, ... }
  fulfillment: state { NotShipped {}, Shipped { shipment: Shipment }, ... }
  transitions {
    lifecycle: Placed -> Confirmed requires confirmOrder,
    payment: Captured -> Refunded requires refundPayment(limit)
      where order.total <= limit,
    fulfillment: NotShipped -> Shipped requires shipOrder
      when lifecycle is Confirmed and payment is Captured,
  }
  invariant noShippingCancelled {
    not (fulfillment is Shipped | Delivered and lifecycle is Cancelled),
  }
  scope customerVisibility { customer.owner == user.id unless seeAllOrders, }
  audit full,
}
```

## Mutation model (decided 2026-11-29)

Niklas: "I like that we have clear definitions for how an entity can be
mutated"; "all mutations go through this, no setting of single properties
from commands"; mutations live outside the entity "based on my idea that
only what matters gets opened".

- One concept, the **action**: a named, declared way an entity can be
  created, changed or deleted, written with the single keyword `action`
  (decided 2026-11-29, replacing separate `change` / `create` / `delete`
  keywords). A plain action changes an existing entity: it may edit fields
  (assign, list append/remove, set an Option), move one or more state tags,
  or both. A transition is no longer a separate declaration; it is the
  tag-moving part of an action. The entity's `transitions` block is
  replaced by actions (SPEC §7.12, implemented in E3).
- Creation is an action marked `new`, deletion an action marked `delete`;
  the marker sits after the parameter list. Niklas chose one keyword with
  markers over three keywords so that "how can an Order be touched" is one
  list (`action Order.*`), one file kind, one rule set.
- Every mutation goes through a declared action. Commands never set a field
  directly and there are no generated setters; even a plain edit is a
  (small) declared action.
- Actions are top-level declarations, one per file, tied to the entity by
  name, and must live in the entity's owning group (the ownership rule:
  other groups call actions through commands but cannot declare new ones).
  The entity file says what the entity is (data, states, invariants); the
  action files say how it can be created, changed and deleted. Reading or
  fixing one action opens two small files, not every action;
  counterexamples name the action files on their path.
- Action file layout (decided 2026-11-29): no per-entity folders. An action
  file is named with the entity as a dotted prefix and sits next to the
  entity file: `sales/Order.entia`, `sales/Order.place.entia`,
  `sales/Order.confirm.entia`, `sales/Order.purge.entia`. The path mirrors
  the declaration `Order.confirm`, and an entity's actions sort next to it
  in any file listing. The compiler checks that the file name equals the
  declared `Entity.name` (`E0213`), that the entity exists (`E0218`) and
  that its file is in the same directory (`E0219`), which also enforces the
  owning-group rule (SPEC §7.12.7). Rejected: a folder per entity
  (`sales/Order/Order.entia` plus `sales/Order/confirm.entia`), because it
  repeats the name; Niklas chose the dotted prefix.
- Sketch (syntax not final beyond SPEC §7.12):

```
// sales/Order.entia
entity Order {
    lines: List<OrderLine>,
    lifecycle: state { Draft {}, Placed { placement: Placement, }, Confirmed { placement: Placement, confirmedBy: User, }, Cancelled {}, },
    invariant ...,
}

// sales/Order.place.entia
action Order.place(customer: Customer, p: Placement) new {
    customer: customer,
    lifecycle: Placed { placement: p, },
}

// sales/Order.confirm.entia
action Order.confirm(by: User) {
    lifecycle: Placed -> Confirmed { confirmedBy: by, },
}

// sales/Order.addLine.entia
action Order.addLine(line: OrderLine) when lifecycle is Draft {
    lines.append(line),
}

// sales/Order.purge.entia
action Order.purge() delete when lifecycle is Cancelled

command confirmOrder(id: Order.id) requires confirmOrders {
    let order = load(id)?,
    order.confirm(user)?,
}
```

- Checking: each plain action is one model-checker step. Its `when` is the
  guard, its tag moves fire together (an action may move several dimensions
  at once, e.g. `cancel` moving lifecycle and fulfillment). An action with
  no tag move leaves the abstract state unchanged, so it cannot break a tag
  invariant. The checker collects every `action Order.*` in the program;
  editing an action body without touching its `when` or moves does not
  rerun the model check.
- Creation: a `new` action sets every top-level field and chooses the start
  state of each dimension (default: the first listed); it has no `when`.
  Commands never build entities ad hoc; they call a `new` action. The model
  checker's initial states are the start states of all `new` actions, which
  settles "creating an entity in a later state".
- Deletion (decided 2026-11-29, was open): a `delete` action, optionally
  guarded by `when`, with no body. In the checker it is a step to "gone", so
  it cannot break a tag invariant, but it gets dead-action warnings like
  any other action. What happens to references to a deleted entity is
  decided with references.
- `where` (data preconditions) sit on actions, over-approximated in the
  model checker, and give the client per-entity can-checks. Data rules are
  checked after each action / at command commit; rules spanning entities
  are command-level data rules.
- Commands may touch many entities in one transaction; they coordinate,
  check permissions, and emit events.
- Loading from the database bypasses actions: hydration writes the stored
  properties directly. That is runtime machinery, not user code, and not
  expressible in Entia. Consequence: stored data is trusted to have been
  produced by actions; shape migrations must preserve the invariants (a
  later concern).
- Rejected alternatives: commands editing fields directly (no clear
  definition of mutations); a separate pure `operation` kind beside
  transitions (two concepts for one thing); a `changes { }` block inside the
  entity (every task opens the whole entity); mutations declared from any
  group (other groups could add mutation paths); separate `change`,
  `create` and `delete` keywords (superseded the same day by one `action`
  keyword with `new` / `delete` markers).

## Permissions and identity

- Permission-based, never role-based in code. Permissions are declared things
  owned by groups; roles are runtime data (admin-created bundles). Permission
  implication is declared (`approveTrackVideo implies administrator`).
- Compiler knows the catalog: dead-permission warnings, "what does X unlock"
  queries, auto-derived client enable/hide from the same declarations.
- Scoped permissions: parameterized grants (`approveInvoice(limit: Money)`)
  and row-scope rules on entities, enforced in every query automatically.
- Queries carry the same three layers as commands: call permission, row scope,
  field visibility (`visibleWith seeMargins`).
- Read audit is opt-in per query/entity (`audit reads`, retention declared);
  write audit per-entity default. Audit is never code — the runtime writes
  records from declarations (legally mandated in healthcare; Blåappen's
  BusinessLogEntry validates).
- `context user` is a language-defined ambient binding whose shape the app
  declares as a tagged union of caller kinds (Anonymous, Patient, Professional,
  System...). Scopes match kinds exhaustively — adding a kind refuses to
  compile until every scope decides what it may see. Commands declare caller
  kind (`requires Professional with assessReferral`) and narrow `user` in the
  body. Jobs declare authority explicitly: `runs as system` / `runs as
  scheduledBy`. The context is claims, not a loaded entity; a declared populate
  function is where context and User entity meet. Pure functions cannot see
  `user`.

## Client model

- Elm's architecture, not its syntax or purity: per-screen model, closed
  message union (the screen's interaction contract), one update function as the
  only writer — with direct mutation allowed inside update (centralization, not
  immutability, is the discipline). Cross-screen state in a small shared app
  model.
- `bind model.field` sugar generates field-change messages and update cases
  (kills Elm's input boilerplate) while staying in the message stream, so
  replay/time-travel stays sound.
- Screens own the loop; components are view-level with typed inputs/events;
  compiler generates screen↔component routing (no foldChild hand-wiring).
- Remote data is `Loading | Failed | Ready`, exhaustively matched — unhandled
  loading/error states are compile errors. `fetch command into Message` re-
  enters the loop as data.
- Forms are a language construct bound to a command's input type: fields,
  validation, per-field errors derived from shared declarations; same rules
  client- and server-side.
- Standard component library (tables, forms, dialogs, navigation) with
  accessibility and keyboard handling done; theming via design tokens. Typed
  routes. JS-interop hatch behind a typed interface.
- Automatic query cache invalidation: compiler knows which entities every
  command writes and every query reads → precise refetch, no annotations
  (improves on Wasp's mechanism).

## Persistence (RavenDB only)

- Entity = document root; values and owned lists embed; entity references are
  ids by construction. Command = Raven session = one atomic SaveChanges; change
  tracking is the mutation semantics; optimistic concurrency via change vectors
  → typed conflict errors.
- `audit full` maps to revisions; events/jobs map to subscriptions; typed query
  syntax compiles to RQL; declared static indexes including map-reduce and
  computed/dynamic fields (Traxible's buildable-track filter is the stress
  test); full-text search built in.
- Events emitted by a command persist in the command's transaction (outbox in
  the same session); cross-group handlers consume afterward — ownership and
  atomicity both hold. Raven discouraging multi-aggregate transactions is
  healthy pressure toward events.

## Execution model (WASM)

- Substrate: WASM (WasmGC) on server and client. No JS on the server. A thin
  host (C# or Node — owns the RavenDB client) implements the effect interface
  as capability imports: the sandbox enforces at runtime what the compiler
  proves statically. All nondeterminism crosses this boundary → record/replay
  of production commands and whole UI sessions.
- Things are compile/cache units (content-hashed artifacts); groups are
  compile-time constructs only; the deployable is the link unit — one fused
  core module (component-model boundaries are shared-nothing/copy, so they
  exist only where that is already the declared semantics: between deployables
  (wire/events) and around untrusted per-customer modules).
- Client: model/update/view logic in WASM; fixed thin JS runtime (evolved
  Foldkit) catches events, calls update, applies returned patches — one
  crossing per interaction. Per-screen modules lazy-load.
- Deployment declarations assign groups to deployables; monolith first, split
  by recompiling. Compiler checks split feasibility and names the queries that
  pin groups together. Services may share the RavenDB server; ownership keeps
  collections effectively private.
- Dev loop reload tiers decided by interface hashes: body edit → incremental
  relink (target tens of ms); additive shape change → hot with defaults;
  breaking entity change → reseed dev database from declarative seeds (dev data
  disposable by design). Client state survives relink via message replay.
- Risk to spike in phase 1: WasmGC + component-model maturity in server
  runtimes, incremental-link latency. Fallback: emit C# against the same host
  interface (architecture is target-swappable).

## Toolchain

- Written in Rust: rowan (error-tolerant lossless syntax trees), salsa
  (incremental queries), lsp-server — the rust-analyzer stack; arena/index-based
  ASTs avoid borrow-checker churn. Rationale: construction speed is explicitly
  not a priority; the shipped daemon/LSP latency is; rustc is a free second
  reviewer for AI-authored code nobody reads. Conformance suite stays
  implementation-agnostic (port path open).
- Compiler and editor share one front end; error-tolerant parsing from day one;
  editor-quality milestones are release blockers (Wasp's post-mortem: tooling
  debt killed their DSL).
- Incremental everything: daemon + persistent cache; `check` split from
  `build`; the production backend is never in the AI loop. Budgets as
  CI-tested invariants: check after body edit p95 < 200 ms at 5,000 things;
  impacted-test loop < 2 s.
- Diagnostics: structured JSON, root-cause-first, cascades collapsed, suggested
  fixes, token-lean (an AI reader pays per token). Language server doubles as
  the AI query interface (what's in scope, who calls this, what does this rule
  unlock) and as the "file system" for dynamic browsing.
- Tests deterministic by construction: every effect supplied explicitly
  (`using time = time.fixed(...)`); formatter-propagated effect annotations
  (Ronacher).

## Formal verification (decided 2026-11-29)

Nobody reads the compiler, so machine-checked proofs are the reviewer that
never tires: the AI writes proofs, the human reviews only theorem statements
and trusted definitions. Effort is not the constraint (AI does the work); the
real constraints are language churn, WasmGC semantics availability, the size
of the trusted definitions a human must review, and the trusted runtime base.

- **Entia Core IR**: a small, deliberately stable core calculus the surface
  language elaborates into. Surface syntax may churn in Rust; proofs target
  Core, so they survive language evolution. Frozen early (phase 0).
- **Lean 4** is the proof language. Core semantics in Lean are executable and
  serve as the reference interpreter; the conformance harness runs it beside
  the Rust implementation (differential testing ties proofs to real code).
- Proved in Lean: type and effect soundness; state-abstraction soundness and
  invariant model-checker correctness (data guards over-approximated: sound,
  may give spurious counterexamples); permission/precondition at the edge (no
  mid-body rule failure); row-scope non-bypass against an abstract query
  algebra.
- **Verified checkers**: `entia build` re-checks exported Core IR with Lean
  type and invariant checkers, so the Rust front end is untrusted for
  production builds.
- **Verified backend** (staged, CompCert/CakeML-style): Core -> WasmGC in
  Lean, construct by construct as constructs stabilize, against a mechanized
  WasmGC semantics plus host-interface axioms. Only for production builds;
  the fast Rust codegen stays in the dev loop. Fits the existing rule that the
  production backend is never in the edit loop. Committing to this means the
  C# fallback, if ever used, is unverified.
- **TLA+** (TLC) for runtime protocols, specified before code: outbox +
  subscriptions + handlers, optimistic concurrency, instance-scheduled jobs,
  lazy migrations.
- **Kani** for Rust semantics-contract primitives (integer/decimal/money
  arithmetic, overflow, code points).
- Not proved, tested instead: parser/formatter (round-trip, idempotence),
  salsa incrementality (incremental == from-scratch), LSP, RQL emission,
  client UI. Verus/Creusot and Alloy not used (Occam).
- Trusted base: Lean kernel, reviewed semantics definitions and host axioms,
  Wasm runtime, host, RavenDB, JS patch applier.
- Open: whether a proof-ready WasmGC semantics exists (WasmCert covers Wasm
  1.0/2.0; Wasm 3.0 is authored in SpecTec) — phase 1 spike decides; else we
  write it as reviewed trusted spec.

## Entities-first track (decided 2026-11-29)

- First build milestone is check-only entities: values, entities, state
  dimensions with state-carried fields, transitions with `when` guards over
  other dimensions, invariants model-checked with counterexamples. No
  execution, persistence, commands or UI yet. Milestones E0 (groundwork), E1
  (parse/format/type-check), E2 (model checker + Lean reference); see PLAN.md.
- Decisions made in SPEC.md v0 while doing this:
  - File extension `.entia`; CLI `entia check <dir> [--format json]`.
  - The first listed state of a dimension is its initial state. Settled
    2026-11-29: entities start where their `new` action puts them (see
    "Mutation model").
  - No hyphenated names (decided 2026-11-29, replacing kebab-case from E0):
    invariants, and later permissions and other rule-like names, are
    lowerCamel like fields (`noShippingCancelled`, `approveTrackVideo`).
    Reason: a `-` inside names made spacing significant (`a-b` vs `a - b`),
    which is exactly the kind of rule an AI author trips over. Underscores
    stay banned, so camelCase is the only way to join words.
  - Values may hold entity-typed fields (as references). A value may contain
    itself only through `List`, `Option`, or an entity reference.
  - `unique` only on top-level entity fields of type String, Int, Date.
  - Every entity has an implicit `id`; declaring `id` is an error.
  - Transitions: `dim: A | B -> C when <tag expression>`; guards may not
    mention their own dimension. Tag expressions have `not and or implies`.
  - Counterexamples are deterministic: breadth-first search, transitions
    tried in declaration order; each violated invariant reported once.
  - Diagnostics positions: duplicates at the second occurrence, E0300 at the
    invariant name, E0101 just after the member.
- Decisions made while building E1 (2026-11-29):
  - Parser: hand-written recursive descent over a lossless rowan tree.
    Every member (field, dimension, state, transition, invariant) is an
    error-recovery unit: one syntax error per member, recovery at the next
    `,` or `}`, and the broken member is dropped from all checks.
  - Cascade collapsing: a syntax error in a member that also holds a
    lexer-reported token is not reported; names of declarations whose header
    is broken, and of reserved-kind declarations, are never "unknown";
    unknown-state checks are skipped when a state of that dimension was
    dropped.
  - Missing comma before `}` or before a member on the next line is E0101
    and parsing continues; elsewhere a missing comma is E0100.
  - Diagnostics carry `fix` edits (closest name for unknown types,
    dimensions and states; renamed casing for wrong name classes; inserted
    comma) and `related` (first occurrence of duplicates).
  - Built-in type names are predeclared (declaring `String` is E0200);
    E0208 is reported once per value cycle, at its first file in path order.
  - Formatter layout: declarations, dimensions, `transitions` and invariants
    are multi-line with one member per line; fields, states, transitions and
    tag expressions are one-line (`Placed { placement: Placement, }`). Entity
    members are grouped fields / dimensions / transitions / invariants with
    a blank line between groups. Comments travel with the member that follows
    them; comments inside one-line constructs move to the line before.
  - E0999 (the E0 placeholder) is retired and never reused.
- Dimension syntax (decided 2026-11-29, Niklas): a state dimension is
  written like a field, `lifecycle: state { Draft {}, Placed {}, }`, not
  `state lifecycle { ... }`. Reason: a dimension is a property of the entity
  whose value is one of its states, it shares the field namespace (E0204),
  and it leaves room for named, reusable state machines later
  (`lifecycle: OrderLifecycle`). Transitions keep `lifecycle: A -> B`; the
  `state` keyword or the `->` tells the two apart. The keyword-first form is
  a syntax error.
- Decisions made while building E2 (2026-11-29):
  - The state checks (E0300, W0301, W0302) run only on a program with no
    errors from the earlier checks; warnings are reported even when an
    invariant is violated.
  - E0300 carries the shortest counterexample in `path` (empty when the
    initial state already violates), the violating state in `found`, and
    "holds in every reachable state" in `expected`.
  - `entia core <dir>` prints the Core IR of an accepted program as JSON
    (SPEC §11.1). `entia --model-checker "<cmd>" check ...` hands the state
    checks to an external program speaking that JSON (results use
    transition indices). This is how the Lean reference joins the
    conformance suite as a second implementation: `proofs/Main.lean` builds
    `entia-ref`, and `scripts/check.sh` runs every case on both.
  - A randomized differential test (`crates/entia_check/tests/differential.rs`,
    400 random entities) compares Rust and Lean results exactly, and checks
    path validity and minimal length against an independent BFS.
  - The Lean checker is level-by-level BFS (`levels`/`expand`/`addNew`),
    chosen because it makes the proofs short; discovery order equals the
    queue BFS the spec describes.
- Conformance cases carry the milestone that must pass them; later ones run
  as pending, tracked like `sorry`.
- Lean 4.24.0 in `proofs/`, core library only (no Mathlib yet; add it when a
  proof needs it). Semantics in `Entia/Core/StateGraph.lean` are trusted
  definitions; `step_preserves_wf`, `reachable_wf`, `check_complete` (per
  invariant), `counterexample_valid` (real, shortest path) and `check_sound`
  are proved (E2, no `sorry`; axioms only propext, Classical.choice,
  Quot.sound). The W0301/W0302 warnings, the JSON decoding in `Main.lean`
  and the Rust elaboration into Core are tested, not verified.

## Validations against real codebases

**Traxible** (user's Gravitrax catalog app: C#/.NET 10, FastEndpoints, RavenDB,
Foldkit Elm-style TS client): concepts map 1:1. Features folders = 6 groups
with the predicted dependency DAG; behavior-first entities with status guards =
state dimensions (TrackVideo is the showcase: status-dependent fields, hand
EnsureStatus guards); endpoints = commands (hand-written 409 precondition
checks become generated); permission classes with `IPermission<Administrator>`
= catalog + implication; UserEvent closed hierarchy + JSON discriminator
registry = tagged unions with generated encoding; Foldkit = the client model.
Gaps it exposed → attachments, map-reduce indexes, permission implication,
transactional outbox, declarative seeding, auth as customizable flow.

**Blåappen** (large Swedish healthcare platform: ~4,700 server files, Vue
client, EF/SQL 189 migrations, Cosmic/Webdoc/Inera SOAP/FHIR integrations):
confirms at scale. Questionnaire carries Status + ConfirmationStatus +
AlertHandleStatus (multi-dimension state proven; constructor guards like
"publish spec only when Scheduled" = state-carried data); BusinessLogEntry =
legally mandated read audit; form/document definitions are a fluent C# builder
DSL straining against the host language (declarations natively in Entia);
~20 ScheduledAction classes = instance-level job scheduling; Ehrintegration as
separate deployable confirms the deployment design. New requirements it
exposed → localization (typed catalogs per locale AND audience:
patient/professional/admin), audiences (the user-context union), instance
scheduling, versioned user-facing definitions, per-customer modules.

## Prior art (and what to take)

- **Wasp** (nearest relative; retreated from its DSL to a TS SDK 2026-05 —
  post-mortem: tooling debt was the "final nail"; value was concepts, not
  syntax). Steal: concept inventory (auth, entities, queries/actions, jobs,
  crons, email), cache invalidation, auth-with-escape-hatches, one-command
  deploy.
- Typed full-stack academic languages: Ur/Web, Links, Opa, Eliom — proved
  shared types; none targeted LOB.
- LOB languages at scale: SAP ABAP, Microsoft X++, Salesforce Apex (vendor
  prisons); 4GLs (Clarion, Progress ABL, PowerBuilder, FoxPro) — the original
  declarative-LOB wave, killed by platform shifts.
- Platforms: lsFusion, Jmix, OutSystems, Mendix — validate built-in concerns;
  not languages.
- Structured code: Unison (custom VCS cautionary tale), Darklang, Smalltalk,
  JetBrains MPS. Client: Elm, Foldkit.
- AI-first 2025–26 wave (all general-purpose, none LOB): nanolang, Anka
  (arXiv 2512.23214), ll-lang, Synapse; essays: Ronacher "A Language for
  Agents" (2026-02), Simon Willison on LLMs lowering language-launch costs.
- The combination — AI-first + LOB-specific + full-stack typed + real
  language — appears unclaimed.

Ronacher's agent findings incorporated: results over exceptions; no macros; no
barrels/aliasing; greppability; dependency-aware builds; one uniform
pass/fail command; effect markers with formatter propagation; effect-mocked
tests; trailing commas/diff stability; braces over whitespace (we agreed after
analysis: formatter can only fix what syntax makes redundant).

## Build plan (summary — full detail in PLAN.md in the repo)

- Phase 0 Foundations: repo layout (Rust workspace), SPEC.md v0 (grammar,
  kinds, semantics contract, diagnostics format), conformance harness, AI
  authoring doc (SKILL.md style).
- Phase 1 Vertical slice (go/no-go): lexer/parser/formatter; checker subset;
  host interface v0 + thin host; WasmGC spike with recorded verdict; client
  spike (one screen, patch applier, one wire call); mini-invoices example.
- Phase 2 Checkers: ownership, DAG, permission catalog, reachability model
  checker with counterexamples, edge preconditions, diagnostics v1.
- Phase 3 Loop: salsa end-to-end, daemon, persistent cache, test impact, dev
  server reload tiers + reseed, CI budget benchmarks.
- Phase 4 Editor: LSP, VS Code extension, tree-sitter, cross-wire navigation.
  Editor parity release-blocking thereafter.
- Phase 5 LOB breadth: forms, component library, user-context/auth, jobs,
  attachments, audit/outbox, typed queries + cache invalidation, migrations,
  deployment/sandboxed customer modules, localization, wire evolution,
  record/replay debugger.
- Phase 6 Dogfood: rebuild a Traxible slice; agent benchmarks; feed back into
  spec.
- Formal methods threaded through: Core IR + Lean reference interpreter
  (phase 0), slice soundness proofs + Kani (1), checker proofs + verified
  checkers (2), row-scope proof + TLA+ protocol specs (5), and Phase F, the
  staged verified Core -> WasmGC production backend (alongside 3–6).

Working rules: spec first; tests are memory (every bug → regression test);
one green milestone per session; fresh-eyes review by non-author agents;
every soundness-relevant spec section gets a Lean theorem statement;
budgets are CI invariants; production backend never in the AI loop.

## Open questions

Reusable entity parts (proposed 2026-11-29, not confirmed): a standalone
`machine` used as a dimension type, invariants proved once, users may only
add `when` guards to its actions (restriction preserves invariants); a
`part` bundling fields, rules, machines and its own actions, pulled in with
`use`.
Invariant syntax: keep `invariant name { ... }` or write it like a member,
`name: invariant { ... }`, to match the dimension syntax (Niklas, 2026-11-29:
leave as is for now, revisit later). State-space size: the checker explores
the product of all dimensions explicitly; no limit or budget yet (measure
against the perf budget when entities grow).
Query syntax details (paging, row-scope weaving, map-reduce declarations);
shape migration syntax; wire evolution/versioning (clients, services, public
APIs); identity provider plug points (OIDC, Swedish e-id); interop fences (JS
components, .NET libraries, SOAP/FHIR clients); configuration values;
declarative seeding details; localization design; audiences; instance
scheduling syntax; versioned form/document definitions; per-customer feature
configuration; WasmGC/component-model maturity (phase 1 spike decides);
mechanized WasmGC semantics for the verified backend (phase 1 spike decides).

## Naming

Language: **Entia** (Latin plural of *ens* — "entities"; Occam's razor motto).
Repo folder named `entia-language` because an unrelated C# game-dev ECS
framework already uses "Entia". File extension and CLI naming to be settled in
phase 0 (candidates: `.entia`, `entia check/test/build`).
