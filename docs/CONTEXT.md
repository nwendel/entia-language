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

## Core principles

Agreed 2026-11-30. These guide the design; they do not describe it. The order
is deliberate: earlier principles win when two pull in different directions.

**1. Written by AI.**
The AI is the main author, so design for what AI gets right every time.

**2. Readable by developers.**
A developer must be able to review and trust code they didn't write.
(Developers, not end users.)

**3. A fast feedback loop.**
Edit → check → fix must be fast, because that loop is how the code gets
built.

**4. Catch mistakes early.**
Prefer making errors impossible, then proving them absent, then checking at
runtime. Never rely on review alone.

**5. One obvious way.**
Every concept has one way to write it. Fewer choices mean fewer mistakes and
easier reading.

**6. Honest guarantees.**
The language says exactly what it proves and what it doesn't.

## Design decisions

What the principles have led to so far. These describe the design and can
change; the principles above are what a change is judged against.

- **Change only through actions.** Aggregates change only through declared
  actions. Commands coordinate actions and never set fields directly.
  Since 2026-12-09 (built in D1) creating is done by named `constructor`s
  and deleting by `deletion`s, both their own concepts beside actions.
  A command stores a new aggregate with `insert`, keeps a change with `save` and removes one
  with `delete` (see "Constructors" and "Deleting is a
  database effect").
- **Actions are atomic.** An action makes all its changes or none (it can
  `fail`), and invariants hold after every step.
- **Commands are all-or-nothing.** One transaction, even across groups: a
  failing action aborts the command and nothing is saved. Cross-service work
  gets sagas later.
- **Identity decides the kind.** Values are immutable. Anything with identity
  and a lifecycle is an aggregate, or an entity inside one.
- **One declaration per file.** The path is the identity, for example
  `sales/Order.confirm.action.entia`.
- **A small, proven core.** The surface syntax can change. Core IR stays
  stable and is backed by Lean, with a stated trusted base.
- **Declare facts, write sequences.** Rules are declarative, and each
  imperative piece has exactly one job (update functions are the only writers
  of UI state; commands coordinate; pure functions compute). Explicit code
  over generation; roughly 70% declarative and 30% imperative.
- **No second way in.** No macros, no new operators (the existing ones can
  be defined for your own types, 2026-12-09), no build-time
  code, one canonical formatter, and no abbreviations in names (word-list
  checked, small sanctioned list: id, url, http).
- **Enforcement order.** Unrepresentable by types, then proven over the
  graph, then checked at the declared edge.
- **Guarantee levels.** Rules are proved on an aggregate, checked within a
  command, and reconciled across services.

## Concepts

Entia has a fixed set of concepts (value, aggregate, function, ...). Each
declaration you write, such as `value Money`, belongs to one of them, and
each concept has compiler-enforced rules:

| Concept | Rules |
| --- | --- |
| value | Immutable, structural equality (Money, DateRange). Embedded in documents. |
| aggregate | Identity, mutable, tracked, persistable; equality by id; referenced (never embedded) |
| function | Pure, no effects, usable in shared code |
| query | Reads aggregates/external systems, changes nothing |
| action | The only way an existing aggregate is changed: a named, declared action (`action Order.confirm(...)`), one per file; creating is a `constructor` and deleting a command's `Db.delete` (both decided 2026-12-09, replacing the `new` and `delete` action forms); in the aggregate's owning group; edits fields and/or moves state tags |
| command | Coordinates writes: loads aggregates, calls declared actions on one or many; never sets fields directly; one transaction; permissions/validation/audit apply here |
| job | Command triggered by schedule, event, or instance-scheduled action |
| event | Immutable record of something that happened |
| screen / component | Client UI (Elm-style) |
| permission | Declared guard referenced by code |

No services: each function/command/query stands alone with its own contract
(one declaration per file). Effects are a small fixed capability set (Db, Http, Dom,
Time, Random, Log...) declared in signatures, checked against
shared/server/client placement.

## Groups, files, browsing

**Status (Niklas, 2026-12-09):** groups as described below are NOT settled;
they are open for design and discussion. Imports (next section) do not
depend on them: an `import` names a folder.

- One declaration per file, plain text, path = identity, group derived from top-level
  folder. Git/GitHub native — no custom VCS (Unison's codebase store is the
  cautionary tale).
- Groups are coarse business areas (~5–20 per app; ~20 at Blåappen scale), for
  enforcement: aggregate ownership (only the owning group declares the
  actions of its aggregates; commands of any group that `may use` it call
  them, see "Commands coordinate across groups") and declared acyclic
  dependencies (`may use`). Reads mostly free
  (whether an owning group can hide fields is an open question).
  Organization/browsing is NOT groups' job.
- Browsing is always dynamic: the language server computes views (by group,
  aggregate, relationship, task). No named saved views (Niklas, 2026-11-30,
  dropping the earlier idea): opening the relevant declarations must be easy
  enough that saving a view is not needed. CI bot summarizes structural changes in PRs (new dependencies,
  loosened permissions). In the editor, views are writable composed
  documents (see "Composed views in the editor").
- Cross-group references are group-qualified at use sites
  (`invoicing.approveInvoice`) — greppable, no aliasing, no re-exports/barrels.
  (Superseded for now by explicit imports, below: names are imported and
  then written short.)

## Imports (decided 2026-12-09, implemented in X13)

Discussed with Niklas in the thread "Design imports between groups";
SPEC.md §1.5.

Decided by Niklas:
- **All imports are explicit. Nothing is imported automatically, not even
  `standard`.** Replaces "a program has nothing to import" of §7.21.
- The keyword is `import`; a folder's import file is `imports.entia` (the file is
  named after the keyword). Imports go in `imports.entia` (every file of the
  folder), at the top of a file (that file only), or both.
- Renamed 2026-12-10 (Niklas): keyword `import`, files `imports.entia` /
  `imports.shared.entia`, to free `uses` for effects (the keyword was
  `use` and the files `uses.entia` / `uses.shared.entia` before). No
  migration: an old `use` line is an ordinary syntax error.
- No renaming (`as`) for now: two imports of one name are an error.
- Paths always start at the program's root folder (no `..`, no relative
  form).
- `standard` is not handled differently from other libraries. Libraries live
  in the program, in `.entia/libraries/<name>/` (Niklas picked `.entia/`
  over `libraries/` and `.libraries/` because more tool things may go there
  later). `entia new`, `entia library add standard`, `entia library update
  standard` write the tool's copy. No versioning yet.
- 2026-12-14 (Niklas, "like dotnet restore"): `entia check`/`run`/`build`
  add `.entia/libraries/standard` when missing and replace it when it
  differs from the tool's copy, instead of `E0266`; `.entia/` is gitignored
  in program folders (only the conformance case about libraries keeps one).
  Line endings never count as a difference (a Windows build embedded
  `\r\n` and reported `E0266` forever); `*.entia` is `eol=lf` in
  `.gitattributes`. Only `standard`; a library list in the project file is
  a later step.

Changed by Niklas later on 2026-12-09 (X14), replacing "import by name":
- **Each entry names one declaration, as it is declared:** its concept,
  its name and, for a function or an operator, the types of its
  parameters, so an entry maps one-to-one to a file name:

  ```entia
  import standard {
      value Int
      value String
      function length(String)
      operator "+"(Int, Int)
  }
  ```

  No more "a name brings all its overloads". `E0262` names the exact entry
  to add (`operator "+"(Int, Int)`).
- **`imports.shared.entia`** (Niklas picked the name so it sorts next to
  `imports.entia`): its imports count for its folder and every folder below
  it; `imports.entia` stays "this folder only". Typically the root folder's
  holds the basics. A shared import nothing below uses is `E0263`; one
  declaration imported in two places one file sees is `E0265`.

Our mechanics picks for X14:
- An `import` is always a block, also for one entry (Niklas, 2026-12-10:
  "one consistent way to write uses"): `import inventory {` / `aggregate
  StockItem` / `}`. A one-line `import folder entry` is a syntax error.
- Concept words: `value`, `shape`, `entity`, `aggregate`, `type` (an
  `intrinsic type`: `List`, `Option`), `function`, `operator`. Parameter
  types by name alone, as in file names (`List`, a stand-in like `Item`);
  `()` for none. The types in an entry only pick the declaration; they are
  not imports themselves.
- A use picks its declaration among all of them (imported or not) and
  then needs that one's import, so the error can name it exactly.
  Standard operators written once for a shape (`operator ">"(Item,
  Item)`) are what `a > b` on a type with only `<` needs; an operator a
  stand-in's limit asks for needs nothing.
- An aggregate's actions come with `aggregate X` (and, when they are
  built, its constructors and deletions too).
- The formatter sorts entries by concept (type, value, shape, entity,
  aggregate, function, operator), then name and types.

Earlier mechanics picks (X13, shown to Niklas, no objection):
- Import by name from a folder (REPLACED by X14 above). An aggregate
  brings its actions. Several names of one folder: a block, one per line;
  the formatter merges and sorts.
- A folder sees its own declarations without imports; a subfolder is a
  folder of its own and inherits nothing. Loops between folders are allowed
  (decide with groups).
- Literals and language words need no import; `-` before a number is part
  of the literal. `and`/`or`/`not`/`implies` are operators of `standard`, so
  they are imported too, also in state conditions (`"implies"`).
- Unknown (`E0264`), repeated (`E0265`), unused (`E0263`, only in a program
  without other errors) and missing (`E0262`, fix adds the `import` line to the
  file) imports; `E0266` for any library other than `standard` (not
  supported yet). A missing or different `standard` is restored by the
  tool since 2026-12-14 (see above).
- The root folder's declarations cannot be imported (folders are
  `lowerName`s; the root has none).
- Declaration names stay unique across the whole program (§6.1) for now, so
  two folders cannot both declare `Invoice` yet; lifting that is its own
  piece of work.
- Implementation: the checker records which declaration each use of an
  operator or function picked; a pass over each file's syntax tree finds
  the names used (types, record literals, calls, operators) and checks them
  against the imports. No Lean change: imports are front-end only and do
  not change what an accepted program means.

## Syntax

- Braces for blocks (decided 2026-11-29 over significant whitespace: a
  formatter can rebuild layout from braces, while a misindent in whitespace
  syntax is valid code with silently changed meaning — the one failure the
  compile-fix loop never catches). Formatter owns all layout.
- `entia format` has zero configuration: the language decides all layout,
  so AI authors need not care about it (decided 2026-12-03). It only formats
  files without syntax errors; it does not repair old syntax. Niklas plans to tune the layout later for readable GitHub
  diffs (all code is AI-written, so diffs are what people read).
- **No migrations from old syntax** (Niklas, 2026-12-09: "the language is
  evolving heavily now and i am the only one using it so no need for
  migrations from old syntax"). The compiler does not recognize forms of
  earlier versions: they are ordinary syntax errors (`E0100`), and the
  examples and tests are simply rewritten when the language changes. So
  `E0102 old-invariant-form`, `E0103 comma-after-member` and `E0220
  transitions-removed` are retired (SPEC §10.3), the words `transitions`
  and `invariant` are no longer keywords, and `entia fix` was removed
  entirely (Niklas picked removing it over keeping it for the import fixes):
  diagnostics still carry a `fix` that describes the edit, and the author
  (in practice the AI) applies it. No new old-form diagnostics or migration
  tooling unless Niklas asks.
- **Parameter and argument lists are laid out by width** (Niklas,
  2026-12-10; SPEC §8.2). Both forms parsed already (a line goes on after
  `(` or `,`), so the formatter decides: one line when it fits in 100
  characters, otherwise one item per line with `)` on its own line, for
  declarations and calls alike. Options put to him: A width decides
  (picked: "lets start with A"), B count decides (one line up to 3), C
  always one per line. He noted that **C might fit the language principles
  better** (one way to write it, line-insertion-only diffs even when a list
  grows past the width). Open idea, not built: revisit C if A's occasional
  re-layout diffs bother him. Claude's mechanics: the list that is cut is
  the first one outside any brackets whose items make the line too wide; a
  line too wide because of a long expression stays as it is (expressions
  are not broken).
- **A long lambda breaks after its `=>`** (Niklas, 2026-12-14, "do what
  you think"; SPEC §8.2). A too-wide line that ends with a call whose last
  argument is a lambda keeps `... |> all(lambda question =>` on one line;
  the body goes one level deeper, closing `)` at its end, so nested
  lambdas step in one level each. Breaking before `=>` was weighed (he
  noted Microsoft often breaks before operators); C# keeps `=>` at the
  line end, so after it is. A chain of two or more `|>` is still cut by
  step first.
- **List items on their own lines** (Niklas, 2026-12-14, on the AUDIT
  questionnaire constant: he expected a new line after `},` and the next
  `OptionQuestion {` on its own line; SPEC §8.2). A `[ ]` list whose items
  hold a `{` is always one item per line: `[` ends its line, each item
  starts its own line, `},` ends every item but the last, `]` on its own
  line. Other `[ ]` lists follow the width rule of parameter and argument
  lists (one line if it fits). Claude's mechanics: the separator `,` stays
  (as in argument lists), no trailing `,` after the last item.
- Grouping related fields is done with a `value` (`shipping: ShippingInfo,`),
  not with a layout or `group` construct; the formatter keeps its fixed
  order (fields, states, invariants). Decided by Niklas 2026-12-03.
  Open: values are immutable and cannot hold states, so grouping fields
  together with their states needs something else (candidate: a single
  owned `entity` field, no key, with its own states, like E5 owned lists).
- Word-based, readable syntax over short C-style operators such as `??`
  (Niklas, 2026-12-04).
- `:=` sets a value, Ada-style (Niklas, 2026-12-04), so that `=` stays free
  for comparison once expressions come. It is used everywhere source sets a
  value: fields set by `new` (`number := number`), field edits
  (`note := note`, `lines[k].f := p`, `line.f := p`), fields supplied to a
  state (`Placed { placedOn := placedOn, }`), `fail` payloads, `let x :=` in
  commands, and `Name { f := literal, }` literals. `:` stays for types and
  dimensions: declarations, parameters, moves (`lifecycle: Draft -> Placed`)
  and start states in `new` (`lifecycle: Draft`), since those name a
  dimension and its states rather than set a field. The old `:` / `=` in a
  value position is `E0100` with a fix to `:=` (SPEC §3.5). Older entries
  below keep the syntax of their time.
- **A member ends at the end of its line; no commas after members or `}`**
  (Niklas, 2026-12-09, replacing mandatory trailing commas). He found `},`
  odd, and with `a, b := b, a + b` a trailing `,` no longer read as a line
  end, which he never meant it to be. Options put to him on a card: A line
  end ends a member (picked: "lets try A for now, but i am not sure"), B
  drop only the comma after `}`, C `;` after statements and `,` after
  fields. He asked whether A makes whitespace significant: only the line
  break after a complete member matters; indentation and spaces never do,
  so the 2026-11-29 reason for braces still holds. Claude's mechanics: a
  member goes on over a line break while it is not complete (after an
  operator, inside `( )`, before `else` or a binary operator); `,` still
  separates two members on one line (`Money { amount := 1, currency := "EUR" }`,
  formatter opens it anyway); a `,` at a line end or before `}` is an
  ordinary syntax error, `E0100` (see "No migrations from old syntax").
  `E0101 missing-trailing-comma` is retired (codes never change meaning). Commas
  stay inside a line: parameters, arguments, `[ ]` items, several names and
  values. Examples elsewhere in this file keep the syntax of their time.
- Diff-stable constructs; prefix multi-line strings
  (Zig-style); parentheses for calls; pipeline `|>`; keywords over symbols.
- No null, no exceptions: Result/Option, exhaustive match, `?` propagation,
  declared closed error sets.
- Everything the LSP knows must be reconstructable from the files alone
  (mandatory signatures, explicit effects) — no with-LSP/without-LSP split.

## Aggregates and state

- State machines built in, statechart-style. Each state carries its own fields;
  reading state data requires matching the state; transitions are typed
  constructors (moving to Approved demands the approval facts). Shared facts
  live in value bundles that carry forward automatically when names/types line
  up (e.g. `submission: Submission`).
- Multiple independent state dimensions per aggregate (e.g. lifecycle + payment +
  fulfillment). Dependent sub-machines nest as fields inside the states where
  they exist (depth 2 max; deeper suggests a separate aggregate). Transitions
  leaving a sub-machine's scope must guard, carry, or explicitly close it.
- Combination invariants over state tags are proof obligations: the compiler
  model-checks reachability over the transition graph and refuses to compile a
  violating program, producing the counterexample path. Guards used in proofs
  reference other dimensions' tags only (decidability).
- Data conditions are declared preconditions, evaluated before the command body,
  surfaced to the client as derived can-checks (disabled buttons with reasons).
- Attachments are first-class: binary blobs saved atomically with the document,
  typed streaming endpoints (HTTP range), `drops <attachment>` on transitions.
- Aggregate-to-aggregate fields are references by construction (no `ref` keyword —
  the kind system decides embedded vs referenced). Loading ("include") is
  expressed in queries/commands, not declarations.

Example:

```
aggregate Order {
  in commerce
  number: String unique
  customer: Customer
  lines: List<OrderLine>
  rule totalCoversLines
  lifecycle: state {
    Draft {}
    Placed    { placement: Placement }
    Confirmed { placement: Placement, confirmedBy: User }
    Cancelled { placement: Placement, reason: String }
  }
  payment: state { Unpaid {}, Authorized { authorization: PaymentReference }
    Captured { authorization: PaymentReference, capturedAt: Instant }, ... }
  fulfillment: state { NotShipped {}, Shipped { shipment: Shipment }, ... }
  transitions {
    lifecycle: Placed -> Confirmed requires confirmOrder
    payment: Captured -> Refunded requires refundPayment(limit)
      where order.total <= limit
    fulfillment: NotShipped -> Shipped requires shipOrder
      when lifecycle is Confirmed and payment is Captured
  }
  invariants {
    noShippingCancelled: not (fulfillment is Shipped | Delivered and lifecycle is Cancelled)
  }
  scope customerVisibility { customer.owner == user.id unless seeAllOrders }
  audit full
}
```

## Mutation model (decided 2026-11-29)

Niklas: "I like that we have clear definitions for how an aggregate can be
mutated"; "all mutations go through this, no setting of single properties
from commands"; mutations live outside the aggregate "based on my idea that
only what matters gets opened".

- One concept, the **action**: a named, declared way an aggregate can be
  created, changed or deleted, written with the single keyword `action`
  (decided 2026-11-29, replacing separate `change` / `create` / `delete`
  keywords). A plain action changes an existing aggregate: it may edit fields
  (assign, list append/remove, set an Option), move one or more state tags,
  or both. A transition is no longer a separate declaration; it is the
  tag-moving part of an action. The aggregate's `transitions` block is
  replaced by actions (SPEC §7.12, implemented in E3).
- Creation is an action marked `new`, deletion an action marked `delete`
  (both markers superseded 2026-12-09: creating is a `constructor`,
  deleting a command's `Db.delete`); the marker sits after the parameter list. Niklas chose one keyword with
  markers over three keywords so that "how can an Order be touched" is one
  list (`action Order.*`), one file kind, one rule set.
- Every mutation goes through a declared action. Commands never set a field
  directly and there are no generated setters; even a plain edit is a
  (small) declared action.
- Actions are top-level declarations, one per file, tied to the aggregate by
  name, and must live in the aggregate's owning group (the ownership rule:
  other groups call actions through commands but cannot declare new ones).
  The aggregate file says what the aggregate is (data, states, invariants); the
  action files say how it can be created, changed and deleted. Reading or
  fixing one action opens two small files, not every action;
  counterexamples name the action files on their path.
- Action file layout (decided 2026-11-29): no per-aggregate folders. An action
  file is named with the aggregate as a dotted prefix and sits next to the
  aggregate file: `sales/Order.aggregate.entia`, `sales/Order.place.action.entia`,
  `sales/Order.confirm.action.entia`, `sales/Order.purge.action.entia`. The path mirrors
  the declaration `Order.confirm`, and an aggregate's actions sort next to it
  in any file listing. The compiler checks that the file name equals the
  declared `Aggregate.name` (`E0213`), that the aggregate exists (`E0218`) and
  that its file is in the same directory (`E0219`), which also enforces the
  owning-group rule (SPEC §7.12.7). Rejected: a folder per aggregate
  (`sales/Order/Order.aggregate.entia` plus `sales/Order/confirm.entia`), because it
  repeats the name; Niklas chose the dotted prefix.
- Sketch from the design discussion (the implemented E3 syntax and rules
  are SPEC §7.12; a real `new` action must also set every field):

```
// sales/Order.aggregate.entia
aggregate Order {
    lines: List<OrderLine>
    lifecycle: state { Draft {}, Placed { placement: Placement }, Confirmed { placement: Placement, confirmedBy: User }, Cancelled {} }
    invariant ...
}

// sales/Order.place.action.entia
action Order.place(customer: Customer, p: Placement) new {
    customer: customer
    lifecycle: Placed { placement: p }
}

// sales/Order.confirm.action.entia
action Order.confirm(by: User) {
    lifecycle: Placed -> Confirmed { confirmedBy: by }
}

// sales/Order.addLine.action.entia
action Order.addLine(line: OrderLine) when lifecycle is Draft {
    lines.append(line)
}

// sales/Order.purge.deletion.entia  (2026-12-09: see "Deleting is a database effect")
deletion Order.purge() {
    requires {
        isCancelled: lifecycle is Cancelled
    }
}

command confirmOrder(id: Order.id) requires confirmOrders {
    let order = load(id)?
    order.confirm(user)?
}
```

- Checking: each plain action is one model-checker step. Its `when` is the
  guard, its tag moves fire together (an action may move several dimensions
  at once, e.g. `cancel` moving lifecycle and fulfillment). An action with
  no tag move leaves the abstract state unchanged, so it cannot break a tag
  invariant. The checker collects every `action Order.*` in the program;
  editing an action body without touching its `when` or moves does not
  rerun the model check.
- Creation and deletion: since 2026-12-09 (D1) they are not actions. See
  "Constructors" and "Deleting is a database effect". The `new` and
  `delete` action forms of 2026-11-29 are gone.
- `where` (data preconditions) sit on actions, over-approximated in the
  model checker, and give the client per-aggregate can-checks. Data rules are
  checked after each action / at command commit; rules spanning aggregates
  are command-level data rules.
- Commands may touch many aggregates in one transaction; they coordinate,
  check permissions, and emit events.

### Commands coordinate across groups (decided 2026-11-30)

Niklas: commands "are more like a coordinating atomic workflow which
touches multiple things"; "that is ok for now"; long term "we need to
support microservice style things too, where they are in different
places ... maybe the microservice things is not a single command but
something else, with some kind of saga support".

- A command is an atomic workflow: it loads aggregates from any group its
  group `may use`, calls their actions in order, and commits all of
  it or nothing (one transaction). A failing action call aborts the whole
  command. (Stress test G5; the all-or-nothing wording also answers G2,
  whose Lean statement in PLAN 2.7 still needs rewriting.)
- Ownership means: only the owning group declares an aggregate's actions.
  Who may call them is governed by `may use`, which stays acyclic.
- Consequence: every group a command touches is in the same deployable and
  database. The compiler can later name the commands that pin groups
  together.
- Events stay for slow work, external services and other deployables, not
  for one group changing another's aggregates.
- Later, separate from commands: work across deployables (microservices)
  as its own construct with saga support (steps with compensations)
  built into the language (Niklas, 2026-11-30), not a single command.
  Not designed.

### One kind of command (decided 2026-12-22, built 2026-12-23)

Niklas: "there should only be one kind of command where effects are
optional"; "for me it was obvious that we never wanted two different
kinds". Every command is `command name(parameters) { uses { ... }
statements }` with the `uses` block optional; whatever one command can
do, every command can, and only a call of an operation needs its effect
in `uses` (SPEC §7.16). The first kind of W1 (literal arguments only,
entities worked out when checked) is gone everywhere: language, compiler,
prover and Lean reference.

- What the tool prints, one rule for every command (Claude's call, keeps
  today's outputs): the result is printed when the command failed or
  holds aggregates no store was given (what a store would have been
  given), or with `--trace`; every call of a constructor, action or
  deletion is a numbered step (SPEC §12.4).
- A call that fails on every run that reaches it is a build error
  (Option A, 2026-12-23). Since 2026-12-24 so is one that fails on some
  run ("What a call needs is proved", below).
- References are written as identities in commands too:
  `order.assign(ann.key)`; a let is no longer a reference (Niklas's rule
  that a reference is always `Identity<Customer>`).
- A constructor call was the whole value of a `let` until 2026-12-24; it is
  now called in any expression ("Constructors are functions", below).
- An aggregate no store holds is deleted with `order.purge()`; how a store
  deletes one waits for Niklas (below, and PLAN item 2).

### Deleting a stored aggregate (decided 2026-12-23)

Niklas picked `FileDb.delete(order.purge())` over `order.purge()` alone:
"i don't understand how an action would be able to use an effect so it
has to be that". The principle: an action or a deletion never uses an
effect; only the command touches a store.

- A deletion gives a `Deleted<Order>` (an intrinsic type in
  `standard.entities`); every store's `delete` takes one, the same for
  `FileDb`, `MemoryDb` and any later store (one row of the compiler's
  table of store operations, one file per store in `standard`).
- An aggregate a store holds: `FileDb.delete(order.purge())`. Its rules
  run first; the store then has it no more. `order.purge()` alone is
  `E0299`.
- An aggregate no store holds (made in this command): `order.purge()`
  alone, as built in step 2; giving it to a store's `delete` is `E0299`.
- Aggregates only (Niklas, 2026-12-23): an entity is still dropped by an
  action of its aggregate (`lines[l].drop()`), with no store.
- A store never gives a number again (Niklas 2026-12-23,
  "fix numbes", after asking that we stop taking shortcuts): once the
  highest order is deleted, the store keeps its number beside the data
  (`"Order/id": 5` in `db.json`) and the next order gets 6, so an old
  `Identity<Order>` in an invoice never names a newer order. Same for
  every store and type; nothing changes in what a program writes. Effects
  that declare data of their own are still a design of their own
  (PLAN "Shared state").
- Built 2026-12-24 ("Constructors are functions", below): a `let` that holds a
  `Deleted<...>` (`let gone :=
  order.purge()`). Niklas (2026-12-23) wants no fix for this one case:
  it comes with "every call gives a value usable anywhere" (PLAN step
  5), where what a deletion gives reaches its store's `delete` exactly
  once on every path.

### Deleting is a database effect (decided 2026-12-09)

(Creating moved out of actions in the same discussion: see "Constructors".)

Niklas: "isn't that a db effect which a command uses rather than an
action?" Agreed. Actions describe what happens to an aggregate's data: its
fields and states. Loading, saving and removing are what a command does
with the database. Deleting is about storage, not about the domain.

- There are no deleting actions. The `delete` marker on actions is gone
  (D1, 2026-12-09).
- A command will delete an aggregate through the database capability it
  `needs` (effects come later):

```
command purgeOrder(id: Identity<Order>) needs Db {
    let order := Db.load(id)
    let gone := order.purge()
    Db.delete(gone)
}
```

- `deletable when` on the aggregate was proposed and then dropped
  (Niklas was unsure; a rule on the aggregate "becomes a bit weird").
  Replaced by Niklas's own idea, the **deletion** (decided 2026-12-09,
  "perfect"): a declaration of its own whose body is only a `requires`
  block, one per file, several per type, one per purpose:

```
// sales/Order.purge.deletion.entia
deletion Order.purge() {
    requires {
        isCancelled: lifecycle is Cancelled
    }
}
```

  A deletion returns a `Deleted<Order>`, and `Db.delete` takes a
  `Deleted<T>`, so the only way to delete is through a deletion whose
  rules held. A type without a deletion cannot be deleted. Mirrors
  constructor -> `T` -> `Db.insert`.
- Entities too ("lets do it like that for now"): `lines.remove(...)` takes
  a deletion of the entity, `lines.remove(lines[lineId].drop())` with
  `deletion OrderLine.drop() { requires { ... } }`. You cannot append a
  `Deleted<>`.
- **Built in D1** (2026-12-09): `deletion` declarations, aggregate
  deletions called from commands as `order.purge()` (standing in for
  `Db.delete` until effects), and entity removal through a deletion. The
  rules are proved at each use since 2026-12-24. `Deleted<T>` as a type and the
  stores' `delete` came 2026-12-23.
- Open: how a command shows a deletion's condition after `Db.load`; who
  may delete an aggregate of another group (`may use`, groups still
  open); references to a deleted aggregate (a use of `order` after its
  deletion stays `E0244 used-after-delete`); proving the rules at each use.

### Moving entities (parked 2026-12-09)

Can a line move from one aggregate to another, keeping its fields, states
and identity? Niklas parked it ("yes go with that"). Settled so far: no
`release` concept, and you cannot append a `Deleted<>`. Moves between two
lists inside one aggregate are just an action of that aggregate (it sees
both lists, invariants proved). Options for moves between aggregates:

1. Appending a `let` snapshot is a copy, and `from.lines.remove(moving.move())`
   (a named deletion) is the move: `let moving := from.lines[lineId]`,
   remove, then `to.lines.append(moving)`.
2. A named copy constructor makes the new entity from the old one.
3. A rule that appending an existing entity needs it removed through a
   deletion earlier in the same command (Niklas: "i am not sure about
   that").

Niklas also floated that an entity bound to an aggregate can never attach
to another, and "maybe" to identity unique across the whole aggregate.

### Constructors (decided 2026-12-09)

**Added 2026-12-22 (Niklas: "constructors are actions not commands").** A
constructor is a special kind of action: it is read like any other
action, plus its `return`, with one path in the compiler (constructors
with and without `if` are no longer read two ways). Queued in PLAN
"Now and next" as step 5c (one body language).

Niklas: "i do like the action for creating stuff since i probably want
named constructors". Creating actions (`action Order.place(...) new { }`)
are replaced by their own concept, the **constructor**:

```
// users/User.register.constructor.entia
constructor User.register(externalId: String, name: UserName) {
    return User {
        externalId := externalId
        name := name
    }
}

// users/User.importFromHr.constructor.entia
constructor User.importFromHr(record: HrRecord) {
    ...
}

// in a command
let user := User.register(id, name)
Db.insert(user)
```

- **Named:** a type has as many constructors as it needs, each with its
  own name. One per file, beside the type's file, named
  `<Type>.<name>.constructor.entia` (the file-naming rule with the concept
  `constructor`).
- **Clear split:** a constructor makes a new one, an action changes an
  existing one. There is no `new` marker any more.
- **The body works like a function's** (decided 2026-12-09, Niklas:
  "sounds good"): a `requires` block first, then `let`, `if`, `fail` and
  loops as needed, ending with `return Type { ... }`, the same literal
  values use, which sets every field and a start state for each state
  machine (`status: Draft`). A simple constructor is just that `return`.

```
constructor Order.place(customer: Identity<Customer>, lines: List<LineInput>) {
    requires {
        hasLines: count(lines) > 0
    }

    let total := sum(lines)

    if total > 10000 {
        fail NeedsApproval
    }

    return Order {
        customer := customer
        total := total
        status: Draft
        payment: Unpaid
    }
}
```

- **Proved:** the returned literal must set every field and pick a start
  state for every dimension (whether a dimension may be left out and get
  its first listed state is open), and the invariants are proved on what
  is returned. The model checker's initial states come from the start
  states the constructors can return.
- **It returns the new aggregate**; it does not save it. Saving stays with
  the command: `Db.insert(user)`, the same as `Db.delete`.
- **Every field explicit** (Niklas, 2026-12-09): the `return` sets every
  field, Option fields included (`nickname := none`), with no defaults, so
  adding a field makes each constructor choose.
- **Entities too** (2026-12-09): constructors are the only way to make
  entities and aggregates (`OrderLine.create("L1", 2)`); entity record
  literals are gone. Values keep their literals.
- **Built in D1** (2026-12-09): `constructor` declarations whose body is
  one `return Type { ... }` with parameters as field values; `let x :=
  Order.create(...)` in commands; entity constructors called in commands
  and passed to an action's `append`. Not yet: statements before
  `return` (`requires`, `let`, `if`, `fail`, loops) and expressions as field
  values (so `nickname := none` needs a parameter today); invariants proved
  on the returned value; `Db.insert`; `lines.append(OrderLine.create(...))`
  inside an action (needs expressions in actions); entity start states.
- Private constructors were built 2026-12-24 and dropped 2026-12-26 with the word
  `private`. Open: whether
  values get named constructors too.

### Guarantee levels and data rules (decided 2026-11-30)

From the stress test (`examples/stress/GAPS.md`, G1 and G3). Niklas: level
split "sounds good"; data rules "go with that you think, but this might
have to change in the future". Directions only; no SPEC section yet.

- **Three guarantee levels**, stated openly so nobody expects more than
  the language delivers:
  1. Rules inside one aggregate: proved at compile time (tag invariants
     by the model checker; data rules as below).
  2. Rules across aggregates touched by one command: declared on the
     command, checked when it commits; a broken rule is a typed failure
     and nothing is saved.
  3. Rules across deployables (the later saga work): a declared
     reconciliation check that runs afterwards and alerts on drift
     (example: `reservationDrift.query.entia` of the stress sketch, in the
     history of `examples/stress` up to 9328f8a).
- **Data rules** (`reserved <= onHand`): checked locally per action, not
  by state exploration. For each action and each rule of its aggregate
  the compiler proves "rule before, and the action did not fail, implies
  rule after". Decidable for linear integer and decimal arithmetic over
  the aggregate's own fields, so the checker stays finite. Rules outside
  that fragment are checked at runtime after the action (typed failure),
  and the compiler reports which rules fell back. Provisional: Niklas
  expects this may change. Needs expressions in Core first (G6).
  **Superseded 2026-12-08** by "Invariants proved for all inputs": data
  rules are `invariant`s, proved per action by an SMT solver for all
  inputs, and a broken one is always a compile error; no silent runtime
  fallback.
- Loading from the database bypasses actions: hydration writes the stored
  properties directly. That is runtime machinery, not user code, and not
  expressible in Entia. Consequence: stored data is trusted to have been
  produced by actions; shape migrations must preserve the invariants (a
  later concern).
- Rejected alternatives: commands editing fields directly (no clear
  definition of mutations); a separate pure `operation` kind beside
  transitions (two concepts for one thing); a `changes { }` block inside the
  aggregate (every task opens the whole aggregate); mutations declared from any
  group (other groups could add mutation paths); separate `change`,
  `create` and `delete` keywords (superseded the same day by one `action`
  keyword with `new` / `delete` markers).

### Actions that call actions (decided 2026-12-26; replaces private actions)

Niklas: "i also think we need to drop private actions for now", "yes action can
call actions", "but it is just the private part that goes away, so any
action can call any action", and of the invariants: "shouldn't the
aggregate invariant hold after every action?". SPEC §7.13.

- One kind of action. Any action calls any action of its aggregate with
  `self.name(...)`; commands can call every one.
- The word `private` is out of the language: also for constructors (his "yes",
  2026-12-26). `E0229`, `E0242` and `W0303` are retired.
- The invariants of the aggregate, and of the entities in it, hold after every
  action, also a called one. Before the call they may be broken; then what the
  called action needs is proved there from what the caller knows, not from the
  invariants. Where they hold before it (after another call, at the start), and
  the entities it is given keep theirs, what is
  proved of the called action on its own is so there too, and is not proved
  again: a row of calls costs little however long it is (`follows_from_call` in
  the prover; Lean `calls_keep`). A helper that breaks an invariant by itself
  is refused.
- Which invariants the rounds of a loop with a call keep is found by the proofs
  (Claude's choice, under "a smarter prover before more to write"): all of
  them are tried, those not kept are left out until the rest are proved
  together (Lean `rounds_keep`; since G21 one way for every loop, see "What the rounds of a
  loop keep is guessed").
- What can call what as a whole (actions, constructors, deletions, commands),
  and whether anything should be private, is to be reviewed with Niklas: "all this
  what can call what needs a bigger think anyways" (PLAN, "To review with
  Niklas"). Actions on entities are on hold.

### Private actions (2026-11-30 to 2026-12-26, history)

**Replaced in part 2026-12-22 (Niklas: "i expected private actions just
to be a marker on a regular action and rules for how it can be called").**
`private` is only a marker on a regular action: commands cannot call it.
Any action may call any action, private or not (`E0229
calls-public-action` goes). The invariants are checked when the action
the command called is done. A private action can do everything a normal
one can, through the same compiler path. Built in step 5b of PLAN "Now
and next" (one body language; PLAN X1b-4). The text below is the
original decision; where it says calling a public action is an error or
that only public actions are callable from actions, the line above wins.

Niklas: private actions "were basically helpers without introducing a new
concept since they have basically the same syntax, and an invariant isn't
checked after a private action"; "if that can cause confusion then suggest
alternatives".

- A **private action** is a helper: a change action marked `private` in
  front of `action`. Same file layout and rules as any action. Actions
  without the marker are **public**. Keyword: Niklas first picked `helper`,
  then settled on `private` "for now" (2026-11-30) once it was clear that
  private fields are not a decided feature (see Open questions); `helper`
  and an underscore name (`Order._x`) were the alternatives.
- Only public actions are steps, only public actions are callable from
  commands, and invariants (later also data rules) are checked only between
  public actions.
- A call is a body member `name(arg, ...)`: positional arguments, each one
  of the caller's parameters, to a private action of the same aggregate.
  Calling a public action is an error (steps do not nest).
- **Pasted in, not run in sequence** (the point that avoids confusion): a
  public action's step is its expansion, its own moves and edits plus those
  of everything it calls, all reading the state before the step and firing
  at once. There is no state "after a private action", so "invariants are
  not checked after it" needs no special rule. The one-move-per-dimension
  and one-edit-per-field rule (E0222) and E0207 apply to the whole
  expansion, so the order of moves and calls never matters (proved in
  Lean). Rejected: sequential calls, where helpers would see each other's
  moves; that creates hidden in-between states, chains moves (A to B to C),
  and gains nothing a declarative body can use.
- Call cycles are an error (E0231), so expansion is finite (proved).
- Private constructors and deletions, and calls from constructors, are
  reserved for later.
- Checker: steps are the expansions of public actions; counterexample paths
  list only public actions, with `via` on moves a helper wrote; an unused
  private action is W0303. New codes E0228 to E0231.
- Spec: SPEC §7.13. Lean: `proofs/Entia/Core/Private.lean`
  (`fire_perm`, `expand_stable`, `expand_total`, `step_iff`, all proved,
  no `sorry`). Implemented in E4 (2026-11-30): Core v2 carries `private`
  and `calls`; both model checkers run on the flattened aggregate.
- Decided while implementing: a cycle is reported once per group of
  mutually recursive actions, at the first action's call on a shortest
  cycle; a conflict brought in by a call is reported at the call, with the
  first change in `related`.

### Entities, action logic and failure (decided 2026-11-30, implemented in E5)

Niklas (2026-11-30): "lets i have states in lines also and i need an action
to do logic on them"; "we probably need more logic support here with if and
loops etc."; actions should be able to fail on their logic. He picked option
B (owned parts with bounded logic) over lines as separate aggregates (A) and
general `if`/`for`/`while` (C, rejected: unbounded loops break the model
checker's finiteness and the Lean guarantee that a step ends).

**Naming (Niklas, 2026-11-30).** The first design made a line a `value`
with state dimensions. Niklas asked whether state on order lines clashes
with values being immutable, and chose the DDD split instead: the old
`entity` kind became `aggregate` (the unit that is loaded, saved and
checked, with its own file, actions and invariants), and a keyed part with
states became `entity` (`entity OrderLine { lineId: String key, status:
state { ... } }`), living only inside its aggregate. `value` stays fully
immutable, with no states and no key. Everything in this document written
before that day said "entity" for what is now "aggregate"; the text,
including quotes, was renamed mechanically.

- An `entity` lives only as the element type of an aggregate's `List` field
  (an **owned list**, embedded in the aggregate's document). Exactly one
  field is marked `key`.
- Actions change one entity by key (`lines[lineId].status: Open ->
  Picked`), or every entity with `for each line in lines { line.status:
  Picked -> Shipped, }`, where a move inside `for each` filters (entities in
  other states are left alone). `append` starts an entity in its first
  states; `remove` takes a key.
- `if` / `else` on tags (with quantifiers) in action bodies and in
  `for each`; conditions read the state before the step and pick which
  changes happen. Data conditions wait for expressions.
- Quantifiers `all` / `any` / `no lines.status is S` in `when`, `if` and
  invariants.
- Still one atomic step per action; no `while`, no recursion.
- **Failure:** an action succeeds (all changes) or fails (no change, typed
  failure to the caller). Built-in `NotEnabled`, `NotFound`, `DuplicateKey`;
  explicit `fail Name { field: value }`. Failures are listed in the header,
  `fails A | B` (Niklas picked the header list over inferring it from the
  body). A failed action is not a step for the checker. `when` stays the
  precondition clients can show before trying.
- Checker: per owned list a capped count (0, 1, 2+) per entity tag. Sound
  per operation (proved in Lean: `proofs/Entia/Core/OwnedLines.lean`), but
  counterexamples over entities could be spurious (`"approximate": true`; since
  2026-12-25 every run shown is a real one).
- Spec: SPEC §7.14 (entities, logic) and §7.15 (failure). Codes E0232 to
  E0239, W0304.

Decided while implementing E5 (Claude's choices, 2026-11-30; change them
if they turn out wrong):

- **Lowering instead of a new checker.** The counts become ordinary
  dimensions (one per entity tag, states none/one/many) and every action
  becomes the flat actions it can behave as (SPEC §11.2), in Rust and in
  Lean alike. The proved BFS checker runs unchanged and results name steps
  as (action, variant). Cost: a `for each` needs one flat action per
  combination of counts of the tags it touches, so an aggregate's owned
  lists are limited to 8 entity tags together (`E0900`). Lifting the limit
  needs a different encoding (per-dimension counts lose the link between an
  entity's dimensions; a checker with functional steps needs new proofs).
  (The limit is gone since 2026-12-25, see "Proofs trust only written rules".)
- **Core v3** carries an action's body as a tree of statements (moves,
  calls, by-key moves, `append`, `remove`, `for each`, `if`, `fail`)
  instead of v2's `moves` and `calls`, so both implementations expand calls
  and branches in the same order.
- `if`, `for`, `fail`, `else` are not keywords: they are recognised at the
  start of a body member, so no existing name breaks.
- A `new` action starts every owned list with none, one or many entities in
  the start tag (it sets the list from a parameter; the entities in the
  parameter are taken to be new). W1 has to make that true at run time or
  the checker has to learn the tags of passed-in entities.
- Along a call, a list changed by the caller and by the callee is `E0222`
  even when both address it by key: keys are compared by parameter name,
  and that does not cross a call.
- A private action lists its own failures; the caller lists them again
  (`E0238` at the call otherwise).
- `E0239 state-in-value` was new with the rename: a state dimension in a
  `value` pointed to `entity`. (Gone since 3b-2, 2026-12-25: a state is a value.)
- Reserved for later (`E0900`): invariants inside an entity (allowed since
  E6, see "Entities work like aggregates"), calls inside `if`, conditions on data, `fail` in `new`, assigning an entity's key or a
  whole owned list in a change action.
- Proved in W1b (`proofs/Entia/Core/Lowering.lean`): the lowering is
  well-formed and has a step for every run of a whole action on real
  lists. It is also tested against an independent executor and Rust
  against Lean.

### Entities work like aggregates (decided 2026-12-04)

Niklas (2026-12-04): "it is unexpected that an entity and an aggregate
differ so much, they should be more similar". Decided: **full parity**. An
entity gets everything an aggregate has, except what makes an aggregate an
aggregate in DDD: an entity has no file of its own actions, is not
referenced from outside, and lives only inside its aggregate. So an entity
gets the same field edits (`:=`, `append`, `remove`), invariants, and its
own owned lists of entities (nested lists).

**How nested lists are checked (Niklas picked this on 2026-12-04): each
level on its own.** Each aggregate and each entity is checked as its own
small machine: its own states plus none/one/many counts of the entities it
owns directly. A rule lives at the level that owns the data, and `all` /
`any` / `no` read one level down. So an order cannot say `all
lines.parcels.state is Sent`; the line says `status is Shipped implies all
parcels.state is Sent` and the order says `all lines.status is Shipped`.
The limit of 8 entity tags then applied per level (gone since 2026-12-25). The price: an entity's
check does not know its sibling entities, so a guard such as `when no
lines.status is Open` is "might be true" there. That stays sound (a broken
program is never accepted) but could give a false alarm, marked approximate (gone
2026-12-25: every rule is proved, and every run shown is a real one).
The alternative, one flat check that counts every combination of line
state and parcel counts, was rejected: an entity with 2 states owning
parcels with 2 states already needs 3^18 (387 million) abstract states.

Steps (PLAN.md E6, E7):

- **E6 (done 2026-12-04).** `lines[key].f.append(p)` / `.remove(p)` and the
  same on the loop's entity in `for each`; invariants inside an entity over
  its own dimensions (SPEC §7.14.8). Claude's choices: an entity invariant
  becomes, per owned list of that entity, an aggregate invariant `Each list
  expr` in Core, lowered exactly ("no entity has a tag that breaks it"), so
  it needs no approximation and the existing proofs extend to it; it is
  reported at the invariant in the entity's file and named
  `list.invariant`. An entity invariant cannot read the owning aggregate:
  that would tie the entity to one owner. In the run form a list edit on an
  entity field is a `Set` whose value is `Appended p` / `Removed p`, so the
  executor's proofs about `Set` cover it.
- **E7a (built 2026-12-12, Claude's mechanics).** Each entity type that
  owns lists gets a **level**: a Core aggregate built by the front end
  from what every aggregate action can do to one such entity (by identity
  or in a `for each` on it), with whatever it reads outside the entity
  tried both ways. Both model checkers check levels unchanged, so no new
  proof is needed for the checker; that a level covers every real run is
  E7c's soundness statement. Inside the aggregate's `for each`, a
  condition on the loop entity's lists was `E0900` at first (it makes
  the aggregate's count map nondeterministic); lifted 2026-12-22, see
  "E7 (done)" below. Running nested lists is E7b (built 2026-12-12): the Lean
  executor gets recursive `REntity.lists`, and the deep identity check
  runs after the per-list one, so the reported key of the old programs is
  unchanged. No new syntax: paths
  `lines[l].parcels[p]`, `for each parcel in line.parcels`.
  E7c (proved 2026-12-12, Niklas picked "Full proof"): Lean computes the
  level bodies itself from the run form and the audit checks Rust's
  levels cover them; `levels_safe` proves an accepted level's invariants
  for every entity of its type at every depth. Mechanics (mine): the
  aggregate's own lists are treated as an entity's (`RAggregate.asEnt`),
  so one proof covers every depth; the changes of one entity by
  identity are run as a group (`Chg`, `childChgs`), which is one level
  step; what the front end guarantees is a hypothesis (`PathOk`).
- **E7 (done 2026-12-22).** Entities that own lists of entities, checked
  level by level as above; nested `for each`; entity invariants with
  quantifiers over the entity's own lists; (done 2026-12-12) an entity's
  constructor picks its start states and supplies their fields, like an
  aggregate's. The last reserved piece, a condition in `for each` on the
  loop entity's own lists (`if line.parcels |> all(lambda parcel =>
  parcel.shipping is Sent)`), was built 2026-12-22 (SPEC §7.14.10 item 4).
  Mechanics (Claude's, no new syntax): Core gets a tag atom `Sub(all,
  list, dim, states)` relative to the loop entity. On the aggregate it is
  "either way per entity": the `for each` lowering gives each tag one
  outcome per truth value of the body's `Sub` atoms and counts the
  entities per (tag, outcome) **class** (SPEC §11.2); with no `Sub` atom
  this is exactly the old lowering. On the loop entity's level it is the
  exact `All` / `Any`. In Lean the `for each` semantics takes an oracle
  per entity (`LExpr.fill`), the executor fills it from the entity before
  the step (`subOf`), and every existing proof (`lower_steps`,
  `run_safe`, `levels_safe`, the verifier simulation) was redone for it,
  no `sorry`. The verifier (§7.44) treats such a condition as an unknown,
  as it does any condition it does not read.

### Invariants proved for all inputs (proposed 2026-12-08)

Niklas (2026-12-08): code written in Entia should be proven; invariants on
entities and aggregates proved "for all input, similar to how it is done in
[Dafny]/Lean", and code that breaks an invariant is a compile error. Full
design with worked examples: `docs/VERIFICATION.md`. Steps X1, V1 to V5 in
PLAN.md. **V1 built 2026-12-13** (SPEC §7.44): invariants of an aggregate
that read its fields, alone or with tests of its own states, proved per
constructor and per change action; nothing new to write beyond the
expression in `invariants { }`. **D2 built 2026-12-13** (SPEC §7.25.1):
constructors of aggregates have `requires`, `let`s and expressions as
field values, so `balance >= 0` follows from a rule `balance >= 0` of the
constructor; the rules are read at run time (`NotEnabled`) and known to
the proof. **V2a built 2026-12-13** (SPEC §7.45): invariants of an
entity may read its fields (with tests of its own states), proved per
constructor of the entity and per change of one of its entities in an
action, at any depth; constructors of entities have `requires` (rules on
parameters only), proved at build time for the literals a command gives.
**V2b/V2c built 2026-12-13** (SPEC §7.45.8-9): an aggregate's or
entity's invariant may read the entities of a list with ordinary list
functions (`lines |> all(lambda line => line.quantity < 100)`); the
prover knows what `append`, `drop`, a change by identity and `for each`
leave, and Lean proves those steps sound. **V2d built 2026-12-13**: Lean
proves entity steps sound too (`entity_sound`). **2026-12-23 (PLAN step 4)**: entity steps replaced by one step per action that proves every rule, of the aggregate and of every entity at any depth, over the aggregate the action gives back (`entityGoals`; Lean `entity_rules_sound`, proved with `action_sound`, no `sorry`; `remove` from a list is followed too). **V3 built 2026-12-13**
(SPEC §7.46; Niklas: go for V3, prefer a smarter prover over new
syntax): sums and counts need no hints. The prover reads a loop that
only adds to its `var`s exactly, so `sum` and `count` of `standard` stay
plain Entia, and it works a sum out with facts proved once in Lean
(`proofs/Entia/Core/Sums.lean`): factors come out, `append` / change by
identity / `drop` / `for each` give the old sum plus or minus the item's
term, the rest is a function `P` with `P(t) - P(t-1)` the term. An
example of a broken sum is shown only when its sums are those of a real
list. Claude's choice: `fact`, `lemma`, `by induction on`, `using`,
`E0312`, `E0313` NOT built (no case needs one; if one does, the prover
learning it comes first, per Niklas's standing rule). The worked example
`raisePrices` (`line.price := line.price * factor`) waited for changes of
an entity that work a value out of its data; **built as E8 2026-12-14**
(SPEC §7.12.13, Niklas picked it): inside `for each`, a field may take an
expression reading the loop entity's fields (as before the step), worked
out for every entity before any change, in list order; `raisePrices` is
proved with no hint. Claude's mechanics: run form `ForEach.values` + `Set
(field, Each slot)`; proof steps state each slot as a `ListMap` of the
list before the step; an entity's own invariant on such a field is proved
from the value's expression on the entity before the step (entity step
gets the entity as a whole as a parameter; review fix 2026-12-14). Next: V4, or those entity
changes. **V4 built 2026-12-13** (SPEC §7.47; Niklas: "do v4"): nothing
new is written. When the proof of an action has an example, the prover
first looks for a real run to it (a constructor and up to three actions
before the action, every such run looked at, numbers from 0 to 100
first, entities made by their constructors) and shows it as command lines that can be pasted into a
command (`E0310`); the conformance tests re-run every such run in the
Lean executor, which must find the invariant broken after the last call.
With no run, it looks for helper invariants of simple forms over the
fields the invariant reads (a field against a number or another field, a `Bool` field, each optionally under
`dimension is State implies`) that every constructor makes true and every
action keeps, and if the action is proved with them names the ones
needed (`E0311`, `suggested`). Asked Niklas 2026-12-13 whether the
compiler should name the helper (built, recommended: every invariant
stays written in the program) or use it silently. With neither, the
example stays `E0310` and says no run of up to five calls was found.
**V4b built 2026-12-14** (SPEC §7.47.2, §7.47.4, §7.47.5; Niklas: "ok
lets do 2"): still nothing new is written. (1) Runs of any length: when
no short run is found, Z3's solver for Horn clauses (Spacer) is asked
about runs of every length at once (only for aggregates without lists:
it reads no lists, sums or text functions). If it says a run exists,
the run search goes on up to fourteen calls and shows the shortest; if
none that short, the message says a longer run gets there. If it says
none exists, the set it found is offered as helpers (rendered as Entia:
`spent + reserved <= limit`, `left = right`), and with no writable
helper the error is `E0311` "no run of any length gets there". "No run"
is never claimed when a search was incomplete. Claude's mechanics
choice: Spacer decides, but the shown run always comes from the
ordinary search, so it is read like every other run and re-run in the
Lean executor; Spacer's answer is never trusted for acceptance. (2)
Entity invariants: an action that breaks an invariant of an entity of
the aggregate's own owned list gets a run too, read with the aggregate's
steps so the broken entity is the executor's (lists inside entities: not
yet). (3) Helpers also over options (`status is Held implies seat is not
none`), the sums, counts and `all(...)` terms the invariants write
(`total = lines |> sum(lambda line => line.price)`), all fields (not only
those the invariant reads), and Spacer's findings; the simple forms are
named first, and `a = b` is preferred over `a >= b`.

- `invariant` takes full expressions over the data of the aggregate or
  entity it sits in (`total = sum line in lines: line.price *
  line.quantity`, `quantity > 0`). `rule` is dropped: one keyword.
- Per action (and per `new`), `entia check` proves by induction: if
  all invariants hold before, the `when` guard holds and the action
  succeeds, they hold after, for all parameter values. Failed paths change
  nothing; an action called by another is proved on its own and again at the
  call, right after which the invariants hold (changed 2026-12-26); commands need
  nothing. Tag-only invariants stay with the model checker, whose reachable
  tag set is given to the solver as a fact. (Changed 2026-12-25: every invariant
  is proved by the solver, and nothing else is a fact; see "Proofs trust only written
  rules".)
- No loop invariants are ever needed: Entia has no `while`, and a `for
  each` cannot edit the aggregate, so it is a map, encoded as a quantified
  formula.
- Three outcomes: proved; broken (`E0310`, with a concrete before / input /
  after that the compiler has re-run through the executor, so it is never
  a solver artefact); can't prove (`E0311`, with the reason and a suggested
  hint).
- Hints, word-based: `fact <expr>,` (intermediate step), `lemma` (own file,
  optional `by induction on <list>`), `using lemma(args),`. Sums over lists
  need induction, which SMT solvers do not do; common facts (sum and count
  over append, remove, one changed element, a `for each` map) are a
  built-in library proved in Lean.
- Solver: Z3, statically linked into the `entia` dev tool, version pinned,
  deterministic resource budgets, results cached by VC hash. Nothing ships
  with the `.wasm`.
- Lean: the VC generator is written in Lean too and proved sound against
  the W1b executor (`vc_sound`); Rust and Lean generators are compared in
  the conformance run. Trusted: Z3's "valid", the SMT-LIB encoding, the
  Lean kernel. With `--certify` (V5, built 2026-12-13, SPEC §7.48) Lean
  re-proves every formula Z3 proved and its kernel checks the proof, so Z3
  leaves the trusted base; what stays trusted is the encoding and its word
  for word reading as a Lean theorem. Decided (Claude, mechanics): Lean's
  own `grind` with hints proved in the same file, not cvc5 proof
  certificates reconstructed in Lean (that would ship a second solver and
  pull in Lean-SMT and Mathlib); `Real` reads as `Rat` (every `Decimal` is
  a fraction); a proof Lean does not find is `E0314 not-rechecked`;
  Lean 4.24.0 pinned with the proofs, found through `ENTIA_LEAN`, elan or
  `lean`. Products of two unknowns (V5b, 2026-12-14, Niklas asked why
  they were rejected): Lean is handed the steps a nonlinear proof is made
  of, the product of every two comparisons of the formula (as Mathlib's
  `nlinarith` does), each proved in the same file, so nothing new is
  trusted; not Z3's own proof replayed (its nonlinear engine's proofs
  are not available in a form Lean can check without Mathlib).
- Values (decided 2026-12-08, "Values"): value invariants are assumed
  wherever a value appears, proved wherever one is built (literal, `with`
  copy, function result); a function's `requires` is proved at each call;
  outside input is checked once at the command edge by generated code
  (widened 2026-12-10 to every process boundary, failure
  `BrokenInvariant`; see "Functions never fail; invariants are checked at
  process boundaries").
- Supersedes the runtime fallback for data rules in "Guarantee levels and
  data rules". Levels 2 and 3 are unchanged.
- "Can't prove" is always a compile error (Niklas, 2026-12-08, decision
  card): no marker to check an invariant at run time instead. The fix is a
  hint or a simpler invariant.

### Values (decided 2026-12-08)

Niklas stepped back to look at `value` before more features. Implemented
so far (X1, SPEC §7.17 and §12.8): the comparison symbols, functions,
`with`, and running a function; see "Functions and expressions" below. The
rest is decided and not yet in SPEC:

- **A value carries its own invariants and is always valid** (Niklas).
  `value Money { amount: Decimal, currency: Currency, invariant
  notNegative { amount >= 0 }, }`. A value is immutable, so the rule only
  has to hold where one is built: proved at compile time where an action or
  function builds it (VERIFICATION.md), and checked once where data comes
  in from outside. A command that receives a value breaking its rule is
  rejected before it runs, with a built-in failure naming the value and the
  rule (Claude's pick; authors write nothing).
- **Comparisons use math symbols** (Niklas): `=`, `/=`, `<`, `<=`, `>`,
  `>=`, one form only, no word forms such as `is at least`. The "no
  C-style operators" rule is about cryptic ones like `??`. Not equal was
  first `<>` (Claude's pick); Niklas changed it to `/=` on 2026-12-21
  (Ada style, matching `:=`). `<>` is no longer a token: no migration
  and no special diagnostic for it, as for every old form.
- **Operations on values are named functions** (Niklas), not `+` on values:
  `total := add(price, fee)`. No operator overloading stays. (Replaced
  2026-12-09: operators can be defined, see "Operators, intrinsics and
  the standard library".) A function
  states what it needs (`requires a.currency = b.currency`) and the
  compiler proves it at every call, so a currency mismatch is a build
  error. The `function` syntax is still to be designed.
- **One-field values stay normal values** (Niklas): `value Sku { code:
  String, invariant ... }`, read as `sku.code`. A one-field value may be
  marked `unique` or `key` (lifts SPEC §5.4 and §7.14.1 for them; closes
  G22). No wrapped form `value Sku: String`.
- **Compound keys and compound unique go through a value** (Niklas): any
  value made only of `String`, `Int` and `Date` fields, or of such values,
  may be marked `key` or `unique`, so `number: OrderNumber unique` with
  `value OrderNumber { year: Int, sequence: Int, }` is a compound unique.
  `lines[k]` still takes one key, now a value. No `unique (a, b)` form
  over separate fields.
- **Types match by name; shapes are the one exception** (Niklas,
  2026-12-08). A function that takes a `Customer` takes only a
  `Customer`; invariants hang on the name, so `CountryCode` never fits
  where `Sku` is expected. A **shape** is a declared list of fields,
  `shape Named { name: String, }`, and a function may take one:
  `function greeting(who: Named): String`. Anything that has those fields
  with those types fits automatically (`greeting(customer)`); nothing is
  implemented or declared on the type, as with Go interfaces. Limits that
  keep it sound: a shape has fields only, no invariants and no behaviour;
  a function only reads through it; a shape is allowed only as the type
  of a function parameter, never as a field type. Rejected: types opting
  in (`value Customer is Named`), and mapping functions as the only way.
  Named shapes only to start with (Niklas): no nameless inline form
  (`who: { name: String }`); it can be added later. Niklas worries
  that named shapes crowd the one program-wide pool of declaration names
  (SPEC §6.1); to be solved with groups (names unique per group,
  group-qualified across groups), not now. The word `shape` is
  a placeholder. Open idea: building a value from another by matching
  field names, as state moves carry fields over.
- `with` is only for copying a value with fields changed; lists keep
  `append` and `remove` (no `tags with p`).
- **Copy with changes** (Niklas): `shipping := shipping with { city :=
  newCity, }`. Other fields carry over and the value's invariants are
  proved again for the copy.
- **Lists are always immutable; fields change.** A value and a list never
  change. A field of an aggregate or entity can get a new one:
  `tags.append(p)` means the field becomes the old list with `p` added. No
  two names ever share something that can change, so an author may read it
  as mutation. A future `let x := order.lines` is a read-only snapshot;
  only `for each line in lines` names the live entity. The compiler may
  append in place where the old list is not used again.

### Functions and expressions (implemented in X1, 2026-12-08)

Niklas asked for functions, shapes and the value decisions above to be
built, and for a function without parameters to be an entry point like a
command ("now that we are testing the language more"). Built in three
steps; the first is done:

1. **X1: expressions and functions** (done). `function name(params): Type
   { let x := e, ..., result, }`, one per file, named like its file.
   `entia run demoMoney` runs a function without parameters and prints
   `{ "function", "result", "value" }`.
2. **X2: shapes** (done, SPEC §7.18). `key` / `unique` on values,
   including compound ones, are put off (Niklas, 2026-12-08: "skip key and
   unique for now ... we are just doing stuff with values and that part is
   more connected to entities"); they come back with entity work.
3. **X3: value invariants and `requires` on functions** (done, SPEC
   §7.19), proved with Z3 when the program is checked. A broken rule is
   `E0310` with example values; one that cannot be proved is `E0311`;
   both reject the program (Niklas's decision: no run-time check instead).

Choices made by Claude while building X1 (mechanics; none was put to
Niklas as a question):

- Binding, loosest first: `implies`, `or`, `and`, `not`, comparison,
  `+ -`, `*`, unary `-`, then `.field` and `with { }`. Comparisons do not
  chain; `==` is an error with a fix to `=`.
- `-` is the minus sign. Directly between a name and a letter (`a-b`) it
  stays the "no hyphenated names" error, so subtraction of two names needs
  spaces. `with` is a word only before `{`, not reserved.
- A literal takes the type its place expects (`amount := 100` is a
  Decimal); where nothing says the type, `none` and `[]` are errors
  (`E0249`).
- `Int` arithmetic is checked: a result outside 64 bits ends the run with
  the built-in failure `Overflow`. Wrapping silently was rejected.
- `Decimal` arithmetic is exact, never rounded: `+` and `-` work at the
  larger number of decimals, `*` adds them (`1.5 * 1.5` is `2.25`). It
  holds 18 digits; beyond that is `Overflow`. No division yet, because
  division needs a rounding rule and that is Niklas's choice.
- `<` on text and dates is reserved (`ordering`), no `if` expression, no
  list operations beyond building and comparing.
- Functions cannot call themselves, directly or in a circle (`E0248`), so
  every function ends and the prover can later unfold calls.
- Functions are not yet callable from actions and commands: action bodies
  have no expressions yet (the rest of the old X1 item: PLAN X1b).
- Layout (Niklas, 2026-12-08: the one-line form "doesn't look like what
  we have agreed on with diff friendly format"): a `Name { }` literal and
  a `with { }` are always written open, one field per line, in functions
  and in commands (SPEC §8.2). Everything else in an expression stays on
  its line.
- Shapes (X2), Claude's mechanics: a value fits when it has each field of
  the shape with exactly the same type (a `String` does not fit an
  `Option<String>` field); a shape also fits a shape; a shape is read-only
  (no `with`, no `=`), is never a result and never a field type
  (`E0250`). At a call the function receives just the shape's fields.
  `shape` is not a reserved word, so fields may still be called `shape`.
  Aggregates and entities cannot be passed yet, because nothing can call a
  function with one (X1b).
- **`requires` is a block of named rules inside the body** (Niklas,
  2026-12-08): `requires { sameCurrency: a.currency = b.currency, },`
  first in the function body, then a blank line, then lets and the
  result. Errors name the rule. He first disliked the header form
  (`): Money requires a.currency = b.currency {`) and wanted names; he
  rejected one `requires name: expression,` line per rule (wanted a
  blank line and less repetition) and lines between the header and a
  `{` on its own line ("inconsistent braces"). The block was his idea.
  The word `requires` stays. He asked whether the commas after the block
  and after the result are needed; they stay for now because every member ends
  with a comma (Niklas: "ok, lets keep it").
- **The result of a function is written `return expression,`** (Niklas,
  2026-12-08), not as a bare last line (that was Claude's pick in X1,
  never put to him) and not `result := expression,`. It is the last
  member and there is exactly one for now. When `if` comes to functions,
  early returns inside an `if` are meant to be allowed (Claude's
  proposal, he asked "no early returns?" and then chose `return`); the
  prover takes the failed condition as a fact after the `if`.
- **Functions get both ways to repeat work** (Niklas, 2026-12-09: "i want
  both examples", after seeing fibonacci written with a function that
  calls itself and with a loop). X4 (done): `if` with early `return`, and
  a function may call itself. Claude's mechanics: every block ends with a
  `return` for now (an `if` block that does not return has no effect
  without `var`); the compiler finds the measure that shows the function
  ends by itself (an `Int` parameter or a difference of two; `E0312`
  otherwise, no hand-written measure yet); calls nest at most 1000 deep
  (`TooDeep`), so that both implementations agree and the WebAssembly
  stack is safe; cycles through other functions stay forbidden; the
  proofs of callers know only that the result of such a function is
  valid. X5 (done): `var name := expression,` for names that change, `name :=
  expression,` to change one, and `for each step in 1 to n { }`,
  reusing the loop words of actions; Claude dropped `repeat n` and `a, b
  := b, a + b` from the first sketch. Claude's mechanics: both ends of
  the range are included and computed once; no round when the last is
  below the first; a `return` in a round ends the function; with `var`,
  a block of an `if` need not return any more. A loop whose result must
  satisfy a rule needs what stays true in every round written down
  (shown to Niklas with `takeMany`, examples/stock). Its syntax was put
  to Niklas on a card (2026-12-09): `invariant name { expression },`
  first in the loop (Claude's recommendation, and what is built), or a
  `keeps { name: expression, },` block. The rule holds after every round
  with the loop's name being the round just done.
- **Several vars get new values at once** (Niklas, 2026-12-09: "i liked
  this syntax: a, b := b, a + b,"): `a, b := x, y,` in functions. Claude's
  mechanics: all right sides are computed first, left to right; as many
  values as names; each name a `var`, named once. Also `var a, b := 0, 1,` (Niklas,
  2026-12-09: "i want that too") and, for consistency, `let a, b := x,
  y,` (Claude's addition); the names are in scope only after the
  statement.
- **Invariants are one block with the names inside, everywhere**
  (Niklas, 2026-12-09: "maybe invariants syntax should be more similar
  to requires? so the name comes in the block?", then chose
  "Everywhere" on a card): `invariants { name: expression, },` in loops,
  values, aggregates and entities, like `requires`. The word is the
  plural `invariants` (Claude's recommendation, like `transitions`; he
  asked "invariant or invariants?" and did not object). A body has one
  block; it comes last in a value, aggregate or entity and first in a
  loop. The old `invariant name { expression }` is no longer recognized:
  an ordinary syntax error (see "No migrations from old syntax").
- **No comma after a closing brace** (Niklas, 2026-12-08, an open idea
  then): decided 2026-12-09 as part of a wider change, see "A member ends
  at the end of its line" under Syntax.
- Proofs (X3), Claude's mechanics: an invariant in a
  value reads the value's fields; what a function requires is a block of
  named rules, first in its body (see the next point). Obligations arise where a value is built
  (`Name { }`), copied (`with`) and where a function with `requires` is
  called. Facts: parameters are valid, the own `requires`, the left side
  of `and` / `or` / `implies` (so `a.currency = b.currency and add(a,
  b)...` is the way to guard a call until there is an `if` expression),
  and called functions are read through their bodies (since Y1 a
  function may also state promises in `ensures`, SPEC §7.43). Numbers are proved as unbounded; an overflow stops the run and
  builds nothing. Lists are opaque to the prover. Z3 is linked in
  (`crates/entia_prove`, the `z3` crate with its bundled build; on GitHub,
  since 2026-12-27, the library of the same Z3 release, `scripts/z3.sh`); the
  obligations go to it as SMT-LIB text. The CLI has a `prover` cargo
  feature, on by default; the install scripts fall back to a build
  without it when Z3 cannot be built (it needs CMake, a C++ compiler and
  Python), and that build refuses programs that have something to prove.
  NOT tested on Windows. A command cannot build a value with invariants
  yet (`E0900`), because nothing is proved in commands yet. Open: the
  Lean statement of the guarantee, counterexamples re-run through the
  executor, caching, `W0310`.
- Solved by the file names of 2026-12-09: a function `box` and a value
  `Box` were `box.entia` and `Box.entia`, the same file on Windows; now
  they are `box.function.entia` and `Box.value.entia`.
- Lean: `proofs/Entia/Core/Expr.lean` is the reference evaluator; the
  WebAssembly output is compared with it on every conformance function
  and on random functions (`expr_differential.rs`).

### Operators, intrinsics and the standard library (discussed 2026-12-09)

It replaces "operations on values are named functions, no operator
overloading" from 2026-12-08. **Implemented so far: X6**, operators on
your own values (SPEC §7.20, `examples/operators`); see "X6 as built" at
the end of this section. The standard library and `intrinsic` are
implemented in a first part (SPEC §7.21; "X7 as built"). Everything else
here is design only: the kind shapes, type parameters, `Identity`.
Each point says who settled it. "Niklas" means he decided it; "Claude's
pick" means it was shown to him and not objected to; "open" means not
settled.

**Operators are declared like functions**

- **An operator is declared with the word `operator` and its name in
  quotes** (Niklas, decided; he first chose `function "+"` and then
  changed the word to `operator`). Everything else is as in a function:
  parameters, result, `requires`, body. An operator is used between or in
  front of values; a function is called with parentheses, so the operator
  `"not"` and a function `not(...)` can be told apart. The quotes stay
  (Claude's pick after the change of word): they keep symbol names apart
  from angle brackets, as in `operator "/="<Item: Value>(...)`.

  ```
  operator "+"(a: Money, b: Money): Money {
      requires {
          sameCurrency: a.currency = b.currency
      }

      return Money {
          amount := a.amount + b.amount
          currency := a.currency
      }
  }

  let total := price + fee
  ```

  `requires` is proved at every use, like any call. Errors name the rule
  "of `+` on Money".
- **Only operators the language already has may be quoted** (agreed with
  Niklas; he pointed out that new word operators would also change where a
  line ends). No `"plus"`, no new symbols such as `<+>`. Binding strength
  and line continuation stay fixed by the language.
- **Which ones you may define** (Claude's pick): any of them, when at
  least one side is your own type. What `+` means between two `Int`s or
  `and` between two `Bool`s can never be changed. `and`, `or` and
  `implies` skip their right side only in the built-in `Bool` form (the
  proofs use the left side as a fact); your own `"and"` on your own type
  is an ordinary operator that works out both sides.
- **`"="` and `"/="` are fixed** (Niklas: `=` on values is built in). The
  standard library declares them once for every value, so a second `"="`
  for your value clashes. Proofs, `key` and `unique` rely on equal meaning
  the same. For a looser comparison write a named function.
- An operator has no second, named form (Claude's pick): once `"+"` exists
  for Money there is no `add(price, fee)` unless you write that too.

**`intrinsic` and a standard library written in Entia**

- **The standard library declares every built-in type, operator and
  function in Entia** (Niklas's idea), so everything usable is listed in
  one readable place. **It is called `standard`** (Niklas, decided): a
  group and folder of that name, one file per declaration (`standard/Int.value.entia`),
  always available without naming it. Not `std` (no abbreviations), not
  `core` (that is the proven Core language).
- **The less that is intrinsic the better.** The standard library is a
  small intrinsic core plus regular Entia built on it (`"/="` is
  `not (left = right)`, `">"` is `b < a`), which is checked and proved
  like any program.
- **`intrinsic` goes first, before the declaration** (Niklas, decided;
  he first chose "in the body" and then changed it). It means the
  compiler supplies what would normally stand between the braces. The
  word is his choice (over `builtin`, `native`, `provided`), because it
  is closely tied to the compiler.
- **Braces are always written, also when empty** (Niklas, decided). The
  only content allowed is rules such as `requires`.
- **Only the standard library may write `intrinsic`** (Niklas, decided).

  ```
  intrinsic operator "+"(a: Int, b: Int): Int {
  }

  intrinsic operator "/"(a: Decimal, b: Decimal): Decimal {
      requires {
          notZero: b /= 0
      }
  }

  intrinsic value Int {
  }
  ```

**Kinds as built-in shapes**

- **Built-in shapes name the kinds** (Niklas's idea), fitted by the
  compiler by a type's concept, not by its fields. **`Type` is above all of
  them, and every aggregate is also an entity** (Niklas, decided):

  ```
  Type
  ├── Value
  └── Entity
      └── Aggregate
  ```

  `"="` is declared for `Value`, so entities and aggregates cannot be
  compared with it; compare keys or use a quantifier.

**Generics**

- **Generic functions are allowed in your own programs**, not
  only in the standard library (Niklas, decided). A type parameter may be
  limited by a built-in shape or one of your own:

  ```
  function longestName<Item: Named>(items: List<Item>): Option<Item> {
      ...
  }
  ```

  Inside the body only what the limit promises can be used.
- **A type parameter always states its limit** (Niklas, decided). There is no
  bare `<Item>`; to accept anything, write `<Item: Type>`.
- **Spelling: angle brackets, `<Item: Entity>`** (Claude's pick, used in
  every example; **open**, Niklas has not confirmed). It matches
  `List<String>`. Alternatives shown: `right: same as left` (cannot name a
  list's item type) and a `for any Item: Value` line before the function.
- With type parameters, "both sides are the same value type" is said in the
  declaration:

  ```
  intrinsic operator "="<Item: Value>(left: Item, right: Item): Bool {
  }
  ```

**`List` and `Option`**

- **Declared with the word `type`** (Niklas, decided; replaces the working
  word `container`), because they are not fixed to one kind. Only the
  standard library declares a bare `type`:

  ```
  intrinsic type List<Item: Type> {
  }

  intrinsic type Option<Item: Type> {
  }
  ```

- A `List` or `Option` of values is a value; one of entities is not
  (Claude's pick), so `order.tags = other.tags` works and
  `order.lines = other.lines` is a build error.
- **`List` stays the one spelling for both** (Niklas, tentative: "for now,
  but I am uncertain"). The alternative was a separate name for an
  aggregate's own entities (`Entities<OrderLine>`). Look at it again with
  the entity work.
- Some declarations apply to lists of entities only, such as the indexer
  (Niklas's example):

  ```
  intrinsic operator "[]"<Item: Entity>(items: List<Item>, key: Identity<Item>): Item {
  }
  ```

**Keys**

- **The name is `Identity`, not `Key`** (Niklas, decided 2026-12-09:
  "Key<> is a technical name"). The field marker follows: `identity id:
  String` instead of `key id: String` (Niklas, decided 2026-12-09). Not
  implemented: the compiler still reads `key`; the rename is its own
  piece of work (keyword, formatter migration, every example and test).
- **`Identity<Item>` is the type of an entity's key** (Niklas's form, over
  `key of Item`), allowed only for entities and aggregates.
- **`Identity<OrderLine>` is its own type** (Niklas, decided on a card): a
  plain `String` or a `Identity<Customer>` does not fit where a
  `Identity<OrderLine>` is expected, so ids of different entities cannot be mixed
  up. Built as I1 (2026-12-11), see "Identity as built (I1)" below.
- **What may be a key** (Niklas, confirmed): `String`, `Int`, `Date`, or a
  value made only of those, as decided 2026-12-08. An `Option` of such a
  type may be part of a compound key (`none` equals `none`), but the key
  as a whole cannot be an `Option`. A `List` can never be in a key.
- This rule could get its own built-in shape under `Value` (working name
  `Plain`, Claude's suggestion, **open**), which `key` and `unique` would
  require.

**Open**

- Confirm angle brackets for type parameters.
- `List` for both values and entities, or a second name.
- Values with type parameters (`value Pair<Left: Value, Right: Value>`):
  DONE as X19 (2026-12-15, SPEC §7.49), asked for by Niklas as step 1 of
  `countBy`. A value can hold only values; to pair a value with an entity,
  hold the entity's `Identity<...>`. Mechanics (Claude's picks): each list
  of types is its own value `Counted<String>`, made before checking, so
  nothing below the checker changes; a literal takes its types from its
  fields or its place, or `Counted<String> { ... }`; limits `Type` and
  `Value` only for now.
- The name `Plain`.

**Identity as built (I1, 2026-12-11)** — Niklas: "yes Identity<T :
Entity>"; the type stays `intrinsic type Identity<Item: Entity>` in
`standard`. Claude's picks (mechanics, SPEC §7.14.9):

- `Identity<OrderLine>` is a type of its own over its **base**, the type
  of the entity's `identity` field. It fits wherever the base fits, like a
  refinement (written in a text, passed to a `String` parameter, `line =
  "L1"`), but nothing of the base becomes one: a `String` parameter, `let`
  or function result where an identity is expected is `E0226`, and two
  identities of different entities never mix, whatever their bases.
- Identities come from a literal written where one is expected
  (`order.pick("L1")`), from a parameter, and from a command argument (read
  as the base; an `Int` identity that is not a number is `BrokenInvariant`
  `"Identity"`, like `Order/x`).
- At run time it is its base; Core and the run form never see it.
  `Identity<Order>` (aggregate ids, `Order/1`) was already its own type.
- Magic, flagged: the compiler knows what `Identity<E>` holds (the type of
  `E`'s `identity` field). That cannot be written in Entia today, as for
  `List` and `Option`; it would need a way to name "the type of the field
  marked `identity`" in a declaration.
- Lean: `proofs/Entia/Core/Identity.lean` (fitting never changes what
  runs; nothing becomes an identity it was not already).

**Identity made explicit (I2, 2026-12-11)** — supersedes "fits wherever
the base fits" above. Niklas, thread "Stop literals becoming identities":
Identity isn't a refinement, so it shouldn't behave like one. He picked
"Never as a String" on a card, kept `Identity<>` (rejected declaring each
id as its own value, `value OrderLineId { value: String }`), and said of
the proposal "the rest is perfect"; "that magic is fine for now" (SPEC
§7.14.9):

- An identity is a value with one field, `value`, of the identity field's
  type. Made from: the entity's identity field (a constructor sets it from
  an `Identity<E>` parameter), `Identity<OrderLine> { value := code }`, a
  literal where one is expected (`order.pick("L1")`, `line = "L1"`: the
  general literal rule, as `"Ada"` for a `UserName`), or a command
  argument / store.
- `id.value` gives the base back. Texts still take plain names only, so it
  is shown via `let text := id.value` and `{text}`; `{id.value}` in texts
  is "maybe in the future" (Niklas).
- No automatic conversions either way: an identity is never passed as a
  `String`, named in a text or compared with a `String` (`E0226`).
- Magic, accepted: the compiler fills in `value`'s type, as if it
  generated `value Identity<OrderLine> { value: String }` per entity
  (Niklas: "keep it compiler magic for now since Identity<T> is intrinsic
  anyway"). Open idea, waits for a second use: a word form such as
  `value: identity of Item` (Niklas; `Item.IdentityValue` "doesn't look
  good"). `Deleted<T>` will not need it (it holds a `T`).
- Aggregate ids behave the same (I3; Niklas: "i want aggregates and entity
  ids to behave the same way!"): `id.value` is the number (`Int`),
  `Identity<Order> { value := n }` or a literal number makes one, `{id}` in
  texts is an error (write `"Order/{number}"`). Outside the program it is
  still `Order/1`. In the run form an aggregate id keeps its own type;
  `.value` / making one are explicit no-op conversions (`IdValue`, `IdOf`).

**X6 as built (2026-12-09)** — Claude's picks where Niklas had not
chosen; each is cheap to change:

- **File names.** One declaration per file, and the name is the identity, but
  `+.entia` cannot be a file name (Windows forbids `<`, `>`, `*`). So an
  operator's file is its parameter types around a word for the operator:
  `plus.operator.Money.Money.entia`, `times.operator.Money.Int.entia`, `negate.operator.Money.entia`.
  Words: plus, minus, times, less, atMost, greater, atLeast, not, and, or,
  implies. Error messages say `` `+` for `Money` and `Money` ``; the JSON
  `rule.of` carries the file name.
- **A use is a call.** The checker turns `price + fee` into a call of the
  operator, so nothing below the checker changed: running, the proofs
  (`requires` at every use, invariants of the result, termination) and
  the Lean reference treat an operator as a function.
- **Picking by types.** The operand types pick the operator; a number or
  string literal takes the type the one candidate wants, or its own type
  when several fit (`price * 3` picks `times.operator.Money.Int`, `price * 1.5`
  picks `times.operator.Money.Decimal`). Nothing fits: `E0255`.
- **Every comparison is declared on its own** for now: `<` does not give
  `>`. Deriving them is the standard library's job (X7).
- **Limits of X6:** no `List`, `Option` or shape parameters; at least one
  parameter is a value of the program; operators are used in functions,
  `requires` and value invariants (actions and commands have no
  expressions yet).
- **Steps agreed with Niklas** (PLAN X6 to X9): operators on own values
  (done), the `standard` files with `intrinsic`, type parameters, `Identity`.
  He parked `Identity` (2026-12-09): "right now I am focusing on functions and
  values".

**X7 as built (2026-12-09)** — the first part of the standard library
(SPEC §7.21); Claude's picks, since Niklas asked only for "step 2":

- **The folder `standard/`** at the top of the repository: one file per
  declaration, each with a `///` description. 6 types (`Bool`, `Int`,
  `Decimal`, `String`, `Date`, `Instant`) as `intrinsic value`, 20
  operators on `Int`, `Decimal` and `Bool` as `intrinsic operator`.
- **The files are built into the tool.** A program names nothing and
  imports nothing. A test of the compiler fails when a file and what the
  compiler provides differ, in either direction, so the folder is a true
  list of what exists.
- **The files do not drive the compiler yet.** It still types `1 + 2`
  from its own table. Reading the table from the files is worth doing
  when the folder also holds declarations with a body, which needs
  type parameters (X8). Also waiting for X8: `=`, `/=`, `List`, `Option`,
  and `>` derived from `<`.
- **`intrinsic` in a program** is `E0256`. Declaring `+` for two `Int`s
  in a program was `E0200` (until 2026-12-25, "A name is taken only where it is
  seen").
- **A `requires` block is allowed in an intrinsic** by the grammar (for a
  later division or indexing); none of today's files has one.

**X8 as built (2026-12-09)** — type parameters on functions (SPEC §7.22).
Niklas said "3" to the question whether angle brackets are the spelling,
taken as yes to both the step and the brackets. Claude's picks:

- **Limits `Type` and `Value` only for now.** `Entity` and `Aggregate`
  are recognised and reserved, since a function cannot take an entity
  yet. Inside functions every type is a value today, so the visible
  difference is that only `Value` allows `=` and `/=`.
- **The body is checked once, for every type**, not once per use: an
  error is reported in the function, never at a call. Nothing is known of
  `Item` there (no fields, no `Item { }`, no `with`, no `+`).
- **A use is a function of its own** (`pick<Int>`), made by the checker,
  so nothing below the checker changed, as with operators in X6.
- **Proved for every type by proving it for `String`**: the proofs know
  nothing of a `String` but when two are equal, which is all a type
  parameter allows. Proof messages name the function as written (`pick`).
- **What a type parameter stands for comes from the arguments.** `none` and
  `[]` alone do not say; there is no way to write the type at the call
  (`pick<Int>(...)` is not syntax). Add it if it is missed.
- (Operators of a program have type parameters since 2026-12-25, and "`<` gives
  `>`" is the shape `Ordered`.)
- **`standard` now has its first plain Entia**: `/=` is `not (a = b)`,
  checked like a program and compared with what the compiler does. `=`,
  `List` and `Option` are intrinsic there (`intrinsic type List<Item:
  Type>`). The compiler still does not read the folder at run time.
- **Decided by Niklas the same day:** the type is `Identity<Item>` and
  the field word `identity` (see Keys above); not implemented.

**X11 as built (2026-12-09)** — the compiler reads `standard` (SPEC
§7.21.4). Niklas: "compiler should read standard". Claude's picks:

- **The files are the list of what exists.** The compiler keeps only
  what an `intrinsic` can ask for (the meaning of `Int`, of `+` on two
  `Int`s, ...). Leave a file out and the type or operator is gone.
- **An operator with a body means its body.** A use is checked as the
  body with the operands in its place, so `a /= b` is `not (a = b)`
  because the file says so, not because the compiler knows it. Bodies
  are one `return` naming each parameter once, for now.
- **Still built in, not derived:** `>` and `>=` stay intrinsic. Writing
  `>` as `b < a` in `standard` now works mechanically, but it changes
  what the run form and the proofs show, so it waits for the "`<` gives
  `>`" choice (a limit meaning "has `<`").

**X12 as built (2026-12-09)** — shapes that ask for operators and
functions (SPEC §7.24, `examples/ordered`). Decided by Niklas:

- **A shape may list operators and functions**, like an interface:
  `shape Ordered<Item: Type> { operator "<"(a: Item, b: Item): Bool }`. Any type
  with `<` fits; nothing is declared on the type. He chose this over
  naming the operator in the limit (`<Item: Value with "<">`).
- **A shape is a limit of a type parameter**: `<Item: Ordered>`.
- **`Ordered` lists only `<`**; `standard` writes `>`, `<=`, `>=` once
  for every `Ordered`. He asked "why not force all four?": that repeats
  four near-identical operators per type and lets them disagree.
- **A type may still declare its own `>`** (his point: speed). It wins
  for that type and is proved to give what the one in `standard` gives.
- **Functions may share a name**, each for other parameter types, the
  file named after them (his pick on a card), so that a shape can ask
  for `function describe(of: Item): String`. The files are now named
  `describe.function.Money.entia` (see "File names" below).

Claude's picks:

- The type parameter only as a whole type; at least one parameter is of it.
- A shape that asks for something is only a limit, never a parameter
  type: there the function would have to find the operator at run time.
- An operator with `requires` does not fit (the shape cannot state the
  rule yet). So `Money` with `sameCurrency` on `<` is not `Ordered`; a
  shape that carries rules is the next step if that is wanted.
- A limit by a shape also allows `=` and `/=`.
- `>`, `<=`, `>=` on `Int` and `Decimal` stay `intrinsic` (they are the
  first "own operator for speed"), and a compiler test proves them equal
  to the bodies in `standard`.
- A generic function limited by a shape is proved for each use, not for
  all types.
- Not done: operators with type parameters in a program (`E0900`);
  shapes with several type parameters; one inside `List<...>` (built 2026-12-26); rules in
  shapes.

**No `Self` in shapes (decided 2026-12-10, Niklas).** A shape names the
type that fits it as a type parameter, like a generic function, with its
limit written: `shape Ordered<Item: Type> { operator "<"(a: Item, b:
Item): Bool }`. `Self` is gone, with no migration. Asked why it was not
so from the start: `Self` was borrowed from Rust and Swift traits as a
shortcut; the explicit type parameter reads like the rest of the
language and leaves room for shapes over several types. Claude's picks:
exactly one type parameter (a second is `E0900`); its limit `Type`,
`Value`, `Entity` or `Aggregate` (the last two since 2026-12-26; a shape as its limit is `E0900`); a shape that asks for
something without one is `E0261 without-type-parameter` at its name; a
shape with only fields has none (`E0258`).

### Refinements: `refines` (decided 2026-12-09, implemented in X10)

Niklas asked for "type specializations" and chose the word: `value
PositiveInt refines Int { invariants { isPositive: value > 0 } }`. SPEC
§7.23, `examples/refinements`.

Decided with Niklas (thread "Add refinement types with refines" and the
project chat):

- **"Is a" versus "has a".** A refinement *is* its base: a `PositiveInt`
  goes anywhere an `Int` goes. A value with fields *has* what is in it: a
  `Sku` has a `String` and is not one, so it never fits where a `String`
  is expected. The 2026-12-08 rule "one-field values stay normal values"
  stands for "has a"; `refines` is the "is a" form, not a wrapper.
- **`refines`, not `:`**, because `:` already means "has type".
- **Only rules, no fields** (an error if fields are given), and the rules
  read the value as `value`.
- **Only for values**: the base is a built-in value, a value of the
  program (`value LargeMoney refines Money`) or another refinement; never
  an entity or an aggregate, whose rules are invariants and states.
- **Base to refinement only where it is proved**, like `requires`: `return
  n` with `n: Int` in a function returning `PositiveInt` is a build error
  unless the prover shows `n > 0` there (after `if n > 0`, say). No check
  at run time.
- **Operators come from the base**, and the result is the base type: `n +
  n` is an `Int`, and becomes a `PositiveInt` only where one is asked for
  and the proof goes through.
- **A refined `String` with a maximum length** (Niklas's question): a
  plain `String` given where a `ShortText` is expected is proved or
  rejected the same way. For this the standard library got `length(text:
  String): Int` (`standard/text/length.function.String.entia`), written as a call, not
  `text.length`, since only values have fields.

Claude's picks (mechanics, each cheap to change):

- **At run time a refinement is its base.** Core, the run form, the code
  generator and the Lean executor never see one; the checker keeps the
  refined types on the side for the prover. So no new Lean obligation
  beyond `length`.
- **Where a base becomes a refinement**, the checker marks the place and
  the prover proves each own rule of each refinement in between
  (`E0310`/`E0311` name the rule and the refinement). A parameter, field
  or result of a refinement type gives its rules as facts.
- `PositiveInt { }` is an error; `LargeMoney { amount := ..., currency :=
  ... }` builds a `Money` and proves `large`; `m with { ... }` of a
  `LargeMoney` is a `LargeMoney` again, proved for the copy.
- Inside a `List` or an `Option` a refinement widens freely
  (`List<PositiveInt>` fits `List<Int>`); narrowing there works only for
  literals (`[1, 2]` as `List<PositiveInt>`).
- An operator for a refinement of what the standard library has it for is meant for
  operands that are of the refinement already, and a file may see both (2026-12-26, G8).
  So `plus.operator.PositiveInt.PositiveInt` changes nothing of `+` on two `Int`s.
  (Until 2026-12-25 no operator took a refinement, `E0254`; then a file that saw both
  was `E0200`, and one that saw only the program's used it for every `Int`, with a proof
  that it is one: a rule `value > 0` could not be written there.)
  A limit gets the same one, so `orderBy` and `a < b` agree. For two siblings the program may
  declare a comparison, which is then meant; otherwise they still do not mix.
- New code `E0260 invalid-refinement` (fields, or a base that is not a
  value); refinements in a cycle are `E0208`; a command literal for a
  refinement is `E0900` (`refinement in a command`), as for values with
  invariants.
- `length` counts Unicode characters. The prover treats it as a function
  of the text that is at least 0 and known for texts written in the
  program.
- **Siblings do not mix (decided 2026-12-10, Niklas, option B of thread
  "Compare sibling refinements").** Two refinements that share a base but
  neither refines the other (`UserName` and `ExternalId`, both
  `refines TrimmedNotEmptyString`) are different types, also when neither
  adds a rule. Before, a sibling fit through the shared base: `name = id`
  and `name < id` compiled, and an `ExternalId` passed as a `UserName`
  with nothing to prove. That is sound but hides the mix-ups refinements
  exist to catch. Now a sibling does not fit the other (`E0226`, naming the
  shared base), and `=`, `/=`, `<`, `<=`, `>`, `>=` of siblings are
  `E0226`. Up and down one chain is unchanged (`UserName` with
  `TrimmedNotEmptyString` or `String`). On purpose: pass it to a
  parameter of the shared base (`sameText(a: TrimmedNotEmptyString, b:
  TrimmedNotEmptyString)`). A shorter way: Niklas picked a typed `let
  other: TrimmedNotEmptyString := id` over `id as TrimmedNotEmptyString`
  ("i expect this to be rare anyway"); built in X17: `let name: Type :=
  expression` and `var name: Type := expression` in functions, one name
  only, the place says the type (so `[]`, `none` and refinement
  obligations work there too). Commands keep untyped lets. Arithmetic of siblings stays allowed (`net + tax`). Generic calls
  already behaved this way (`largest(quantity, age)` binds `Item` to the
  first and rejects the second).

### `TrimmedNotEmptyString` and `trim` (decided and built 2026-12-10, X15)

Niklas asked for a common text rule in the standard library:

```entia
value TrimmedNotEmptyString refines String {
    invariants {
        notEmpty: length(value) > 0
        trimmed: trim(value) = value
    }
}

value UserName refines TrimmedNotEmptyString {
    invariants {
        maxLength: length(value) <= 100
    }
}
```

- `TrimmedNotEmptyString` is the first value of `standard` written in
  Entia (no `intrinsic`). A program has it as if one of its own files
  declared it, imported like anything else (`import standard {` / `value
  TrimmedNotEmptyString` / `}`); a program cannot declare the name (until
  2026-12-25: a file that imports it).
- `intrinsic function trim(text: String): String` removes spaces, tabs,
  line feeds and carriage returns at both ends (not a no-break space).
- **Rule (Niklas):** what is `intrinsic` now is provisional. `length` and
  `trim` wait for ways to cut and index text; once those exist, rewrite
  them in Entia and shrink the intrinsic core. standard/README.md keeps
  the list.
- Proofs: the trim of a written text is computed when building; for any
  text the prover knows trimming twice is trimming once, and a trim is
  the text itself or shorter. These three facts are Lean theorems
  (`proofs/Entia/Text/Trim.lean`).
- A command still cannot make a refinement from a literal (`E0900`), so
  `User.create(...)` with an `ExternalId` cannot be called from a command
  yet (examples/users shows the values, a function and the aggregate).

### Functions never fail; invariants are checked at process boundaries (decided 2026-12-10; operation results built as R1)

Discussed with Niklas (thread "how functions can fail by design"). The
question was how to make a refined value such as a `UserName` from text
that may break its rules. Options put to him: `fail` in functions with a
`fails` list (like actions), a `Result` value, a checked conversion
`input as UserName else fail X`, and `requires` only. Niklas: "i am not
sure we are doing failures in functions", then picked checking at the
edges, "invariant checks at process boundaries user input would then be
seen as a process boundary, similar to a webrequest or somthing which
comes from an external service".

- **Functions are total.** No `fail` in functions, no `fails` list; the
  only run-time stop in a function stays the built-in `Overflow`, a fault
  rather than something an author plans for. Failure, with rollback,
  lives in actions and commands only.
- **Process boundaries** are every place data enters the process: a
  command called by a user or client, an incoming web request or queue
  message, the reply of an external service the program calls. Each is
  treated the same way.
- **At a boundary the invariants are checked at run time**, once, by
  generated code, for every value against its type's rules (refinements
  included). These are the only run-time checks of invariants; inside the
  boundary everything is proved when building, and "can't prove is a
  build error" still holds there.
- **The author writes only types**: `command RenameUser(userId:
  Identity<User>, newName: UserName)` with `newName = "   "` never runs.
- **The failure is the built-in `BrokenInvariant`** (Niklas's name; he
  wanted it named after what was checked, over Claude's `InvalidInput`
  and `InvariantBroken`). It lists every broken invariant, not only the
  first, each with the field, the value type and the invariant's name
  (`newName`, `UserName`, `notEmpty`), so a form can show them all.
- Claude's picks (mechanics): a bad reply from an external service fails
  that call with `BrokenInvariant`, handled by the calling action like any
  listed failure, or the command rolls back. Data the program saved itself
  is not a boundary (it was proved when written); migrations that change
  rules are a later question.
- **Changed 2026-12-11 (Niklas), built 2026-12-12 as R1 (SPEC §7.37):**
  every value an operation of an effect gives back is a boundary, data a
  store reads included: `db.json` can be edited by hand, so `FileDb.get`
  and `FileDb.all` check what they give like any other operation. No rule
  is tied to an effect or an operation: what is checked follows from the
  operation's result type alone (refinement rules, value, entity and
  aggregate invariants, different identities in an owned list), and a type
  with nothing to check makes no code. Claude's mechanics picks: the
  command fails at the call with `BrokenInvariant`, entries `{ operation,
  identity, field, type, invariant }` (`field` a path like
  `lines[L1].status.by`, left out for the value itself), inner places
  before the value's own rules; an entity sharing an identity with an
  earlier one of its type in the aggregate (I9) breaks `uniqueIdentity`. Lean: `proofs/Entia/Core/Results.lean` proves the list
  has every broken invariant and nothing else.
- Settles "parsing inside the program": text that should be a `UserName`
  is typed as one at the boundary. If an in-program conversion is ever
  needed, a function returning `Option<T>` plus an `else` unwrap in the
  action is the fallback (the `x else fail NotSet` form under open
  questions); not decided.
- Builds on, and widens, "outside input is checked once at the command
  edge" (Values, 2026-12-08). Waits for the web request and external-call
  work; command parameters of refinement types also need `E0900`
  (refinement in a command) lifted.

### Choices and combinations (discussed 2026-12-09; choices built 2026-12-10 as C1)

Niklas asked in the project chat about `value A is B or C` and `value A is
B and C`. Choices are built (see "Choices as built" below, which replaces
the `else when` form sketched here); combinations are designed
(see "Combinations: `is A and B`" below, which replaces the sketch here)
and not built.

The docs call them **choices** (`or`) and **combinations** (`and`). Other
languages call them union types (or sum types, discriminated unions in F#)
and intersection types (TypeScript's `A & B`).

**Choice: one of several values** (high value, the first of the two to build):

```
value PaymentMethod is Card or Invoice or Swish
```

- A `PaymentMethod` holds exactly one of `Card`, `Invoice` or `Swish`.
- Code branches on which one it has, and the prover checks that every
  case is handled:

```
when payment is Card {
    ...
} else when payment is Invoice {
    ...
} else when payment is Swish {
    ...
}
```

- A choice is itself a value, so it can be the type of a field anywhere,
  aggregates included: `owner: Identity<Person> or Identity<Company>`.

**Combination: all the fields of both** (useful, below choice in value):

```
value Person {
    name: UserName
}

value Contact {
    email: Email
}

value Employee is Person and Contact {
    employeeNo: Int
}
```

- `Employee` has `name`, `email` and `employeeNo`.
- It fits anywhere a `Person` shape or a `Contact` shape is asked for,
  since shapes fit by fields.
- The invariants of both apply (and its own).
- The same field name with different types is a build error.
- The alternative is nesting (`person: Person`), clearer about where a
  field comes from but wordier to use; both stay possible.

**Scope for now:**

- Both are for values only.
- A choice of entities in an owned list (`lines: List<ProductLine or
  ServiceLine>`) is useful but touches the state checker and the proofs;
  it waits for the entity parity work. States already cover many of these
  cases.
- A combination of entities or aggregates is not planned: merging
  identities, states and actions gets messy, and shapes already give
  reuse.

**Open:** whether `is` should replace `refines`, so a refinement reads
`value PositiveInt is Int { invariants { ... } }`, in line with `is ... or`
and `is ... and`. Not answered by Niklas.

### Choices as built (decided and built 2026-12-10, milestone C1)

Built for the guess-the-number game (PLAN 0.5, exhaustive match), in the
thread "Add choices with exhaustive match". SPEC §7.29.

**Each case is its own value** (Niklas, 2026-12-10, option A, "since it is
less work"):

```
value TooLow
value TooHigh
value Correct
value Hint is TooLow or TooHigh or Correct
```

- One declaration per file: `TooLow.value.entia`, ..., `Hint.value.entia`.
  A value without fields is written without braces.
- Making one: `return TooLow`; a case goes wherever its choice is asked for.
- Cases are ordinary values, so they can be reused in other choices, and
  this opens a later `value None` with `String or None` in place of
  `Option`.
- Niklas's worry: A puts every case into the program-wide namespace
  (`TooLow`, `Correct`). Option B, a block `choice Hint { TooLow ... }` with
  cases written `Hint.TooLow`, may be added on top later as sugar.
- The word: "choice" is kept (over union, enum, variant, oneof). Under A it
  is only a docs word; there is no `choice` keyword.

**Branching** (Niklas said "continue" on the card where this was the
recommended form):

```
when hint {
    is TooLow {
        Console.write("Higher.")
    }
    is TooHigh {
        Console.write("Lower.")
    }
    is Correct {
        return
    }
}
```

- Every case is named once; a missing case is a build error (`E0284`).
  There is no `else` arm, so adding a case to a choice points at every
  `when` that must handle it.
- Inside an arm, the name has the type of that case (`is Money { ... }`
  reads `hint.amount`).

Claude's choices (mechanics, change freely):

- A case is a program value (with or without fields) or `Bool`, `Int`,
  `Decimal`, `String`, `Date`, `Instant`; not a refinement, choice, shape,
  entity, aggregate, `List` or `Option` (`E0281`). At least two cases, no
  repeats, no body.
- `when` takes a parameter or a `let` (`when` on a `var` or on an
  expression is `E0900`, as is a choice as an aggregate field);
  `E0282` when the name is not a choice, `E0283` for an arm naming no case
  (or one twice).
- Run form: `{"choice": "Hint"}` types, `Program.choices`, expressions
  `case` and `caseOf`, statement `match` with arms in declaration order.
  JSON output of a case: `{"TooLow": {}}`, `{"Int": 5}`.
- WASM: a struct with the case number and one optional slot per case; the
  last arm is not tested.
- Prover: the case number is between 0 and the number of cases, and the
  facts of the case it names hold; `match` is a chain of branches.
- Lean: `Value.case`, `matchS` lowered to a chain of `if`s; theorem
  `match_case` (the arm run is the arm of the case held), no `sorry`.

**Not built yet:** `when` on a `var` or expression, choices as aggregate
or entity fields, inline `A or B` without a name, choices of entities,
option B, `value None` replacing `Option`.

### Combinations: `is A and B` (decided 2026-12-11, built in X18)

Designed with Niklas in the thread "Design and types for values", so that
`StructuredString` (a text with `{names}` inside, from the thread "Decide
how effects behave when commands fail") can be declared in Entia instead
of being a built-in exception. This replaces the combination sketch under
"Choices and combinations" above.

```entia
value StructuredString is String and TextParts

value Employee is Person and Contact

value Period refines Start and End {
    invariants {
        ordered: startDate <= endDate
    }
}
```

Decided by Niklas:

- **`is` combines and never has a body; `refines` adds invariants and
  takes `and`.** Claude first proposed a body on `is A and B` with extra
  fields and invariants. Niklas: "that seems to lead to refines not being
  needed any more? but it is also confusing for or since you can't do
  extra invariants for those?" A form needing two declarations for one
  idea (`is` without a body, then `refines` of it) he found "really
  annoying". His rule: "refines is about adding invariants and supports
  and; is can be used with both and and or". So `value X is A and B` and
  `value X is A or B` have no body; `value X refines A` and `value X
  refines A and B` may carry an `invariants` block, where rules that span
  both sides go. Extra fields come from one more side (a plain value), not
  from a body. `refines A or B` is not allowed for now.

- **It is both A and B.** An `Employee` goes wherever a `Person` or a
  `Contact` is asked for, and has the fields of both (`employee.name`,
  `employee.email`). A `StructuredString` goes wherever a `String` is asked
  for, with no `toString`, and its parts are still readable. This is the
  same direction as `refines`: a combination fits each of its sides, never
  the other way round. (The earlier sketch only gave the fields and fitted
  shapes; that reading cannot have `String` as a side.)
- **Created flat, for now**: every field of both sides in one block, like
  any value.

  ```entia
  let employee := Employee {
      name := name
      email := email
  }
  ```

  Niklas found giving a side whole (`Person := person`, alone or mixed with
  flat fields) "interesting"; it may be added later.
- **Normal value rules everywhere.** His words: "it should follow normal
  value rules, it is just declaration (and possibly creation in the future)
  which will be different". So two combinations are equal when every part
  is equal, `with` copies and re-proves, and nothing is special about
  `StructuredString`. Compared with a plain `String` it is seen as a
  `String`, so the finished sentence is compared; two `StructuredString`s
  with the same sentence but different names inside are not equal. To
  compare sentences only, on purpose: `let text: String := message`.
- **`refines` stays** (Niklas picked keeping it over `value PositiveInt
  is Int { ... }`). This answers the open question under "Choices and
  combinations".

Claude's picks (mechanics, change freely):

- At most one side is without fields (a built-in such as `String` or
  `Int`, or a refinement of one); every other side is a value with fields.
  `String and Int` is an error. A side is never a choice, a shape, an
  entity, an aggregate, a `List` or an `Option`. `and` and `or` are not
  mixed in one declaration. The same holds for the bases of `refines A
  and B`.
- The invariants of every side apply, and with `refines` its own; all are
  proved where one is created or copied.
- `refines A and B` without invariants means the same as `is A and B`;
  both are accepted.
- The same field name on two sides is a build error, also when the types
  agree.
- The side without fields is written `value := "..."` when creating, the
  word refinement rules already use for it.
- Passing a combination where a side is asked for keeps only that side
  (values are immutable, so nothing can go out of step). Going from a side
  to the combination is not possible; create one.
- Refinement rules for mixing carry over: a combination mixes with its
  sides, and two combinations that share a side are siblings (`E0226`).
- Operators come from the side that has them, and the result is that
  side's type, as for refinements.
- File name as for any value: `Employee.value.entia`.
- `StructuredString` and `TextParts` become ordinary declarations in
  `standard`. `TextParts` has roughly `template: String`, `names:
  List<String>` and `values: List<String>`; exact fields are settled when
  logging is built. The one built-in part left is that writing a text with
  `{names}` makes a `StructuredString`.

Built as X18 (SPEC §7.31). Decided by Niklas while it was built
(2026-12-11): `StructuredString` and everything it uses are plain Entia in
`standard`, nothing `intrinsic` (his standing rule: no compiler magic for
what should be a concept; the library uses the language, only true
primitives are intrinsic). The parts are a list of name/value pairs (he
picked that over two lists side by side and over a `Dictionary`, which
waits for the design of collections, as do tuples like `List<(name:
String, value: Primitive)>`). Names are his: `Primitive` (then `String or Int
or Bool`; every type that is one word since G15, 2026-12-27), `StructuredStringPlaceholder { name, content }`,
`StructuredStringTemplate { pattern, placeholders }`, and `value
StructuredString is String and StructuredStringTemplate`. The one
language rule: a text with `{names}` is a `StructuredString`. Mechanics
(Claude): a combination gets its sides' fields before checking; taking a
side is the run form's `Shape`/`Field`, so Core, WASM and Lean needed
nothing new (`proofs/Entia/Core/Combination.lean` states the layout
facts); side rules are named `Person.named` in diagnostics.

### Actions aligned with values and functions (decided 2026-12-11, built in A1)

Niklas reviewed action, entity and constructor syntax against the
values/functions decisions and said "yes to all" to these seven changes:

1. **`when` on an action becomes a `requires` block**, the first member of
   the body, like functions and deletions. `when` is then only for
   choices. A rule that does not hold when a command calls the action
   fails the command, naming the rule.

   ```
   action Order.confirm(at: Instant) {
       requires {
           hasOpenLine: any lines.status is Open
       }

       lifecycle: Draft -> Confirmed {
           confirmedAt := at
       }
   }
   ```

2. **`|` in state lists becomes `or`**, the word choices use:
   `lifecycle: Draft or Confirmed -> Cancelled`,
   `all lines.status is Shipped or Cancelled`.
3. **`key` becomes `identity`, written in front** (decided 2026-12-09,
   now part of this work); `unique` moves to the front too. Actions take
   the entity's own type; a command still passes a literal.

   ```
   entity OrderLine {
       identity lineId: String
       quantity: Int
       ...
   }

   action Order.pickLine(line: Identity<OrderLine>) {
       requires {
           isConfirmed: lifecycle is Confirmed
       }

       lines[line].status: Open -> Picked
   }
   ```

   `unique number: String`; `order.pickLine("L1")` in a command.
4. **Constructors name every start state** (`lifecycle: Draft`); the
   first case is no longer filled in silently. Matches "every field
   explicit, no defaults" (2026-12-09).
5. **Actions lose `fails` and `fail`.** `requires` is the only way an
   action refuses, as with functions; the failure lists every broken
   rule, like `BrokenInvariant`. `Order.ship` becomes
   `requires { allPicked: all lines.status is Picked or Cancelled }`.
   Revisit after 3–4 real cases, as for functions.
6. **An action parameter may not have the name of a field** of what it
   changes (build error): `note := newNote`, not `note := note`.
7. **Removing an owned entity is `lines[line].drop()`**, calling its
   deletion, instead of `lines.remove(lines[line].drop())`.

Claude's picks, not put to Niklas: actions get the same statements and
expressions as functions (`let`, `if`, calls, full expressions) in place
of the restricted change grammar; only commands have `uses { }`; actions
have no type parameters; the `invariants { }` block already matches.
No migrations: examples, conformance cases and tests are changed directly.

Built 2026-12-11 (A1, SPEC §7.12.1, §7.14, §7.15, §7.25) with these
limits: the full function statements in actions are not built yet (the
change grammar stays); `NotEnabled` does not name the broken rules yet;
an entity's start states had to be its first states (lifted 2026-12-12).

**`NotEnabled` names what did not hold (A2, 2026-12-11, Claude's pick).**
Like `BrokenInvariant`, it carries a `broken` list: every false rule
(`{ "rule": "isConfirmed" }`, with `"action"` when the rule is written in
a private action), or the move whose source did not hold (`{ "move":
"lifecycle: Draft -> Confirmed" }`, with `"key"` for an entity), or every
false rule of an entity's deletion (with `"deletion"` and `"key"`). SPEC
§7.15.1.

**Actions work values out (A2, 2026-12-11).** Niklas picked the first
slice: actions get `let`, any expression after `:=` (field edits and the
fields of a move's target state), rules on data in `requires` and `if` on
data. Mechanics (Claude's picks, SPEC §7.12.11): an action reads its
parameters, its lets and the aggregate's fields by bare name, always as
they were before the step; rules first (all of them, so `NotEnabled` still
lists every broken one), then every value along the chosen way, then the
changes, so an `Overflow` comes before any change fails. Rules on data are
assumed while the prover checks refinements of the fields. The model
checker ignores rules on data (they may hold) and explores both ways of an
`if` on data. Constructors, changes of entities, `for each` and private
actions still take parameters only (`E0900`).

**`start` states (A2, 2026-12-11, Niklas).** Niklas wanted the allowed
start states declared on the state itself and picked the marker: `start
Draft { }`. Every dimension marks at least one (`E0290`), a constructor
names only `start` states (`E0291`), nothing follows from the order of the
states. Entities may mark any of their states too (2026-12-12): the
constructor names one, and an appended entity may be in any start tag. On `Option<State>`
Niklas preferred a state inside another state; he then skipped nesting for
now because the inner dimension would be declared again in every state,
and noted the way out: state machines as their own declarations (`state
Payment { start Unpaid { } Paid { } }`, used as `payment: Payment`).

**States in their own files (A2, 2026-12-11, Niklas: "lets declare states
in their own file and as their own thing").** `state OrderLifecycle { start
Draft { } Confirmed { at: Instant } }` lives in `OrderLifecycle.state.entia`;
a dimension is a field typed by it, `lifecycle: OrderLifecycle`. The same
state declaration may serve several aggregates and entities; other folders
import it as `state OrderLifecycle`. The inline `lifecycle: state { }` is
gone (`E0100`); a state declaration as the type of anything but a dimension
was `E0292 misplaced-state` until 3b-2 (2026-12-25), where a state is a value. Diagnostics about the states point into the
state file. Nesting (a dimension inside a state, carried by same name and
type) stays for later and builds on this.

**Transitions on states (A2, 2026-12-11, Niklas).** Every state declaration
ends with `transitions { Draft to Confirmed  Draft or Confirmed to
Cancelled }` (Niklas picked the word `transitions`, `to` instead of `->`,
and the block form). It is a contract: actions still make the moves, and a
move whose source has no listed transition to its target is `E0294`; no
block is `E0293`. Niklas is not sure yet how actions should write a move,
so they keep `lifecycle: Draft -> Confirmed`; he wants to discuss the
action side next.

**Transitions in actions use `to`; `else` (A2, 2026-12-12, Niklas: "lets
go with a for now to see how it feels").** Niklas was not convinced by
`->`. Options shown: A `lifecycle: Draft to Confirmed { }` (picked,
tentative), C transitions named in the state file and called from actions
(`lifecycle.confirm { }`), D `lifecycle from Draft to Confirmed`, E
`lifecycle := Confirmed { }` (sources from the state file). He needs the
new state's fields set in the same place, and an optional field moving to a
required one with `else`. `else` is an ordinary expression on any option
(`nickname else alias else name`, also in `requires`); in a transition
`owner := owner else fallback` reads the old state's `owner` (SPEC
§7.12.3.2, §7.27.8).

**Old-state fields read by name anywhere (A2, 2026-12-12, Claude's
mechanics).** Niklas asked for the leftover to be fixed: an action's values
read the fields of the state a dimension is in before the step by name,
wherever a top-level move or a top-level `requires` rule fixes which states
it can be in. A field every such state has as `T` is a `T`; otherwise an
`Option<T>`. Picks: the moves of a read dimension are checked right after
the rules (so `NotEnabled` with the move comes before any value); rules
themselves don't read them; names that are parameters, fields or
dimensions keep their meaning, and a name held by two dimensions is not
read; a `let` can't take such a name. Mechanics: the reads are extra
parameters of the action's data function, so the prover, the Lean
expression semantics and the type audit are unchanged; Lean `prepare` adds
`checks` and `reads` (SPEC §7.12.12).

**`unique` dropped (Niklas, 2026-12-11).** "drop the unique stuff from the
implementation for now, we need to discuss that in a design discussion
later before we add it, it is more complex than saying a single value is
unique potentially." `unique` is no longer part of the language (SPEC
§5.4, `E0211` retired). Questions for that discussion: several fields
unique together, unique within what (one aggregate's list, all stored
aggregates of a type, a group), and how a store enforces it. `identity`
stays. Point 5 is
tentative: Niklas (2026-12-11) "the removal of failures from actions seem
limiting, but we will go with your suggestion for now", so named failures
may come back once real programs need them.

### Collections (decided 2026-12-12; P1 and L1 built 2026-12-12)

Thread "Design collections". What Niklas decided, in order:

- **Chains are written with `|>`; the dot is for fields only.** (Widened 2026-12-22: "What the dot means".) "i like
  if . is separate from the chaining", "lets do pipe". `a |> f(b, c)` is
  the call `f(a, b, c)`: only a way of writing a call. The ordinary call
  stays (`count(lines)` and `lines |> count()` are both written); the
  formatter leaves both. The dot form for functions (`name.length`,
  deferred 2026-12-09) is thereby closed: not wanted. Built as P1 (SPEC
  §7.38). Claude's mechanics: `|>` binds like `.field`, tighter than
  every operator, so `lines |> count() > 0` needs no parentheses and a
  rule can read `fulfillment is Shipped implies parcels |> all(...)`; a
  chain that is too wide is laid out one `|>` per line.
- **Lambdas.** Function values exist; `where`, `sum`, `all` and the like
  are ordinary Entia in `standard` that take a function (chosen over a
  list-building expression `[x for each x in xs where ...]`, which would
  have needed special forms for sorting and grouping).
- **A lambda is written `lambda line => line.quantity > 0`**: the word
  `lambda`, the names with `,` between them and no parentheses, `=>`,
  one expression. `lambda total, line => total + line.price`; with a
  type `lambda order: Order => ...`; with no names `lambda => 0`.
  Weighed and rejected: `line => ...` with `(a, b) => ...` (Niklas: "i
  don't like that single and multiple differs"), always parentheses
  `(line) => ...`, `function line => ...` ("looks different than other
  functions"), Python's `lambda line: ...` (the `:` already says "has
  type"). The keyword may change later ("we can always change keyword
  later"). A named function can be given where a lambda can
  (`lines |> where(isOpen)`). No implicit name like `it`.
- **Check first instead of `Option`** for an item that may not be there,
  as for `isInt` / `toInt`: `first` requires that there is one (`any`
  before `first`), and a Dictionary's `get` requires `contains`. Beside
  it `firstOrNone` (Niklas's idea) gives an `Option`; `...OrNone` is the
  pattern (`getOrNone`).
- **State rules use the same form** (Niklas: "i would like it all to be
  regular expressions"): `all parcels.state is Sent` becomes `parcels |>
  all(lambda parcel => parcel.state is Sent)`; `no` becomes `not ... |>
  any(...)`. Built by the thread "Make state rules ordinary
  expressions" on top of lambdas (Q1, 2026-12-12, SPEC §7.7,
  §7.14.5): every rule and condition is one expression; `d is S1 or S2`
  is a comparison; the model checker reads the parts it knows (tests of
  states, `all`/`any` over an owned list with one test, `not`/`and`/
  `or`/`implies`) and a rule with no test of states is a rule on data.
  Mechanics (mine, not put to Niklas): a rule mixing both works in a
  change action's `requires` and `if` (Q2, SPEC §7.7.1: each test of
  states is evaluated before the step and passed to the data function as
  a `Bool`; the model checker takes the data parts as "may be true or
  false"), elsewhere `E0900`;
  `all`/`any` are recognized by name and shape (flagged compiler
  knowledge, proved equal to `standard`'s bodies in Lean,
  Quantifiers.lean, and audited per instance); Core and
  Lean did not change.

- **A parameter that takes a function is written like a header**:
  `keep: function(Item): Bool` (chosen over `lambda Item => Bool` and
  `Function<Item, Bool>`).
- **Names: the SQL/LINQ ones for now** (`where`, `select`, `orderBy`),
  Niklas: "lets keep it sql linq for now, but i am not convinced"; the
  other family is `filter`, `map`, `sortBy`. Bring it up again when
  there is real code to read. `fold` is "very unnatural" to him: no
  `fold` / `reduce` / `aggregate` in `standard` until a case asks for
  it; `sum`, `count`, `any`, `all` and a `for each` loop cover it.

L1 as built (SPEC §7.39), Claude's mechanics: a function that takes a
function is typed once for each use, as a generic function is, with
what it was given; a lambda becomes a function of the run form
(`demo.lambda1`) whose extra parameters are the names it reads around
it. So Core, the code generator and Lean see only functions and calls:
no function values at run time, and no new magic. Consequences a writer
meets: a lambda is only an argument (not kept in a `let`, not
returned); its names may not reuse a name around it (`E0241`, as a
`let`); a lambda is proved on its own, for every value of its names (a
call inside it of a function with `requires` must hold for all of
them), while a call such as `twice(start, lambda n => n + start)` is
read by the proofs with that lambda; a function with `requires`, with
type parameters, or of `standard` is not given by its name yet (write
`lambda n => half(n)`); a function is not called again through a
function it gives (`E0248`).

L1b as built (SPEC §7.40), Claude's mechanics: three intrinsic
functions of `standard` are the whole built-in core of lists: `count`,
`at` (positions from 1 at the time, as `1 to count(items)` counts;
from 0 since L8, see "Positions from 0, item loops" below; the position
is proved to be in the list, so nothing fails at run time) and `append`
(gives a new list). Everything else (`where`, `select`, `sum`, ...) is
to be written in Entia on top of them, in `standard`. The proofs know
the count of every list.

Niklas 2026-12-12: "keep where, i wrote sql style for now so select
goes with that": `where` stops being a reserved word and becomes a
function; the `for each ... where` clause of actions stays until state
conditions are ordinary expressions.

L2 as built (SPEC §7.41): `where`, `select`, `any`, `all`, `sum` (of
`Int`s) and `firstOrNone` are files of `standard` with a body in plain
Entia; a program gets them as if they were its own files, so the
compiler knows nothing about them (no magic: they could be written in
any program). L3 (Niklas 2026-12-12, on a program not being able to
have its own `sum`: "fix that"): functions that share a name may have
type parameters, lists and function parameters, and may share the name
with a function of `standard`; the arguments say which is meant (SPEC
§7.24.5: one without type parameters wins, else the one with; only the
same name with the same parameter types is refused). `standard` got
`count(items, test)`. `first(items, test)` came with `ensures` (Y1,
below).

L4 (Niklas 2026-12-12: "couldn't sum work on a shape that supports +
operator", "and similar"; zero "looks more like a constant" led to
constants, N1): `sum` is written once for `Addable` (`+` and the
constant `zero`), `min`/`max`/`minOrNone`/`maxOrNone`/`orderBy` for
`Ordered`, `contains` for values. No form of `sum` with a start value:
the types it would serve (a Money whose `+` requires one currency) fit
no shape anyway, because an operator with `requires` fits none; that
is the open point (shapes that state rules, or `ensures`). `min` and
`max` require a list that is not empty; since Y1 `select` promises
that it keeps the count and `where` that it does not grow it.

Open, Niklas has not decided: the
types: `Collection<Item>` as the shape that `List`, `Set` and
`Dictionary<Key, Item>` fit (walking a Dictionary gives `Entry<Key,
Item>`), `Dictionary` rather than `Map`, and `Sequence` for something
lazy that is walked once (he is "considering streaming/lazy for
sequences"; Claude's proposal: always finite, so functions stay total;
`where` on a Sequence gives a Sequence, on a List a List).

Claude's mechanics (not put to Niklas): everything stays immutable; a
Set keeps the order things were put in but has no positions; owned
entities stay in `List`; the checker of states and the proofs must know
what `all` / `any` / `count` mean, which is to be proved equal to the
`standard` text in Lean (the other thread's proposal), not only tested.

### `ensures`: what a function promises (decided and built 2026-12-13, Y1; SPEC §7.43)

Niklas, 2026-12-13, on `first(items, test)` needing a proof that there is
such an item: "lets do ensures then", over the proofs knowing `any` by
its name (his rule against compiler magic). A function states what is
true of its result in an `ensures { name: expression }` block after
`requires`; `result` names the result. Each promise is proved once
against the body; callers rely on it where their arguments keep
`requires`. Nothing runs.

How "some item passes" is written was discussed at length and the
outcome matters more than the path. Rejected by Niklas: a function
`exists(from, to, test)` added only to write promises ("sounds weird"),
and an `exists item in items where ...` expression ("too much new
syntax"; he first liked it as "a keyword for sets"). For a moment `any`
was to become `intrinsic`. What was built instead needs neither: the
proofs read a loop that assigns no `var` declared before it exactly
("it returns exactly when some round does"), and the items of a list as
values of their positions. `any` stays plain Entia, and its loop means
"there is a position whose item passes" to the proofs. Nothing is known
by name. Niklas: "perfect"; "i love this about making the prover better
and better", "and that always wins over complicating the language".

Standing rules from this discussion (Niklas, 2026-12-13):

- Making the proofs stronger always wins over adding to the language (a
  keyword, a function, an intrinsic).
- "I don't want a big intr surface in the language"; "we are often
  taking the easy way out with making stuff intri". A new `intrinsic` is
  a last resort and is flagged to him. Planned: a review of all
  intrinsics when the language is more complete, reducing them step by
  step.
- Before design options about proofs are put to him, the prover and the
  checker are read first: "proven at build time" is one of the selling
  points, and options from first principles wasted his time here.

As built: `first(items, test)` in `standard` (`requires found: items |>
any(test)`, `ensures passes: test(result)`); `where` promises its list is
not longer and `select` that it has as many items, so `min()` after
`select` is proved. My choices, not Niklas's: promises are added to
reading the body, not instead of it; a promise holds at a call only
under the callee's `requires`; a function does not call itself in its
`ensures`; `result` cannot be a parameter's name there; `ensures` is a
reserved word. Wart to raise with him: a function must end with a
`return`, so `first` ends with a `return items |> at(0)` that is never
reached (a body that may end where the proofs show it cannot be reached
would remove it; needs the run form and Lean). Open: promises about each
item of what `where` / `select` give (lists that `append` gave are
counts only), promises on actions and commands, counterexamples that
show items.

### Constants (decided and built 2026-12-12, N1; SPEC §7.42)

Thread "Design and build constants". Origin: a generic `sum` over a
shape with `+` needs a zero for an empty list; Niklas found `function
zero(): Item` wrong: "looks more like a constant".

- **A constant belongs to a type, or stands on its own** (G23). Of a type:
  `constant Int.zero := 0`, `constant Order.maxLines := 50`, used as
  `Int.zero`, file `Int.zero.constant.entia`. On its own, as a function is:
  `constant workingDays := [1, 2, 3, 4, 5]`, used as `workingDays`, file
  `workingDays.constant.entia`, import entry `constant workingDays`.
  Until 2026-12-29 it always belonged to a type (Niklas picked "only on a
  type" on 2026-12-12). Changed after the AUDIT and SDQ app: "the idea that
  constants always hang off a type is probably a mistake since i am forced to
  have empty types just to hold some of them" (2026-12-28), "yes go with this"
  (2026-12-29). The guide for which to write, agreed with him: of a type if the
  constant is one of that type or says something about it, otherwise on its own.
- Mechanics of one on its own (mine): it shares its name with no function or
  command (`E0200`), so a name says what it is; a parameter, a `let` or a field in a
  rule of that name goes first and nothing is refused, by the rule there was for a
  function given by its name (SPEC §7.39.3); a constant and a constructor do not
  share a name, since `Order.create(1)` could be either; `constantsOf()` gives only those of
  the type. Several constants in one file is a question of its own (parked).
- **Values are expressions, but only constant ones, proved at build**
  (Niklas: "Constants should support expressions but only constant
  expressions proven at Build"). A list constant with a sum constant
  over it works.
- **Worked out at build by running Entia** (Niklas: "running Entia code
  at compile is fine", "like comp time in some language but without the
  keyword"). The proofs then know each constant's value exactly.
- My picks, told to Niklas: any type the file sees may get constants (a
  program may add `Int.secondsPerDay`), so each constant has its own
  import entry `constant Int.zero`, not brought along with the type; a
  constant that uses itself is an error; shapes ask for
  `constant Item.zero: Item`.
- Mechanics (mine): a constant is a function without parameters named
  `Int.zero` (so `entia run . Int.zero` works); `entia check` proves the
  constants first, runs each in Wasmtime, replaces its body with the
  literal, and proves the rest. Not magic for particular names: `Int.zero`,
  `Decimal.zero` and `Addable` are plain Entia files of `standard`.
- **The type is optional, like `let`** (Niklas, 2026-12-14, picked "Type
  optional, like let" after writing `constant Questionnaire.audit:
  Questionnaire := Questionnaire { ... }` and finding `Questionnaire`
  repeated). `constant Type.name := value`; `: Type` only where the value
  cannot tell it (`none`, `[]`, a number meant as `Decimal`, viewing a
  refinement as its base). The owning type before the dot stays. He asked
  whether constants should just be `let`; decided to keep the `constant`
  word separate. Mechanics (mine): a constant without a type is checked
  as a `let` without one, after the constants it uses; a bare `none`/`[]`
  is `E0249` telling to write the type.

## Permissions and identity

- Permission-based, never role-based in code. Permissions are declarations
  owned by groups; roles are runtime data (admin-created bundles). Permission
  implication is declared (`approveTrackVideo implies administrator`).
- Compiler knows the catalog: dead-permission warnings, "what does X unlock"
  queries, auto-derived client enable/hide from the same declarations.
- Scoped permissions: parameterized grants (`approveInvoice(limit: Money)`)
  and row-scope rules on aggregates, enforced in every query automatically.
- Queries carry the same three layers as commands: call permission, row scope,
  field visibility (`visibleWith seeMargins`).
- Read audit is opt-in per query/aggregate (`audit reads`, retention declared);
  write audit per-aggregate default. Audit is never code — the runtime writes
  records from declarations (legally mandated in healthcare; Blåappen's
  BusinessLogEntry validates).
- `context user` is a language-defined ambient binding whose shape the app
  declares as a tagged union of caller kinds (Anonymous, Patient, Professional,
  System...). Scopes match kinds exhaustively — adding a kind refuses to
  compile until every scope decides what it may see. Commands declare caller
  kind (`requires Professional with assessReferral`) and narrow `user` in the
  body. Jobs declare authority explicitly: `runs as system` / `runs as
  scheduledBy`. The context is claims, not a loaded aggregate; a declared populate
  function is where context and User aggregate meet. Pure functions cannot see
  `user`.

## Effects (decided 2026-12-10, U1; SPEC §7.26)

Discussed with Niklas in the thread "Design effects with guess-the-number
example". Driven by a console game, "guess the number between 1 and 100",
meant to close PLAN 0.5 (effects, then choices with exhaustive match).

Decided by Niklas:
- "Effect" is the concept and the word (`effect Console`), over
  capability, resource or device. Console I/O is an effect; randomness is
  not one yet: the game takes a seed as a parameter and picks the secret
  with a pure function using `remainder` (maybe `Random` later).
- Imports were renamed to free the word: `use` became `import` and
  `uses.entia` became `imports.entia` (commit 6651775).
- A command declares its effects in a `uses` block, first in its body, one
  effect per line ("block for now", after first choosing a one-line list
  `uses Db, Console`); `uses` before `requires`.
- Operations are called by the effect's name, `Console.write(...)`, over
  passing the effect as a parameter or plain words like `write`.
- One file per concept: `Console.effect.entia` (with the `supports` block
  of SPEC §13.4, decided in the deployables thread) and one file per
  operation, `Console.write.operation.entia`.
- Loops stay bounded: the game gives 10 tries with `for each` and stops
  early with `return`; no `repeat until`.
- He was unsure the whole design is right ("we will see"): expect to
  revisit the block form and whether effects need importing.

Claude's choices (mechanics, change freely): only commands have effects
(later jobs, endpoints, read-only ones in queries), functions never
(`E0277`); `uses` imports nothing and an effect is imported like anything
else, which brings its operations; effects are coarse (a finer permission
becomes its own effect, like `DbRead`); a missing `uses` entry is `E0276`
with a fix, an unused one `E0280`; an operation with a result is called
only as the whole value of a `let`/`var`/assignment (anywhere since
2026-12-24, "What a command calls is a value"); `Console.ask` gives
the line as a `String` (in U1 it read its `Answer` type from the typed
let and asked again until the line was one, naming the broken rules;
replaced in U2, below); command parameters (only for commands with
effects, of `Int`/`String`/`Bool` or refinements) come from the command
line and are checked at the boundary (`BrokenInvariant`); `remainder` is
Euclidean and requires a positive divisor. Not in Core or Lean yet (no
`lake` on Niklas's machine when built): tracked as open in PLAN.

Picked while building U1 (mechanics): rules are checked base-most
refinement first; `BrokenInvariant` lists one entry per broken rule, so
that a form can show them all, and an argument that is not of the base type
once, with the base type's name; the console host drops a byte order mark
before the first line (PowerShell pipes one); a failure computed before an
operation (`Overflow`) stops the command before that operation runs.

Changed 2026-12-10 (U2, SPEC §7.27): Niklas, after seeing U1: the
generated ask loop "was way off"; text from outside is text, converting is
program logic with the program's own messages. He rejected a generated
`Guess.from(...)` conversion ("not what i want"); a typed let with else
and `x is Guess` were shown but not chosen. First the plain version with
an option was built: `toInt(text): Option<Int>` tested with `if number is
none` (the absence as none was "not ideal but might work here", then "not
happy about it"). Before it was committed he chose **check first, then
convert** instead ("i think it is better than the option<> solution"):
`Console.ask` gives a `String`; `isInt(text): Bool` says whether it is a
number; `toInt(text): Int` has `requires { isNumber: isInt(text) }`, so
the prover refuses a call that no check guards; then ordinary ifs and a
typed let (`let guess: Guess := number`) that the prover accepts after the
program's own range check. A choice `Int or NotANumber` is kept for cases
with several outcomes or where the "no" carries information (PLAN X11).
Functions stay total: he asked whether functions should fail, with a try
mechanism; Claude advised no for now, to revisit after choices; nothing
else was decided. `is none` and what it tells the `else` side stayed in U2
as a general feature for options. Shortcuts for ask-check-convert wait
until the pattern has been written a few times. The names `isInt` and
`toInt` are Claude's.

Picked while building U2 (mechanics, Claude's choices): the prover treats
`isInt` and `toInt` as functions of the text about which nothing else is
known (the same text gives the same result; exact for a text written in
the program), so what is not proved is `E0311`; `is none` tests only a
parameter or `let` by its name (a `var` and any other expression are
reserved, `E0900`); only a condition that is exactly `name is none` tells
anything, to the `else` side of the chain and to what follows an `if`
whose block returns; `E0278` is retired; an answer given to a place that
refines `String` is an ordinary unproved obligation; arguments of
commands keep the boundary check of U1. Found on the way: the formatter
wrote an `if` that was a statement inside an `else { }` block as `else
if` and dropped the block's other statements (fixed, with a regression
test).

### Names inside text (decided and built 2026-12-11, U3; SPEC §7.30)

Niklas wanted the guessing game to tell how many guesses it took. Entia
had no way to put a number into a text. Options put to him: (A) names
inside the text, `"It took {attempt} guesses."`; (B) `+` on strings and
`toString`; (C) several parts given to `Console.write`. He asked whether A
is then built into every string, was told the cost (`\{` for the
character) and the alternative of a marked string (C#, Python), and
decided: "everywhere and just the plain names with those basic types,
this will be revisited later i think". So: `{name}` in every string, no
mark; only a plain name between the braces; only `Int`, `String` and
`Bool` and their refinements. To revisit: expressions and fields between
the braces, other types, formatting.

Picked while building (Claude's choices): a `{` that does not start
`{name}` is an error (`E0006`) so that a typo is not printed as it is; a
`}` alone is the character; the text is a new run form expression `Join`;
the proofs know nothing about such a text; in the places where a text is
still a literal of the older expression language (actions, constructors,
commands without effects) a name inside a text is reserved (`E0900`). The
game says `First try.` for one guess, so that it never says "1 guesses".
On the same day the hint case `Right` was renamed `Correct` (Niklas: "i
don't like right use correct").

## First databases: FileDb and MemoryDb (decided 2026-12-10)

Discussed with Niklas in the thread "Design the first database (FileDb)".
Built as S1 on 2026-12-10 (SPEC §7.28, PLAN S1); the mechanics below are
as built.

Decided by Niklas:
- The first databases are a super simple key-value store that runs in
  memory (`MemoryDb`) or saves to disk to simulate a database (`FileDb`).
  Only get by id and get all of one aggregate; querying comes later.
- FileDb first, "since i can look at the db and see the json", and in
  **a single file** to start with.
- **No shared `Db` abstraction.** The code names the store as its own
  effect, `uses { FileDb }` or `uses { MemoryDb }` ("i highly doubt there
  will be the same abstractions over these"). This replaces the `Db.insert`
  / `Db.delete` spelling used so far for these stores: `FileDb.insert(x)`.
- **Getting a missing id is a failure**: `FileDb.get(id)` with an id that
  is not there fails the command (`NotFound`) and nothing is saved.
- **Get all reads its type from the `let`**: `let orders: List<Order> :=
  FileDb.all()`. Niklas: "i don't like types used as regular arguments,
  that is confusing", so no `FileDb.all(Order)`.

```
command confirmOrder(id: Identity<Order>) {
    uses {
        FileDb
    }

    let order := FileDb.get(id)
    order.confirm()
    FileDb.save(order)
}
```

Claude's choices (mechanics, change freely): the file is one pretty-printed
`db.json` in the program folder, an object per aggregate keyed by id
(`{ "Order": { "Order/1": { ... } } }`, the shape of the W1 run result);
it is written only when the whole command succeeds; changes to an
aggregate after `get` were saved with no explicit update (change tracking, as in "Persistence";
until 2026-12-28, see "A change is kept by a save"); inserting gives
the next `Aggregate/n` id; deleting stays `FileDb.delete(Deleted<T>)`
through a deletion; `FileDb.exists(id): Bool` for a program that wants its
own message; an `Identity<Order>` command parameter is written as
`"Order/1"` on the command line and checked at the boundary; MemoryDb has
the same operations and starts empty each run (what tests use). Both
effects support the `console` kind for now (SPEC §13.4).

Concurrency (Niklas: "we need some simple concurrency in them both if
needed blocking concurrency is ok for now, but i want to be prepared for
running this under a webserver"; "it doesn't need to support loadbalancing
since everything runs on one laptop"): a command holds the store for its
whole run. FileDb takes an exclusive OS lock on `db.json.lock` before its
first use and keeps it until the run ends, so runs (also two `entia`
processes) are one after the other and nothing changes under a command;
the file is written to `db.json.next` and renamed. Each run works on a
copy and keeps it only when it ends without failing, which is also what a
web-server host keeping MemoryDb in memory needs. Built details: the
insert operation's parameter is `stored` (`aggregate` and `value` are
keywords); stores were not in the run form then (they are since 2026-12-26); the module reads aggregates back through a host
cursor; a file of another form is `BrokenDatabase { reason }`.

`order.id` (S2, 2026-12-11; Niklas wanted it here, after A1 brought
`Identity<>`): the id of a stored aggregate, so `placeOrder` can say
which id the order got. Claude's mechanics: known statically, only where
the aggregate is stored (after `get`, after `insert` in the same or an
enclosing block, a loop over `all`), else `E0286 not-stored`; written as
`Order/7` when named inside a text.

## Declared identities and `Unidentified` (decided 2026-12-11; I4 to I6 and I8 built 2026-12-11)

Discussed with Niklas in the thread "Design declared aggregate
identities" (SPEC §7.33, PLAN I4 to I8).

Decided by Niklas:
- **Aggregates declare their identity like entities do** (`identity
  number: String`), and a constructor sets it. `Order/1`, numbered per type
  by the store, is RavenDB's habit ("this stuff is ravendb based, i am not
  sure what to think about that"); the identity belongs to the aggregate
  and each store maps it its own way: a field in FileDb, the document id in
  RavenDB (`Orders/2026-17`), the primary key in SQL (a compound one a
  composite key).
- **Late ids must be possible too**: "i want to have the possibility for
  entities and aggregates to have late assigned ids (by the db)", and "the
  db should only assign them when missing", so one aggregate supports
  both. The time without an identity shows as a type, **`Unidentified<Order>`**
  (Claude's word; `New<>` was rejected because an order whose constructor
  set the identity is new as well). A constructor says which it makes:

  ```entia
  constructor Order.place(quantity: Int) {
      return Unidentified<Order> {
          quantity := quantity
      }
  }

  constructor Order.restore(number: Identity<Order>, quantity: Int) {
      return Order {
          number := number
          quantity := quantity
      }
  }

  let unidentified := Order.place(quantity)
  let order := SqlDb.insert(unidentified)
  ```

  An `Unidentified<Order>` has every field of `Order` except the identity
  and takes no actions. Nothing is "upgraded": `insert` is an operation
  that takes an `Unidentified<Order>` and gives an `Order`, held by a new
  name.
- **Stores may differ**: a store that assigns identities declares a second
  `insert` (`operation SqlDb.insert(unidentified: Unidentified<Aggregate>):
  Aggregate`), one that cannot declares only the first, and using it with
  an `Unidentified<Order>` is an ordinary compile error. Operations get to
  share a name when their parameter types differ, as functions do. The
  parameter is named `unidentified`, not `draft` (Niklas).
- **Magic, accepted and to be revisited together with `Identity`** (Niklas
  2026-12-11: "we keep this magic too, but make a note of it together with
  the Identity magic that maybe we need to do something here in the
  language"): `standard` declares `intrinsic type Unidentified<Item:
  Entity>` and the compiler fills in its fields, "everything of `Item`
  except the identity", as it fills in `value` of `Identity<Item>`. Both
  wait for a general way to say such a type in Entia; ideas so far:
  `Order without number`, `value: identity of Item`.

Claude's proposals, not confirmed by Niklas:
- An identity may be a value of several fields (`value OrderNumber { year:
  Int  sequence: Int }`), for entities and aggregates (I6). A store only
  compares identities; such an identity cannot be typed as a command's argument.
- Entities whose identity a store gives (I7): the appended entity gets it when
  the store writes the aggregate, so actions and invariants do not read
  such an identity; `lines[line]` still works.
- New numbers the program makes itself come from input or from a counter
  that is an aggregate in plain Entia (`OrderSequence`), safe because a
  command is all or nothing and holds the store; it needs a field edit from
  an expression (`last := last + 1`), which actions do not have yet.

**I4 as built (2026-12-11).** An aggregate **may** declare its identity
(`String`, `Int` or `Date`); one that does not keeps the store-given id of
S1/S2 until every aggregate declares one (I8), so the two kinds live side
by side for now. For one that does: `Identity<Order>` and a reference to
it are the entity identity type of I1/I2 over the field's type (erased to
the base before Core, so Lean needed no change); `order.number` reads as
an `Identity<Order>`; `order.id` and `E0286` do not apply; `insert` fails
with `AlreadyStored` when the store has the identity; `all` is in the
order of the identities; `db.json` has the type as a list of whole
aggregates; a type is kept one way, the other is `BrokenDatabase`. The
host is asked with `Order/number/"A-1"` and `Order/number`, and `save`
names the field in `identity`. A command without effects writes the
identity as a literal and still numbers its result's aggregates in `id`.

**I5 as built (2026-12-11).** (Until 2026-12-27 the identity had to be marked
`generated`, a word Niklas never confirmed; "The word `generated` is
gone" below.) An aggregate may have both kinds of constructor:
`return Order { number := number ... }` and `return Unidentified<Order> {
... }` without the identity. `let order := FileDb.insert(unidentified)`
gives the `Order`; nothing is "upgraded", the `Unidentified<Order>` is
simply not usable after the insert (`E0289`). `FileDb` and `MemoryDb`
declare the second `insert(unidentified: Unidentified<Aggregate>):
Aggregate` in `standard`; an effect without it rejects the call. The
number is one more than the highest the store keeps of the type, so a
number came back after the highest one was deleted (fixed 2026-12-23:
the store keeps the highest number given, "Deleting a stored
aggregate"). A counter an effect declares itself is
shared state of an effect, which needs its own design first (Niklas
2026-12-11). In the compiler `Unidentified<Order>` is the aggregate
without a value in the identity slot, erased before Core and the run form
(the run form lists these constructors as `drafts`), so Lean needed no
change. Only in commands with effects; the type is not written anywhere
but after `return`. Stores were outside the Lean executor then (in it
since 2026-12-26).

**`withIdentity` (Niklas 2026-12-11).** He asked for an intrinsic function
in `standard` that makes a `T` from an `Unidentified<T>` and an
`Identity<T>`, because a `MemoryDb` written in pure Entia over a
`MemoryCache` needs it to give the identity it chose. Built as
`withIdentity(unidentified, identity)` (he doubted `identify`; "with is
fine"). A program can use it too, to choose the identity itself.

**I6 as built (2026-12-11, Claude's proposal; Niklas asked 2026-12-11 how
FileDb would handle a compound identity).** An identity may be a value
whose fields are each `String`, `Int` or `Date` (`identity number:
OrderNumber`), for entities and aggregates alike. Nothing new in the
language: `Identity<Order>` simply holds the value. Stores keep and order
by the whole value, field by field in the order declared; `db.json`
writes it as an object. A command cannot take one as an argument yet (it
takes the fields), and commands without effects cannot write one.

**I8 as built (2026-12-11).** Every aggregate declares its identity
(`E0233` otherwise). All conformance programs and examples moved: plain
ones got `identity key: String` set by the constructor from a literal;
programs with stores use `identity id: Int` with
`Unidentified<...>` and `let order := FileDb.insert(unidentified)`.
`Order/1` is gone from arguments, `db.json`, failures and the results of
commands; `order.id`, `E0286` and `E0215` are retired. A reference to an
aggregate in a command without effects is a literal of its identity, so
three checks on references (unknown let, deleted let, wrong aggregate) no
longer apply there. Left in the compiler, unused: the code paths for
store-given ids (`Ty::AggregateRef`, the numbered form in the host, the
`insert`/`entia.id` imports, the id slot of an aggregate at run time, also
in the Lean executor). `examples/stress` was already stale (old syntax)
and was left alone.

**Entity identities (decided 2026-12-12, I9; SPEC §7.14.1).** Niklas
chose: (1) an entity's identity is unique in its aggregate for each entity
type, across all its owned lists (and nested ones, once E7 brings them),
not only within one list; (2) "for now" entities are never
`Unidentified`: the program sets every entity's identity, numbering with a
counter field of the aggregate in plain Entia; `Unidentified<T>` stays for
aggregates; (3) how an SQL store keys entities (a compound key with the
aggregate's identity, or a hidden surrogate key) is up to that store's
effect, maybe chosen in some start-up configuration of the effect (not
designed). Built as I9: an action whose result has one identity in two
owned lists of one entity type fails with `DuplicateKey` after its body
(SPEC §12.3, 4), in the code generator and in the Lean executor
(`finish`, `clash`; `KeysApart` is part of `AggVal.Wf`, proved kept by
`exec_preserves_wf`); a constructor in a command gets no two list
literals of one entity type with a shared literal identity (`E0246`). Not
covered: lists a constructor gets from anywhere but literals (as before
for one list), and entities read from a hand-written `db.json`.

**I8 leftovers (built 2026-12-12, thread "Clean up old store-given
identities").** The unused paths are gone: `Ty::AggregateRef` and the run
form's `AggregateId`/`IdValue`/`IdOf`/`Lit::Ref`, `E0286`/`E0215` from the
diagnostics enum, the id slot and the per-type id counters of the code
generator, the imports `entia.id` and `entia.reference`, the host's
numbered form of a type (a type that `db.json` has as an object with
aggregates in it is still `BrokenDatabase` when a command uses it, and an
empty object is read as no aggregates), and in Lean `Value.ref`,
`Ty.aggregateRef`, `AggVal.id`, `Store.made` and `aggregate_id_apart`.
A let as a reference in a command without effects is back (Claude's
choice, no design change: §7.16.3 always said a let name fits a
reference): it stands for the identity its constructor was given, which
the run form resolves when the command is lowered, because a constructor
sets every field from a parameter. So `E0240`, `E0244` and `E0226` on
references came back in `commands/unknown-name`, `used-after-delete` and
`literal-type-mismatch`; `command-creates-and-calls` runs one. SPEC
§7.28, §7.33 and §12 were rewritten in place.

## Effects and failing commands (design decided 2026-12-11; K1 built 2026-12-11)

Discussed with Niklas in the thread "Decide how effects behave when
commands fail". He doubted that all-or-nothing was the right call once
commands have effects ("also stuff like writing to a structured logger and
many more things, we really need to think about what we want here"). The
result keeps all-or-nothing for stored data and says, per operation, what a
failing command leaves behind. Built as K1 (SPEC §7.32), see "Built (K1)"
at the end of this section.

The rule everything follows from: **a command that fails leaves nothing
behind, except what its immediate calls already did** (text a person saw,
log lines, a question asked of an outside service).

Decided by Niklas (his steers, in order):
- The kind belongs on each **operation**, not on the effect ("not all
  methods on the db effect actually stores stuff").
- It is **a word in front of `operation`**, like `intrinsic`, and not an
  assignment in the body (`kind := read` rejected: "we will have effects
  that have real code i assume eventually").
- Words rejected on the way: `conversation` ("way too specific"), `store`
  beside `write` (confusing), `undoable` (nothing is done and then undone),
  `afterwards` (he preferred `deferred`), "copy" for the data a command
  works on ("sounds weird": say the command's pending changes, as in a
  RavenDB session).
- **Nothing hardcoded per effect.** The language knows the words below and
  nothing about `FileDb`, `Console` or a mailer by name ("no hardcoded
  stuff in entia it needs to be declared somehow on the effect").
- **`defer` is a keyword at the call** (his idea), not a kind of
  operation, so one operation serves both uses.
- The end-of-command step is not an operation ("is success really an
  operation?"): it is a block in the effect, named with one word,
  **`commit`** (he rejected the two-word `on success`). There is no failure
  block ("why failure?").
- **No automatic logging by the language "(yet)".** A program logs what it
  writes itself.
- A text with `{names}` is a **`StructuredString`** (his idea and name),
  which a logger takes to get the fields; see "Combinations" for the type.
  He rejected a parameter type that makes the compiler keep the parts
  apart ("making that a compiler thing is pretty bad") and a `toString`
  at every use ("annoying").

The words. Each operation carries exactly one:

| Word | Rule | Today's operations |
|---|---|---|
| `read` | Changes nothing. | `FileDb.get`, `FileDb.all`, `FileDb.exists` (same for `MemoryDb`) |
| `immediate` | Happens right away and stays, also when the command fails later. | `Console.write`, `Console.ask` (it writes the question) |
| `atomic` | Changes the command's pending changes right away; they land together when the command ends well, or not at all. | `FileDb.insert`, `MemoryDb.insert` |

```
intrinsic read operation FileDb.get(id: Identity<Aggregate>): Aggregate {
}

intrinsic atomic operation FileDb.insert(stored: Aggregate) {
}

intrinsic immediate operation Console.write(text: String) {
}
```

Niklas confirmed the three words on 2026-12-11 ("read immediate and atomic
is fine"). With `atomic` confirmed, stored data stays all or nothing; save
points inside a command and saving as you go were the alternatives shown.

`defer` at the call:

```
command placeOrder(cart: Identity<Cart>) {
    uses {
        FileDb
        Http
        Mailer
    }

    let order := Order.place(FileDb.get(cart))
    let rate := Http.post("https://shipping.example/rate", order.address)
    order.setShipping(rate)
    FileDb.insert(order)

    defer Http.post("https://warehouse.example/orders", order.number)
    defer Mailer.send(order.email, "Thanks", "We got your order.")
}
```

- `defer` stands only in front of a call to an `immediate` operation; on
  a `read` or `atomic` one it is an error.
- A deferred call gives no answer (`let x := defer ...` is an error).
- Its arguments are the values at the `defer` line.
- Deferred calls run in written order, after the atomic changes landed.
- Without `defer`, an immediate call has happened even if the command
  fails afterwards. Rule of thumb told to Niklas: ask immediately, do
  deferred. (`Http` and `Mailer` are invented for the example.)

`commit` on the effect:

```
intrinsic effect FileDb {
    supports {
        console
    }

    commit {
    }
}
```

- An effect with `atomic` operations must have a `commit` block; an
  effect without them cannot have one. The block is empty while the effect
  is `intrinsic` (the host writes `db.json`), like the operation bodies.
- A command that ends well: the language runs the `commit` of the effect
  it saved with, then the deferred calls. A command that fails: nothing
  runs. If the commit itself fails, the command failed.
- An atomic operation's change is seen by the command at once (the id
  `FileDb.insert` gives, a later `FileDb.all()`); everyone else sees it at
  the commit. Changes made by actions to loaded aggregates are part of the
  same pending changes.

Logging: an ordinary effect whose operations are `immediate`, so lines
stay when the command fails; `defer Log.information(...)` for a line that
should exist only on success.

```
intrinsic immediate operation Log.information(message: StructuredString) {
}
```

Claude's choices (mechanics, change freely): all `atomic` operations of
one command must belong to one effect (two stores cannot land together;
compile error), and a second system follows through `defer`; an operation
written in Entia has its body checked against its word (a `read operation`
calling an `atomic` one is an error); deferred calls are kept with the
committed data and retried, so one can in rare cases run twice but never
zero times, and one that keeps failing is reported without touching the
save; releasing locks and closing transactions after any command is the
host's business; `Log` also gets an operation taking a plain `String`.

Open:
- An outside call that changes something **and** whose answer the command
  needs (a card charge). Proposed, not answered: defer the call, and the
  answer comes back as its own command, with the aggregate's state
  (`AwaitingPayment` to `Paid` or `Declined`) holding the in-between.
- Where the waiting deferred calls are kept when a command has no atomic
  effect.
- Time and random numbers as `read` operations.
- Niklas finds the word `supports` unclear (supports what?); `runs in {
  console }` was offered, not answered. Its own piece of work.
- Protection against forgetting `defer` (an operation that must be
  deferred), if it turns out to bite.

Built (K1, 2026-12-11, SPEC §7.32; Niklas picked items 1-3 of the slice,
"4 maybe later, not right now", "5 not now"):
- The three words on every operation of `standard`; the compiler checks
  each against what its own operation does (that table is how an
  intrinsic body is held to its word; Entia-written operation bodies get
  the call rule above once bodies exist).
- `commit { }` on `FileDb` and `MemoryDb`, required exactly when an effect
  has `atomic` operations. The compiled module calls the `commit` import of
  each effect in `uses` that has one when the command ends well; the host
  no longer writes `db.json` by itself after a command returns. The
  formatter puts a blank line after `supports { }`.
- `defer` as built: `E0288 defer-not-immediate` on `read`/`atomic`;
  deferring an operation with a value is reserved (`E0900`), so today only
  `Console.write` can be deferred; the text is computed at the `defer`;
  deferred calls run after the commits, in the order met, also after
  `return`; none when the command fails. examples/shop's `placeOrder`
  defers its "placed" line.
- No new knowledge of effect names in the language: the checker reads the
  word and the `commit` block from the files. What stays per name is the
  compiler's and the host's implementation of the intrinsic operations
  and commits, as before.
- Not built: one atomic effect per command, `Log`, deferring an operation
  with a value, keeping deferred calls across a host stop.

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
- Automatic query cache invalidation: compiler knows which aggregates every
  command writes and every query reads → precise refetch, no annotations
  (improves on Wasp's mechanism).

## Persistence (RavenDB only; widened 2026-12-30, see "Databases and queries")

- Aggregate = document root; values and owned lists embed; aggregate references are
  ids by construction. Command = Raven session = one atomic SaveChanges; a change is kept by
  an explicit `save` (was: change tracking; see "A change is kept by a save"); optimistic concurrency via change vectors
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
- Declarations are compile/cache units (content-hashed artifacts); groups are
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
  breaking aggregate change → reseed dev database from declarative seeds (dev data
  disposable by design). Client state survives relink via message replay.
- Risk to spike in phase 1: WasmGC + component-model maturity in server
  runtimes, incremental-link latency. Fallback: emit C# against the same host
  interface (architecture is target-swappable).

### Running code: an early command on WASM (decided 2026-11-30)

Niklas wants aggregates and actions to execute, to run code and see how it
works: "for execution my idea is to test the wasm stuff"; "no need for
store, the program will basically be like a command where it can create a
bunch of aggregates, do actions on them and then we should be able to see the
json state"; "sort of like a subset of what a command will do in the
future".

- The runnable program is the first subset of the `command` kind, not a
  separate script format: `command name() { let x = Aggregate.newAction(args),
  x.action(args), }` with literal arguments. It grows into full commands
  (parameters, `load`, `requires`, a store, events) later.
- The compiler emits WasmGC; `entia run [<dir>] <command>` executes it in
  Wasmtime and prints the created aggregates as JSON. No store; ids are
  counted per run. A refused action aborts the command and nothing is kept
  (the all-or-nothing rule above).
- The Lean semantics gets `exec` and is the second implementation
  (differential test); there is no Rust interpreter. The Rust code generator
  is tested against it, not proved (Phase F proves the backend). (Open
  after W1, see below.)
- Order (Niklas, 2026-11-30): E4 and E5 first, then running (milestone W1
  in PLAN.md).
- Implemented 2026-11-30 as milestone W1 (SPEC §7.16, §11.3, §12). What
  Niklas decided is above; the rest are Claude's choices made while
  building it, to change freely:
  - Arguments are positional literals; `none`, `[a, b]`, `Name { f: v, }`
    and a let name as a reference; `Date` and `Instant` are written as
    strings and validated; no negative numbers (no `-` token yet).
  - A failing action ends the command and the result has no aggregates;
    `--trace` shows the state after each member, also for a failed run.
  - Result JSON: aggregates in let order, each with `aggregate`, `id`,
    fields, then dimensions as `{ "state": Name, ...fields }`; ids are
    `Aggregate/1`, counted per aggregate and run (shaped like RavenDB ids);
    a reference is the id string; a `Decimal` is a JSON string so no host
    rounds it; `none` is `null`.
  - Order of failures: guards first, then the body in expansion order,
    first failure wins (SPEC §12.3). `f.remove(p)` on a plain list removes
    the first equal element and does nothing when there is none.
  - `Decimal` equality is by numeric value; the digits are kept as written.
  - Core was not changed: the data that execution needs is a second
    elaboration, the **run form** (`entia core`), in which every
    public action is already its expansion. The checker keeps reading Core
    v3, so its proofs are untouched.
  - The module has no imports and exports one function per command, which
    writes the JSON into linear memory; the host only reads bytes. All
    data is immutable GC structs and arrays; an action returns a new
    aggregate or null. One recursion group holds every type, so recursive
    values (`Tree { children: List<Tree> }`) need nothing special.
  - Wasmtime is linked into `entia` (only the Cranelift, runtime and GC
    features). The debug binary grew to 224 MB.
- The Lean executor (W1b, 2026-11-30, SPEC §12.3, §12.7):
  `proofs/Entia/Core/Run.lean` (today `Body.lean` and `Commands.lean`) runs the run form; `entia --executor` uses
  it instead of the compiled module, and the conformance suite and a
  random differential test compare the two on every run. What the theorems
  give a language user, in plain words:
  - `fail_unchanged`: when an action in a command fails, nothing the
    command did is kept.
  - `exec_preserves_wf`: an action never leaves an aggregate in a state its
    declaration does not have, and never gives two entities of a list the
    same key.
  - `exec_abstracts`: whatever a successful action does at run time is a
    step the model checker looked at; running code cannot take a step the
    checker never saw.
  - `run_safe`: if the checker accepted the program, no command can produce
    an aggregate that breaks an invariant.
  All four are proved, with no open obligation between the Lean executor
  and the model checker (`Lowering.lean` closes the link that the count
  abstraction none / one / many covers whole actions). What is still
  outside the proofs (PLAN W1b): `run_safe` speaks about aggregates made
  by `new` and changed by successful actions, and the lemma that every
  aggregate a command returns is one of those is not stated; that the Rust
  front end hands the checker and the executor the same program is checked
  by `--audit` on every run, not proved; the WebAssembly generator is
  compared with the Lean executor, not proved.
  Claude's choice, to change freely: the reference executor is asked for
  with a separate flag (`--executor`), not folded into `--model-checker` (which is
  gone since 2026-12-25).
- WASM spike verdict (2026-11-30, PLAN 1.4, partial): a hand-built WasmGC
  module (an `Order` struct, a `lifecycle` dimension as a struct hierarchy
  with one subtype per state, the action `place` as a function returning a
  new aggregate or null when not enabled, `ref.test` for `is`) runs
  unchanged in Wasmtime 51 (GC on via `Config::wasm_gc`) and in Node 22
  (V8). Measured in Wasmtime: compile 3.3 ms, instantiate 37 µs, first call
  89 µs for a 551-byte module. A failed cast traps with the function name
  from the name section in both runtimes. The Wasmtime host can read GC
  structs and arrays through its API; a JS host sees them as opaque
  objects, so the module should hand results out as bytes (JSON written by
  generated code into linear memory). `wasm-encoder` covers the GC
  instructions. Embedding Wasmtime adds about 24 MB to the binary. Not
  examined yet: link latency at 5,000 declarations, a debugger, and whether a
  WasmGC semantics usable from Lean exists. Spike source: project file
  `wasm-spike/`.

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
  CI-tested invariants: check after body edit p95 < 200 ms at 5,000 declarations;
  impacted-test loop < 2 s.
- Diagnostics: structured JSON, root-cause-first, cascades collapsed, suggested
  fixes, token-lean (an AI reader pays per token). Language server doubles as
  the AI query interface (what's in scope, who calls this, what does this rule
  unlock) and as the "file system" for dynamic browsing.
- Tests deterministic by construction: every effect supplied explicitly
  (`using time = time.fixed(...)`); formatter-propagated effect annotations
  (Ronacher).

## File names (decided 2026-12-09)

Niklas found `Money.plus.Money.entia`, `describe.Money.entia` and
`Order.confirm.entia` "not ideal" and decided (SPEC §1.3.1):

- **One declaration per file stays**, and no parentheses in names.
- **Every file names its concept, the same way** ("consistent", his pick
  over marking only functions and operators): `name.concept.entia`.
  `Money.value.entia`, `Ordered.shape.entia`, `Order.aggregate.entia`,
  `OrderLine.entity.entia`, `Order.confirm.action.entia`,
  `shipOrder.command.entia`, `List.type.entia`.
- **Functions and operators add their parameter types**, so a function
  `plus` and the operator `+` on the same types never clash (his question):
  `plus.function.Money.Money.entia` and `plus.operator.Money.Money.entia`.

Picked by us when building it (told to Niklas, not objected to):

- A function **always** lists its parameter types, even when no other
  function has its name (`total.function.Order.entia`): a file's name
  then depends only on its own declaration. One with no parameters is
  `name.function.entia`. Internally a function keeps its plain name
  unless another file has the same function name; then its name, in
  `rule.of` and the run form, is its file name (`describe.function.Money`).
- Operator words: `plus`, `minus`, `negate` (one operand), `times`,
  `lessThan`, `atMost`, `greaterThan`, `atLeast`, `equal`, `notEqual`,
  `not`, `and`, `or`, `implies`. An operator's name is its file name
  (`plus.operator.Money.Money`).
- A type is written by its name alone (`List` for `List<Money>`).
- Reserved concepts (§9) are not checked; the stress sketch named them
  the same way (`Currency.union.entia`).
- Side effect: `box.function.entia` and `Box.value.entia` no longer
  clash on Windows, where file names ignore case.

## Composed views in the editor (designed 2026-11-29)

Niklas chose "virtual composed documents" for VS Code: the editor shows one
editable document stitched from many small files, built around whatever the
user is focused on, and saving it writes the real files back. Files stay the
source of truth (path = identity, one declaration per file, git native); a
view is never stored. Design only; the milestone is 4.4 in PLAN.md, on hold
since 2026-11-30 (Niklas) until the editor phase.


### The `entia` tool is a developer tool (decided 2026-12-03)

Niklas found running Entia too complex (a Rust install and a long `cargo
run -p entia_cli -- ...` command) and wants plain `entia build` / `entia
run`. The compiler is a developer tool only: deployment ships just the
`.wasm` that `entia build` writes, nothing of the compiler goes into a
production runtime. Claude's choices, to change freely: one-step install
scripts (`install.cmd` / `scripts/install.ps1` / `scripts/install.sh`,
wrapping `cargo install --path crates/entia_cli`); every `<dir>` defaults to
the current folder; `entia run` without a command lists the commands; one
argument to `entia run` is the folder when it names one; `entia build`
names the module `<folder>.wasm` (SPEC §1.2, §12.1).

### Deployables (decided 2026-12-10, B1; spec only)

Discussed with Niklas in the thread "Design project build config"; SPEC
§13. He wants Entia to know what to build, where it starts and which
deploy units a folder produces. For now only a console program (the
guess-the-number game of the effects work); later something on a web
server, a client package, a database migration package, "etc. etc.".

```entia
// guessTheNumber.deployable.entia
deployable guessTheNumber {
    kind := console
    start := play
}
```

Decided by Niklas:
- An Entia declaration in its own file, not TOML/JSON and not one root
  project file (Claude's options A/B/C; A picked, as "console app").
- The word is **`deployable`** ("not app"; his suggestion). A library is
  not a deployable: it stays a folder copied into `.entia/libraries/`.
- The kind is a setting, `kind := console`, not a word in front of the
  declaration (Claude had proposed `console package name { start play }`).
- `:=`, not `:` (`:` gives types, §3.5).
- No `name` setting: the declared name is also the output's name ("isn't
  the name duplicated there?").
- Effects are limited per kind, and **the effect declares which kinds
  support it** ("it should be declared on the effects"): a `supports {
  console }` block in `effect Console { }` (SPEC §13.4). Claude's
  mechanics: the start command's `uses` is checked against the kind
  (`E0275`, at `start :=`); no `supports` means no kind; reserved kinds
  may be listed already.

Claude's mechanics, to change freely: settings are `word := word`, `kind`
and `start` both required (`E0270`–`E0274`); `server`, `client`,
`migration` reserved with `E0900`; `start` finds a command by name in the
whole program, no import; deployables share names with commands and
functions; `entia build` writes `build/<name>/<name>.wasm` per deployable
(one folder per deployable, since a later kind may produce several
files); `entia run <deployable>` runs its start command; the module also
exports `start`. The whole program goes into every deployable until
`include` of groups (PLAN 5.9). Not built yet: waits for the `Console`
effect.

### What a view is

- A view is a **slice query from a focus declaration**: start at one
  declaration, follow chosen edges of the program graph, collect the
  declarations reached, and show each one's file as a section. It is not an
  aggregate-centric template. Niklas, 2026-11-29: a command that touches
  several aggregates through several actions should be "one" file in the
  editor.
- Edges the language server already knows or will know: `calls` (command
  -> action, command -> query/function), `acts-on` (action -> its aggregate),
  `actions-of` (aggregate -> its `action Aggregate.*`), `uses-type` (-> value or
  aggregate), `requires` (-> permission), `on-path` (invariant -> actions on its
  counterexample), `enabled-in` / `enters` (state -> actions whose `when`
  admits it / that move into it, both from the model checker's reachable
  states).
- A view kind is a named slice rule: focus kind, edges followed, depth,
  section order. The default view of each kind of declaration:

| Focus | Default slice (sections, in order) |
| --- | --- |
| command | the command; then per aggregate it touches, in order of first call: the aggregate, then the actions the command calls on it, in call order; then permissions it requires |
| action | the aggregate, then the action |
| aggregate | the aggregate, then its constructors, actions, deletions (alphabetical inside each) |
| state (`Order@lifecycle.Placed`) | the aggregate, then actions that enter the state, then actions enabled in it |
| invariant counterexample (`Order!noShippingCancelled`) | the aggregate, then the actions on the shortest counterexample path, in step order |
| value | the value, then the aggregates and values that use it, depth 1 |

- Later: query/screen slices (screen -> commands it calls, cross-wire),
  "callers of" slices.
- No named saved views (Niklas, 2026-11-30: "not convinced"; "it should be
  easy to open relevant stuff so this isn't needed"). A view is always
  computed from a focus, never stored or named. The effort goes into
  opening instead:
  - "Open view" on the symbol under the cursor, with a keybinding, like
    go-to-definition: on a command name it opens the command's view, on a
    state its state view, on an action its action view. Works in real files
    and inside views.
  - A quick pick ("Entia: Open view", fuzzy search over every declaration,
    recently opened first), so any view is a few keystrokes away.
  - "Add to this view" on a reference inside a view pulls that declaration
    (and optionally its default slice) into the open view, so a view grows
    toward what the task needs instead of being designed up front. Added
    declarations are sticky like created ones (see saving below) and are
    forgotten when the view closes.
  - CodeLens on declarations, the counterexample code action, the views
    tree, and search hits ("Open in view"), listed under the VS Code
    section.
- Each file appears at most once per view. When an action is reached twice
  (a command calling `Order.confirm` twice, a counterexample path repeating a
  step) its section appears once and its separator lists every occurrence.
- Sections are always whole files. Aggregate files pulled in as context (in a
  command or counterexample view) open folded; the focus is unfolded.
- The composed text is the same artifact for humans and the AI: the language
  server's view query returns it, and `entia view <declaration> [--kind ...]`
  prints it on the command line; `entia view --apply <file>` saves it back
  (same split and plan code as the editor). That makes views testable in the
  conformance suite and usable by agents and other editors.

### Composed-document format

```
//@ view command sales/confirmOrder
//@ sales/confirmOrder.entia
command confirmOrder(id: Order.id) requires confirmOrders {
    ...
}

//@ sales/Order.aggregate.entia  aggregate, context
aggregate Order {
    ...
}

//@ sales/Order.confirm.action.entia  called at confirmOrder line 3
action Order.confirm(by: User) when lifecycle is Placed {
    ...
}
```

- Line 1 is the view header `//@ view <kind> <focus> [<argument>]`. It tells
  a reader (human or AI) what the document is, and VS Code detects the
  language from it (`firstLine` in the language contribution), so view URIs
  need no file extension.
- Each section starts with a separator line at column 0:
  `//@ <path relative to the project root>`, then optional annotations after
  two spaces (role, call sites, counterexample step and state). The path is
  the section's **origin**: the file it was read from. Annotations are
  regenerated on every composition and ignored on save.
- `//@` at the start of a line is reserved for views: a comment starting
  with `//@` in a real file is an error (new diagnostic in the SPEC section
  of 4.4), so splitting is never ambiguous. Everything else is ordinary
  Entia, so highlighting, folding and the formatter work unchanged.
- Layout: a section is the file's text exactly, ending in one newline (a
  file without a final newline gets one; the formatter would add it
  anyway), followed by one blank line before the next separator. Splitting
  removes exactly that one blank line. Law, property-tested over every
  conformance source: `split(compose(files)) == files`, and
  `compose(split(view)) == view` for every well-formed view. Not a Lean
  obligation (not soundness-relevant; LSP and formatter are tested too).

### Saving: a diff of declarations, mapped to file operations

Niklas, 2026-11-29: because declarations map to files by convention, the
view is fully writable; new declarations create files, removed ones delete
them, renamed ones move them.

- On save the language server parses the view as a sequence of top-level
  declarations (each with its leading comments and doc comments) and pairs
  them with origins:
  - **Modify**: a section whose origin is still present and whose single
    declaration keeps its name; its file is rewritten if the text changed.
  - **Create**: a declaration with no separator of its own (typed into the
    view below another section's declaration, or after a new `//@` line the
    user typed). Its path comes from the naming convention: an action goes
    beside its aggregate (`Order.ship` -> `sales/Order.ship.action.entia`), any other
    declaration goes into the directory of the section it was typed in. A
    `//@ path` the user typed must equal the conventional path (else the
    existing `E0213`-style mismatch is reported on the separator).
  - **Delete**: an origin whose separator was removed, or whose section is
    left empty (no declaration, only whitespace and comments).
  - **Rename**: an origin section whose declaration now has a different
    name; the file moves to the new conventional path (`Order.confirm` ->
    `Order.approve` moves `sales/Order.confirm.action.entia` to
    `sales/Order.approve.entia`). Renaming an aggregate and its actions with
    find-and-replace across the view moves all their files in one save.
    References outside the view are not updated by a save; the LSP rename
    (4.1) does that and is the tool for cross-program renames.
- Refused saves (the save fails with the message; the view stays dirty and
  the same message is a diagnostic in the view while typing): two
  declarations with the same target path; a target path that already exists
  and is not in this view; a declaration whose name cannot be read (broken
  header) when it is not a plain modify; a declaration starting mid-line
  (format first; format-on-save does this); an origin separator that does
  not belong to the view (edited or invented `//@` path).
- The plan is applied as **one `WorkspaceEdit`** on the real file URIs
  (`createFile` with contents, `deleteFile`, `renameFile`, full-text
  `replace`), with `workspace.applyEdit`, then every touched document is
  saved. All checks run before the edit (preflight), so a refused save
  touches nothing. VS Code applies a WorkspaceEdit as one undo unit, so
  "Undo" in a real file or the Explorer reverts the whole save; undo in the
  view plus another save also works, because saving simply diffs again
  (undoing a deletion recreates the file from the restored text).
- Deletes and renames are confirmed: their edit entries carry
  `needsConfirmation`, so VS Code shows its refactor preview listing the
  file operations before anything happens. Creates and modifies apply
  without a prompt. Setting `entia.views.confirmFileOperations`
  (`deletesAndRenames` default, `always`, `never`). Cancelling the preview
  cancels the save.
- After a save, membership is recomputed and the view reloads. Membership is
  **sticky** while the view is open: a declaration created or edited in the
  view stays in it even if the slice no longer reaches it (a new action
  nothing calls yet does not vanish on save).

### Conflicts

- The provider keeps, per open view, the **base**: the composed text it last
  served or saved. Every section is compared three ways: base, view buffer,
  current disk.
  - Changed in the view only: written. Changed on disk only: left alone (the
    view shows the new text after reload). Changed in both: conflict.
  - A real file that is open and dirty in another editor cannot be written
    by a view save that changes it: conflict ("unsaved changes in
    sales/Order.confirm.action.entia").
- VS Code's own save-conflict flow is reused: `stat` reports a version
  (`mtime`) for the view. For a clean view any change to a member file or to
  membership advances it, so VS Code reloads it. For a dirty view it advances
  only when a changed file is one of the sections the user edited, so VS Code
  shows its "file is newer" dialog only for real conflicts; Compare shows the
  fresh composition against the buffer; Overwrite writes the buffer's
  version of the conflicting sections and still leaves disk-only changes in
  other sections alone.
- Two open views sharing a file (an aggregate view and a command view both
  holding `Order.confirm`): each is a separate document with its own base;
  saving one is an external change for the other, handled as above. While
  both are dirty on the same section, the language server uses the most
  recently edited one and puts a warning on the other ("also edited in view
  Order").

### Language server inside a view

- The server treats an open view as an **overlay** on the program: each
  section's text replaces its origin file's content, new declarations are
  checked as virtual files at their conventional paths, and deleted or
  renamed origins are hidden. The program the server checks is therefore
  the program as it will be after the save, and every declaration is seen
  exactly once (no duplicate-declaration errors from the view and the real
  file both being known). Precedence: open view > open real-file buffer >
  disk, most recent edit first among views.
- A view is never parsed as one Entia file (that would break one declaration
  per file); the server splits it and parses each declaration as its own file.
- **Positions**: separators and sections are whole lines and a section is a
  file's text unchanged, so a position maps by a line offset only: view
  `(line, character)` = `(fileLine + sectionStartLine, character)`. No
  column or UTF-16 conversion. A new declaration's virtual file starts at
  the declaration's first line (leading comments included).
- Requests on a view (hover, completion, definition, code actions,
  formatting) are mapped to the section's file, answered there, and their
  ranges mapped back. A location in another section of the same view maps
  into the view; a location outside it stays a real-file URI (setting
  `entia.views.preferViews` opens the target's default view instead).
- Edits the server returns (rename, quick fixes) that touch a file held by
  an open view are addressed to the view URI, so they land in the view's
  buffer rather than dirtying the real file underneath it: one owner per
  file while a view holds it.
- **Diagnostics** are published on the real files as always and also, for
  every open view, on the view URI with mapped ranges, including `related`
  locations (an `E0300` counterexample's action steps land on the view's
  sections). Problems lists the view as its own group; the duplication is
  accepted over hiding real-file diagnostics. Structural save errors
  (above) are diagnostics on the separator or declaration they concern.
- Formatting a view formats each section by the normal rules and maps the
  edits; separators and the blank lines between sections are not touched.
- Folding ranges per section (separator line as the fold header) also drive
  sticky scroll, so the current file stays visible at the top. Document
  symbols are grouped per section for the outline and breadcrumbs.

### VS Code API shape and constraints

- `workspace.registerFileSystemProvider('entia', provider,
  { isCaseSensitive: true })`. URIs: `entia:/sales/confirmOrder` (the
  focus's path without `.entia`; default view of its kind),
  `entia:/sales/Order@lifecycle.Placed` (state view),
  `entia:/sales/Order!noShippingCancelled` (counterexample view), with
  `?kind=` for non-default slices. The tab shows the last path segment
  (`confirmOrder`, `Order@lifecycle.Placed`).
- Provider methods: `readFile` asks the language server (custom request
  `entia/composeView`) and records the base; `writeFile` asks for the plan
  (`entia/planViewSave`, given base and buffer), re-checks file hashes just
  before applying, and applies the WorkspaceEdit; `stat` returns the
  version above; `watch` plus `onDidChangeFile` are driven by a
  `**/*.entia` file watcher and the server's membership notifications;
  `readDirectory`, `createDirectory`, `delete` and `rename` on view URIs are
  not supported (views are opened, not managed as files).
- Views are not added as a workspace folder (that would duplicate search
  hits and confuse SCM). They open from: a "Entia views" tree in the
  Explorer (groups -> declarations -> views), CodeLens/commands on a
  declaration ("Open view"), and a counterexample diagnostic's code action
  ("Open counterexample").
- The LSP client's document selector includes `{ scheme: 'entia' }`; the
  view text reaches the Rust server through `didOpen` / `didChange` like any
  buffer, so the server never reads `entia:` URIs itself.
- Writes go through `workspace.applyEdit` / `workspace.fs`, never Node `fs`,
  so remote, WSL and dev-container workspaces work and open real-file
  editors stay in sync.
- Limits accepted: workspace text search (Ctrl+Shift+F) does not search
  views (custom-scheme search providers are a proposed API); search hits on
  real files offer "Open in view". No SCM gutter in views at first (a quick
  diff provider per section is possible later). Auto save applies to views
  too; a save refused for structure shows an error, so
  `files.autoSaveWhenNoErrors` is recommended.
- Considered and rejected: a notebook (one cell per file; per-cell editors
  break find/replace, multi-cursor and plain-text editing across sections,
  and the AI reads plain text), and read-only virtual documents with editing
  in the real files (Niklas wants to edit in the view).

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
  Wasm runtime, host, RavenDB, JS patch applier. With invariants proved for
  all inputs (2026-12-08): also Z3's "valid" answers and the SMT-LIB
  encoding; with `--certify` (V5, SPEC §7.48) Z3's answers are re-checked
  by Lean and only the encoding stays.
- Lean stays for everything (Niklas, 2026-12-09, decision card): every
  soundness-relevant feature keeps getting its Lean theorems in the same
  milestone, as the working rules say. Rejected: Lean for the core only
  (checkers, executor, VC generator) with tests elsewhere; dropping Lean.
- Programs, not only the compiler (2026-12-08): user invariants are proved
  per action by an SMT solver; Lean proves that VC generator sound. See
  "Invariants proved for all inputs".
- Open: whether a proof-ready WasmGC semantics exists (WasmCert covers Wasm
  1.0/2.0; Wasm 3.0 is authored in SpecTec) — phase 1 spike decides; else we
  write it as reviewed trusted spec.

## Aggregates-first track (decided 2026-11-29)

- First build milestone is check-only aggregates: values, aggregates, state
  dimensions with state-carried fields, transitions with `when` guards over
  other dimensions, invariants model-checked with counterexamples. No
  execution, persistence, commands or UI yet. Milestones E0 (groundwork), E1
  (parse/format/type-check), E2 (model checker + Lean reference); see PLAN.md.
- Decisions made in SPEC.md v0 while doing this:
  - File extension `.entia`; CLI `entia check <dir> [--format json]`.
  - The first listed state of a dimension is its initial state. Settled
    2026-11-29: aggregates start where their `new` action puts them (see
    "Mutation model").
  - No hyphenated names (decided 2026-11-29, replacing kebab-case from E0):
    invariants, and later permissions and other rule-like names, are
    lowerCamel like fields (`noShippingCancelled`, `approveTrackVideo`).
    Reason: a `-` inside names made spacing significant (`a-b` vs `a - b`),
    which is exactly the kind of rule an AI author trips over. Underscores
    stay banned, so camelCase is the only way to join words.
  - Values may hold aggregate-typed fields (as references). A value may contain
    itself only through `List`, `Option`, or an aggregate reference.
  - `unique` only on top-level aggregate fields of type String, Int, Date.
  - Every aggregate has an implicit `id`; declaring `id` is an error.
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
  - Built-in type names are predeclared (declaring `String` is E0200; until
    2026-12-25);
    E0208 is reported once per value cycle, at its first file in path order.
  - Formatter layout: declarations, dimensions, states, `transitions`,
    invariants, `if`/`for each` blocks and moves/start states/`fail` with
    supplied fields are multi-line with one member per line; an empty body
    is written open (`Draft {` newline `},`) so filling it in only adds
    lines (Niklas, 2026-12-03, for readable diffs). Fields, transitions,
    tag expressions and command members are one-line. Aggregate
    members are grouped fields / dimensions / transitions / invariants with
    a blank line between groups. Comments travel with the member that follows
    them; comments inside one-line constructs move to the line before.
  - E0999 (the E0 placeholder) is retired and never reused.
- Dimension syntax (decided 2026-11-29, Niklas): a state dimension is
  written like a field, `lifecycle: state { Draft {}, Placed {}, }`, not
  `state lifecycle { ... }`. Reason: a dimension is a property of the aggregate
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
    `entia-ref`, and `scripts/check.sh` runs every case on both. (Gone 2026-12-25, see
    "The state checker follows what is asked".)
  - A randomized differential test (`crates/entia_check/tests/differential.rs`,
    400 random aggregates) compares Rust and Lean results exactly, and checks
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
- Decisions made while building E3 (2026-11-29; details my choice unless
  noted, all in SPEC §7.12 and open to Niklas's taste):
  - Parameters are `(name: Type, ...)` on one line (trailing comma allowed,
    dropped by the formatter; since 2026-12-10 a too-wide list goes one
    per line, see "Syntax"). `new` and `delete` are markers only after
    the parameter list, not keywords; `action` is a keyword. `=` is a new
    token, for field assignment.
  - Bodies use parameters as values (no expressions yet): moves
    `d: A | B -> C { field: param, }`, edits `f = p`, `list.append(p)`,
    `list.remove(p)`; a `new` action writes `field: param` and
    `dimension: State { field: param, }`.
  - Filling a target state: supplied beats carried; a field carries when it
    has the same name and type in every source state; anything else is
    `E0223 missing-field`. An `Option<T>` field accepts a `T` parameter in
    edits and in `new`; supplied state fields need the exact type.
  - Carrying as an option (Niklas, 2026-11-30, SPEC §7.12.3.1): an
    unsupplied `Option<T>` target field takes the same-named field of the
    source state, a `T` wrapped, an `Option<T>` as it is, none when the
    source state lacks it. So a cancelled order keeps `confirmedAt` when it
    was confirmed. Claude's choices, to change freely: it applies only when
    at least one source has the field (otherwise still `E0223`, so a typo
    never becomes a silent none), and an `Option<T>` never carries into a
    `T`. Run form: `Fill` gained `CarryOption`. Not in Lean: the model
    checker sees only tags; the Lean executor (W1b) has to follow it.
  - A `new` action sets every top-level field, lists and options included
    (no implicit empty/none yet), and must choose a start state for a
    dimension whose first state has fields.
  - New codes: E0220 transitions-removed (with a fix that creates the action
    files), E0221 duplicate-parameter, E0222 conflicting-change (a dimension
    moved or a field edited twice), E0223 missing-field, E0224
    unknown-field, E0225 unknown-parameter, E0226 type-mismatch, E0227
    unknown-operation. E0214 is retired; E0207 is now
    guard-mentions-moved-dimension and W0302 dead-action (same meanings).
  - Action order is file path order (so, by name). The checker starts BFS
    from the start states of the `new` actions in that order, deduplicated,
    and tries change actions in that order. A counterexample step is
    `{ action, moves }`; when the aggregate has `new` actions the first step is
    the creating one, whose moves have no `from`.
  - Core v1: `Action` (name, delete flag, moves, guard) and `Create` (name,
    start state) replace `Transition`; field edits, supplies and parameters
    stay in the front end until expressions join Core. The external checker
    result gains `start` (index of the initial state).
  - `entia fix <dir>` applies only the E0220 migration (other fixes are
    guesses). Migrated actions are named `to` + target, disambiguated with
    `From` + sources, then the dimension, then a number; parameters are the
    target fields that do not carry. It refuses to overwrite a file. The
    conformance cases were migrated by hand to verb names instead.
  - Lean: BFS entries carry their start state; `Step` fires a change action
    (`AggregateDecl.changes` filters out deletes); `Reachable.init` starts from
    any initial state; `check_complete`, `counterexample_valid` (now: from
    an initial state, shortest over all initial states) and `check_sound`
    are re-proved with no `sorry`.
  - Known gaps from the E3 proof review (not bugs): `Main.lean` does not
    check `Wf` before running (Rust only sends front-end-checked Core);
    BFS order, the per-invariant report order and the reported start index
    are differentially tested, not proved; Rust's validation of an external
    result checks ranges and the start index, not shortestness.

## Validations against real codebases

**Traxible** (user's Gravitrax catalog app: C#/.NET 10, FastEndpoints, RavenDB,
Foldkit Elm-style TS client): concepts map 1:1. Features folders = 6 groups
with the predicted dependency DAG; behavior-first aggregates with status guards =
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
  syntax). Steal: concept inventory (auth, aggregates, queries/actions, jobs,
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

What is running, the queue in order and what is noted for later: PLAN.md
"Now and next", kept current by every pull request.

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
- Phase 4 Editor: LSP, VS Code extension, tree-sitter, cross-wire navigation,
  composed views (4.4). Editor parity release-blocking thereafter.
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

Stress test (2026-11-30): `examples/stress/` writes a full order flow in the
syntax Entia should have; `examples/stress/GAPS.md` lists 22 gaps. Decisions
it asked for are now recorded: G5 (ownership) and the all-or-nothing part
of G2 in "Commands coordinate across groups", G1 and G3 in "Guarantee
levels and data rules". The other gaps (G4, G6 to G22) are open design
work. On 2026-12-12 the sketch became a program that checks and runs
(Niklas picked "Make it a real program"): what the language cannot say
yet was cut, and the top of GAPS.md says what happened to each gap and
lists the gaps found on the way (G23 to G28: identities that cannot be
erased, commands with effects and entities, states in commands,
refinements in commands without effects, functions over entities, entity
constructors without an import).

Field visibility across groups (moved here 2026-11-30, was a line in
"Groups, files, browsing"): may an owning group mark fields private so
other groups cannot read them? Not decided, not in SPEC. (`private` is free
again since 2026-12-26.)

Unwrapping an option on a move (Niklas, 2026-12-04: design it with
expressions): a move from a state with `x: Option<T>` to one with `x: T`
is `E0223` unless the action supplies a fresh `T` parameter (SPEC
§7.12.3.1), so an existing value cannot be kept. Candidate forms, word-based
only (Niklas rejected `??` and other C-style operators):
`{ x := x else fail NotSet, }` (unwrap or fail the action) and
`{ x := x else p, }` (fall back to a parameter), where the bare name reads the
source state's field as carry-over does. Splitting the state (with and
without `x`) remains the way to make the distinction a tag.

Invariants with full expressions: moved out of the open questions on
2026-12-08, see "Invariants proved for all inputs".

Reusable aggregate parts (proposed 2026-11-29, not confirmed): a standalone
`machine` used as a dimension type, invariants proved once, users may only
add `when` guards to its actions (restriction preserves invariants); a
`part` bundling fields, rules, machines and its own actions, pulled in with
`use`.
Invariant syntax: settled 2026-12-09, one `invariants { name: expression, },`
block (see "Functions and expressions"). State-space size: the checker explores
the product of all dimensions explicitly; no limit or budget yet (measure
against the perf budget when aggregates grow).
Composed views (2026-11-29): on hold (Niklas, 2026-11-30), built with the
editor in phase 4 (PLAN 4.4), not pulled forward. Still open: whether
deletes and renames ask for confirmation. Named saved views are dropped
(Niklas, 2026-11-30).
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

### `audit` is a name (decided 2026-12-14, N2)

Niklas chose to free the word `audit` so the questionnaire app can name its
first questionnaire `constant Questionnaire.audit`. Like `where` (L2), it is
not a reserved word (SPEC §2.4): it is a name everywhere, and a word only
where the future audit-log clause (PLAN 5.6, `audit full` / `audit reads`)
stands, a member of a value, entity, aggregate or shape that starts with
`audit` and has no `:` after it. That stays `E0900` until the clause is built.

### `value` is a name (decided 2026-12-14, N5)

Niklas: "value being stolen as a keyword is going to cause a lot of
issues". Same route as `audit` (N2): `value` is no longer reserved (SPEC
§2.4). It is a word only where a declaration starts (`value X {`, `intrinsic
value`, `value R refines B`, `value H is A or B`) and as the concept of an
import entry (`value Int`); everywhere else a name, so the questionnaire's
`QuestionOption` can have a field `value`. Inside a refinement's rules
`value` keeps meaning the refined value itself, so a base field `value` is
`value.value` there. A combination's side without fields still becomes the
field `value`; a side with its own field `value` next to it is the usual
same-field error (E0287).

### Rules on constants that count or look up (2026-12-14, N4)

Niklas said yes (thread "Prove counts and lookups on constants") to making
the prover prove the questionnaire's rules on constants: a `Translation`'s
`keysOnce` (`count` with a lambda inside `all`) and skips given by question
key (a program's own `positionOf` helper with a searching loop). Per his
standing rule, the prover got smarter and the language did not change: where
a call's `for each` loop has literal numbers (a constant's list has a known
count), the prover reads it round by round, which is the run itself in
formulas (SPEC §7.42.6.1). Bounded at 20,000 rounds per proof; Lean states
the reading as `iterate_append` (`Unroll.lean`), and `--certify` re-checks
every proof that uses it.

### Rules on constants are checked by running them (2026-12-19, N6)

Niklas approved (2026-12-17, after the proof-time investigation of
2026-12-15) making rules on big constants fast: questionnaire definitions
with hundreds of questions hit a cliff around 200 keys (the 20,000-round
budget of N4, and Lean taking 33 s on what the solver proved). Two things,
no proof cache (that belongs to a later incremental build):

- **Run instead of prove.** A constant has no parameters, so its value is
  fully known, and it was already run to work it out (N1). That run now
  checks its rules at the places a proof would read in its body: a value it
  makes (the value's invariants), a call with `requires`, `at`,
  `remainder`, `toInt`, a refinement view. The first false rule is `E0310`
  at its place, worded as the proof words it, without an example. The
  module that works out constants is compiled with these tests
  (`entia_codegen::compile_checked`); the code that `entia build` ships has
  none. No new syntax, no intrinsic, nothing known by name.
- **Prove once.** Before, `entia check` proved the whole program twice when
  it had constants (once before, once after working them out). Now the
  constants are worked out first and everything but the constants' own
  bodies is proved once, after, with their values. Lambdas of constants and
  the functions they call are still proved for all inputs.

Budget: the checking run gets a fixed amount of wasm fuel (a billion units,
the same on every machine, about a second). A run that needs more (a rule
whose loop goes over every `Int`) falls back to the old route for that
constant only: its expression is proved as written, then it is worked out
without checks. So nothing that was accepted before is rejected now.

Trust: the values of constants already came from the compiled run (N1), so
every proof that reads a constant already trusted it; the run now also
decides the constants' own rules. With `--certify` these are not
re-checked by Lean (no solver proved them): the tests in the compiled run
are new trusted code, flagged as an open Lean item (SPEC §7.42.6.2, PLAN
N6). Proving constants as written under `--certify` was tried in review
round 1 and dropped: it makes certified builds reject the big constants
that `entia check` accepts (the old cliff). The way to close it is Lean
re-checking by evaluation (the reference executor running each constant
with the same tests).

A rule broken inside a lambda of a constant or a function it calls traps
the run; the proofs of the rest then report it (review round 1).

### `--certify` runs the constants again in Lean (2026-12-19, N6b)

Closes the open Lean item of N6 (queued by Niklas, 2026-12-19). With
`--certify`, every constant whose run checked its rules is run a second
time by the Lean reference evaluator, with the same tests at the same
places, and must give the same value the compiled run gave; any
disagreement (a rule Lean finds false, another value, a failure) is
`E0314` at the constant. Nothing in the language changes.

Mechanics (mine): `--certify` only has `lean` (no build of `proofs/`), so
the reference's own source files are handed to `lean` without their
imports, followed by the program as JSON and `#eval`. For that the
evaluator was split into files that import only each other:
`Entia.Core.Name` (from `Syntax`), `Entia.Core.Value` (from `Run`),
`Entia.Core.Eval` (the definitions of `Expr`; its theorems stay in
`Expr`), the tests in `Entia.Core.ConstantRules` (guards: function indices
past the program's, each testing its rules and then giving the place's
value), and the JSON reading in `Entia.RunForm` (moved out of `Main.lean`,
shared with `entia-ref`). About eight seconds to read the files, then the
run. It is a second implementation agreeing, run by Lean's interpreter
(`#eval`), not a kernel proof: `decide` on runs with hundreds of entries is
far too slow. Review round 1: a test at a place is no call level of its own
(a constant may nest calls as deep as the compiled run, 999), and `lean`
gets `--tstack` (512 MiB reserved) so its interpreter reaches that depth;
the interpreter is about 100x slower than wasm, so a constant at the edge of
the fuel budget takes about two minutes (3,400 keys: 131 s), stated, not
cut off.
Constants too long to check (the N6 fuel budget) are not run again; their
values stay the compiled run's.

### Every constant of a type: `constantsOf()` (2026-12-19, N7)

Niklas, 2026-12-18: getting all constants of a type (every questionnaire
definition, every language for a menu; questionnaire gap M8) needs no new
language feature, "it could be a generic intrinsic function"; he dropped
his own brainstormed `Constant` shape. Built as a standard-library function:

```
intrinsic function constantsOf<Item: Type>(): List<Item> {
}

let languages: List<Language> := constantsOf()
```

- Which constants: those that **belong to** the type and **are** of it
  (`Language.english`, not `Language.all: List<Language>` nor a `String`
  constant on `Language`), from the whole program and the standard
  library and any other library, without import entries (being declared is enough: this is the
  "catalogue by convention" Niklas asked for on 2026-12-14). Order: by name.
- The type comes from the place, as `FileDb.all()` does; nowhere else is a
  type parameter allowed in the result only (E0258 stays for programs).
  Spelling put to Niklas on a card (2026-12-19): from the place
  (recommended, no new syntax) or `constantsOf<Language>()` (type
  arguments at calls, new syntax).
- The checker replaces the call with the list literal of the constants,
  `[Language.english, Language.swedish]`, and checks that. So nothing new
  reaches the run form, Core, codegen or Lean, and the proofs know the list
  exactly (constants are folded before the program is proved, N1/N6).
- A constant of the type that reads the list (directly or through
  functions) is a cycle, E0248: the typed-call cycle check now keeps a
  constant's call of itself.
- Flagged compiler magic (the compiler fills in the list per type),
  provisional, for the intrinsic review.

### Pairing two lists (2026-12-19, L6)

Niklas, 2026-12-15: the general questionnaire rules are hard to read,
e.g. `noOtherOptions` (all/all/implies/all/any matching texts to the
definition by key), "there are more which are bad". Texts already follow
the definition's structure (his decision 2026-12-14), so the five rules
checking texts against the definition (keys once, every question and
option has a text, no other questions or options) become two, by
position: `sameQuestions` and `sameOptions` with a new standard
function `allPaired(items, others, test)`. Claude's picks (mechanics):

- Plain Entia in `standard/collections`, no intrinsic, no prover change
  (the prover already reads its loop round by round on constants and on
  written-out lists). Two stand-ins `<Item: Type, Other: Type>`, since
  texts and definition items are different types.
- Different lengths give false (that is what makes a missing or extra
  text a broken rule); `test` gets the two items, not their position.
- Not a `zip` returning pairs: that needs a pair type; `allPaired`
  covers the asked rules and reads as one test.
- Consequence Niklas accepted (2026-12-19, "Yes, same order, allPaired"): texts must list
  questions and options in the definition's order.

### Counting by a key (2026-12-19, L5)

Step 3 of the three toward `countBy`. Niklas, 2026-12-14: "each key
once" as `all` over `count` needs a nicer form ("maybe we need a new
grouping thing ... not sure what to call it"); 2026-12-15 he turned down
`allDifferent` ("a bit too specific and not general enough") and asked
for `countBy`, then picked "Yes, three steps" (values with type
parameters X19, the prover reading built lists Y2a, then `countBy`).
Claude's picks (mechanics):

- `countBy<Item: Type, Key: Value>(items, of): List<Counted<Key>>` and
  `value Counted<Key: Value> { key, count }` in `standard/collections`,
  plain Entia; keys in the order they first come. The parameter is `of`,
  as in `sum` and `orderBy`. `Key: Value` because keys are compared with `=`.
- `Counted` is a standard value, so programs can't declare their own
  (E0200, the existing rule; until 2026-12-25). Four conformance cases that had a
  `Counted` of their own now call it `KeyCount` or `Numbered`.
- Prover (review round 1): over a list written out of entries a function
  is given, the count `countBy` builds is one of a few numbers, so the
  inner loop's last number is not a literal; such a loop is now read round
  by round up to the greatest number it can be, each round past the least
  only where it is reached. Before, `[a, b, c]` with different keys was
  `E0311` (the old `all`/`count` form proved it).
- Not a grouping step returning groups of items: that would need a group
  or dictionary type (parked); `countBy` covers the asked rule and stays
  general (any key, any count rule, e.g. `counted.count <= 2`).
- Note for later (Niklas 2026-12-14): the same rule may be wanted for
  values in lists on an entity; `tags |> countBy(lambda tag => tag) |>
  all(...)` already reads that way. The parked store-wide `unique` can
  use the same words.

### What lists built in functions hold (2026-12-19, Y2a)

Step 2 of the three toward `countBy` (Niklas, 2026-12-15, "Yes, three
steps"; go 2026-12-19). The prover got smarter; nothing is new in the
language. Claude's picks (mechanics):

- **Lists built round by round get names.** Where a loop is read round by
  round (N4, a call on a constant), the list a round leaves gets a name of
  its own each round, as an `Int` already did: its count is named (a
  literal when literals decide it), and each item is named the first time it
  is read at a position. A condition that literals decide picks one side.
  Before, a list that might have been appended to doubled each round: a
  plain-Entia `distinct` on 12 keys took 26 s, 14 ran out of memory; now 150
  keys take under a second, and a counting function that rebuilds a
  `List<Counted<Key>>` each round (the shape `countBy` will have) is proved
  on 150 keys in about a second. Known lists are shared, not copied, in
  every round, which makes long round-by-round reads about 3 times faster;
  with that the round budget went from 20,000 to 100,000 per proof (a rule
  counting inside `all` over 315 keys, where a function makes a value from
  a constant's list). A counting function like `countBy` reads about n²/2
  rounds, so it stays inside the budget up to about 447 keys (460 keys:
  `E0311`, after about 20 s).
- **Unknown input.** The proofs already knew each item of a list built with
  `append` (the new item after the old ones), so a loop invariant can say
  what every item holds; SPEC §7.43.5 said otherwise and is corrected.
  `where` in `standard` now promises `allKept: result |> all(keep)`.
- **Left.** A count inside `all` over a list nobody knows (the "each key
  once" form over input, e.g. what `distinct` or `countBy` promise of their
  result) is not read exactly: a sum inside a reading "for every position"
  would depend on that position (SPEC §7.46.1). That is the next prover
  step if `countBy` is to promise "each key once" for input, not only for
  constants. Past the round budget, the fallback reading can take long (a
  minute at 440 keys) before it gives `E0311`, as before.

### Counts inside rules "for every item" (2026-12-19, Y2b)

Niklas, 2026-12-19, on Y2a's leftover: "yes i want that too, queue it, it
is important that it is fast!". The prover got smarter; nothing is new in
the language (no syntax, no intrinsic). Claude's picks (mechanics):

- **A count inside `all` is a sum for each position.** The loop of `count`
  (or `sum`) inside a reading "for every position" is read exactly, as
  §7.46.1 reads it anywhere: its prefix function takes what its term reads
  besides the round as arguments (`P(x, t)`), stated for every outer
  position. The same term with the same value is the same function, so
  "the count of `item`" and "the count of the item at `p`" are equal where
  `item` is that item (what "at most twice" needs).
- **Shorter formulas.** The item `append` put last is counted on its own
  (count after = count before + the new one); a list an `if` may have
  appended to is split by that `if`; a count is 0 unless some item counts
  (the fact "contains" needs). Only the sums a formula reads go into it.
  All three facts proved in `proofs/Entia/Core/Sums.lean`.
- **Examples stay real**, first with lists of at most 4 items (quick, short
  lists), then 16: the prefix functions are defined by their sums there.
- **Speed.** Release build: an aggregate's "each tag once" through `add`
  0.1 s, plain-Entia `distinct` with the promise 0.12 s, broken versions
  0.1-0.2 s with a run; every conformance case and example together 31 s
  (main: 34 s), no case slower by more than 0.06 s.
- **`--certify`.** Lean struggled with these formulas (minutes, or not at
  all). A last try now starts the proof from the solver's unsat core (only
  the assertions it needed; the statement still has all) with deeper
  matching, and formulas with such counts try it first: 1-3 s each. Not
  trusted: it only picks where the proof starts.
- **Left.** `countBy` over a list nobody knows is still `E0311` (a list
  built in a loop inside a loop; it would need promises); the `count` form
  is what is proved. A count that reads an outer position is not known to
  be 0 when nothing counts, nor at least 1 when something does (the facts
  would make the solver's matching loop).

### `countBy` and "at least once" over lists nobody knows (2026-12-20, Y2c)

Niklas, 2026-12-19: "countBy over input lists and 'every item at least
once' still can't be proved. This is the closest follow-up." The prover
got smarter; nothing new in the language. Claude's picks (mechanics), SPEC
§7.46.6-7:

- **At least 1.** A count of 0s and 1s is at least 1 when some round of
  its range counts, stated for every outer position but used by the
  solver only where both the count and that round's condition are already
  in the formula (no new terms, no matching loop). Lean `steps_point`.
- **Appended lists read exactly.** A loop (no invariants of its own) that
  appends at most one item a round to one list, item and condition not
  reading that list: the new list is the old items plus, for each
  appending round, one item, through two named functions (`rank`: place
  to round, `place`: round to place) that are one to one. Order is not
  stated (not needed); repeated calls are therefore equated as the same
  call (Y3). Lean `picked_ranks` proves such functions exist.
- **`countBy` rewritten** in plain Entia as "for each item that is the
  first with its key, append key and `count`": what it gives is then
  read exactly, so `Tags` with `countBy` is proved through `add`.
- **`--certify`.** One more hint set for these formulas (the round a
  place names, case splits, "for every round" facts at that round), tried
  first for them; ~15 s for `Tags.add`. Not trusted (only guides Lean).
- **Left.** That every item's key is among `countBy`'s keys (needs the
  first item with each key; stated for every outer position it loops the
  solver). A count reading an outer position known to be 0 when nothing
  counts.

### The first round that counts (2026-12-20, Y2d)

Niklas asked why "every item's key is among `countBy`'s keys" still
failed, then queued the fix ("Yes queue"). Prover only, SPEC §7.46.8.
Claude's picks (mechanics):

- **Named only where a counterexample is.** "A count that is at least 1
  has a first round that counts" is stated, as a function of the outer
  position, only for the positions the goal's rules "for every item" would
  break (conjoined to that rule's body; it holds for every position).
  Stated for every position it loops the solver (tried in Y2c).
- **Only when needed.** The proof is first tried without it (a tenth of
  the budget, no example search), so proofs that don't need it, and their
  Lean re-checks, are as before (with it always on, `Tags.add`'s Lean
  re-check failed). Cost: an unprovable rule takes ~0.3 s longer.
- **Lean**: `first_rounds` (existence). Trusted: that the prover writes
  the fact.
- **Left**: `countBy` written inside the rule's own lambda (aggregate
  invariants can't `let`): loops inside a "for every position" reading are
  not read exactly.

### A command's loop matches a function's loop (2026-12-20, Y5)

From the questionnaire app (step 3): the `answer` command asks a question
when `question.askedWhen(answers so far)` and builds
`QuestionnaireAnswers`, whose invariants pair the answers with
`askedQuestions(definition, answers)`. Niklas picked "prove today's code"
(no change to `askedQuestions`); standing rule: prover over syntax. SPEC
§7.46.9, §7.48.6. Claude's picks (mechanics):

- **`before(p)`** for loops whose test reads their own list as it was
  before the round; the place of an item is `before + 1`; the list read
  is the first `before(p)` items.
- **Lemmas first.** Two picked loops over the same rounds whose tests are
  the same on the same lists: "same counts, same ranks" proved first
  (each part on its own, only the two loops' facts, to a fixpoint), then
  used as a fact. A rank equality was needed: Z3's search was brittle
  without it.
- **Retries** when the full proof fails: only the facts of the loops the
  goal reads, then goal parts (`and`, `ite`) one by one; Lean re-checks
  each part.
- **Lean hints from the solver's proof**: hypotheses taken apart in
  Lean, `forall`s named (`:qid`), Z3 re-run with proofs, its
  `quant-inst` steps read by walking the proof graph (printing the
  proof whole took >10 min), each a `have` Lean checks. The small app
  copy re-checks in ~25 s (was 4 E0314 in ~6 min).
- **Left**: a value Z3 names inside its own proof (a skolem of a goal
  it splits) has no Lean name; that is why lemma parts are proved one by
  one.

### `--certify` keeps work between runs (2026-12-19)

Queued by Niklas ("faster certify is interesting", 2026-12-19): the
`--certify` CI step had grown from 6-9 to 21 minutes. Measured: most Lean
time was not start-up (about 0.2 s a process, a few hundred processes) but
(1) reading the reference's sources again for every program with
constants (about 8 s each, ~1,900 s of Lean time over the suite) and (2)
tactic tries that fail before a later one of the list proves the
obligation (about 1,000 of ~2,100 s of proof time; a failing try runs to
its budget). Mechanics (mine), nothing in the language changes, SPEC
§7.48.5: the reference is compiled by `lean` into `.olean` files once and
kept in a cache folder (`ENTIA_CACHE`, else the platform's cache folder);
and for each obligation proved by a tactic other than the first, that
tactic is kept and tried first next time. Lean still proves and checks
every theorem every run; the order of tries cannot change which are proved
(each try has its own budget). Not done: one Lean process for all tries
(start-up is not the cost), proof caching (that is the incremental build
phase, Niklas 2026-12-17). CI keeps the folder with actions/cache.


### Functions kept in fields of values (2026-12-19, L7)

Niklas, 2026-12-19 (questionnaire app, step 2): scoring is always a
function kept in the definition, and a question's skip rule is an
`askedWhen` lambda on the question:
`value OptionsQuestion { key: DefinitionKey  options: List<QuestionOption>
askedWhen: function(List<QuestionAnswer>): Bool }`, `score := lambda
answers => answers |> sum(lambda a => a.value)`, called as
`question.askedWhen(answers)`. SPEC §7.50. Claude's picks (mechanics),
nothing he writes differs from the example above:

- A field of a value may have a function type, written as for a
  parameter. It is given a lambda, a function's name, a parameter that
  takes a function, or another such field. `value.field(args)` calls it;
  inside the value's own invariants the field is called by its name
  alone. A kept field may be given where a parameter takes a function.
- When the program runs, functions are still not values (no closures in
  Core, codegen or Lean): each kept function type is a choice of the run
  form, with one case per function kept in such a field in the program
  (its captures as the case's fields), and one generated function per
  type that branches on the case (defunctionalization). Core, codegen,
  the prover and Lean see only choices, values and calls. No intrinsic.
- The proofs read a call through that function exactly where the kept
  function is known (constants, a value made in sight). For an unknown
  value (a parameter, a list item) the call gives some valid value of
  the field type's result and nothing more: open world, so an engine
  proof never depends on, or grows with, which definitions exist
  (Niklas: hundreds of definitions, deployable separately from the
  engine). A field type states the promise (`function(Positive):
  Positive`); each kept lambda is proved to keep it. A cycle of calls
  through a kept function is `E0248` (`lambda other =>
  other.go(other)`), so evaluation still ends.
- A value that keeps a function is never compared with `=` (also not as
  `Item: Value`, so not with `contains` or `countBy` keys), is not a
  field of an aggregate or entity, not an action parameter, and never
  comes from outside: every kept function is one written in the program.
  (Earlier note in the questionnaire design: translations refer to the
  definition's name, not the whole value, for this reason.)
- (What was not yet possible here, functions in lets, lists, options and
  results, `value |> rule.score()`, came with G4 3c-2, 2026-12-25; see
  "A function is a value" below.)

### The same call gives the same result (2026-12-19, Y3)

The questionnaire's scoring calls `askedQuestions(definition, answers)`
(a list built in a loop) and needs what the answers' invariant says of
the same call. Niklas's standing rule: make the prover smarter, no new
syntax or intrinsic.

- Functions are total and pure, so where a proof reads one function
  twice on the same arguments, the two results are one: values part by
  part, lists with as many items and the same item at every position
  where items are known by position. Each body is still read as before;
  this adds the fact that the results are equal. It is general: no
  function is known by name.
- Not compared inside a reading "for every position" (a fact there would
  hold for every position). The items of a list inside an item of a list
  were not known by position at all then: only counts were compared.
  Done in Y4 (below).

### Lists inside items of lists (2026-12-19, Y4)

The questionnaire's scoring reads `question.options |> first(...)` for the
question at a position, and needs what `QuestionnaireAnswers`' invariant
says of every question's options. Niklas's standing rules: make the prover
smarter, no new syntax or intrinsic, keep `--certify` in step, keep proofs
fast.

- The prover reads a list that is a part of an item of a list as it reads
  a parameter's list: its count and items are functions of the positions
  of the items it is inside, then of its own (`question.options` at
  question p, option q is one value for each p and q). Any depth. The same
  list at the same positions is the same list, so the same call (Y3)
  compares calls given it, and results compare item by item at any depth.
  General: no type or function is known by name.
- `--certify`: Lean's `grind` names each closed `exists`, which hid the
  instance the proof needs (the invariant's "no question without the
  answer among its options" at the question read). Each such named
  `exists` over an outer position is now also given its body at the outer
  positions the formula reads (at most 8), each proved in the file. A
  twelfth try (unsat core, `gen := 6`) is tried first for formulas with
  such items: the questionnaire's `found` needs facts chained through two
  same-call facts. Questionnaire app with `--certify`: about 1.5 min
  cold, most of it other proofs.
- An `ite` with the same term on both sides is now that term (a list
  chosen between itself and an empty list read its items twice).

### Asking until an answer is valid: `repeat` (2026-12-20, M1)

Niklas, 2026-12-20, thread "Ask until valid in commands" (questionnaire gap
M1). A loop without a bound is allowed **in commands only**, never in
functions: functions still always end. The form is `repeat { }`, a loop
with no condition that only `return` ends; the question, the check and the
message for a wrong answer are each written once. Rejected on the way: a
one-line `let text := Console.ask(...) until valid(text)` ("an implicit one
line loop"), a `while` that writes the ask before and inside the loop ("i
hate it"), `until valid { } else { }` ("unusual"), and a word that leaves
the loop and carries on (`leave`: "more syntax, confusing compared to
return"; `break` with a value, in all loops: parked, "revisit later").
The rule is said by kind words, not names ("Console.ask is too narrow"):
every round calls an `immediate` operation that gives a value (or ends the
command), so a `repeat` can only wait for the outside, never spin. `read`
operations see data that does not change while the command runs, `atomic`
ones only the command's own changes. SPEC §7.51.

### Commands used from other commands (2026-12-20, M2)

Same thread, Niklas: "can we make 'ask until valid answer' a command which
is used from the other command?" A command may give a value
(`command askOption(question: Question): String`), promise what holds of
it in an `ensures` block after `uses` (proved at each `return`, known to
the caller), and is called from another command as a statement of its own
(`greet("Ann")`) or as the whole value of a `let`/`var`/assignment
(`let text := askOption(question)`). This is how a command asks until
valid and then carries on. Claude's choices: the caller's `uses` must name
every effect of the callee (E0276); no calls inside larger expressions
(until 2026-12-24, "What a command calls is a value"), none from functions (E0277);
no recursion between commands (E0248); a called command may take values
of any type but aggregates, entities and functions, and a command with a
parameter that outside input cannot give is not exported and runs only
when called (E0900 if nothing calls it); a callee's deferred calls wait
for the end of the whole run. Lean: `Block.command`, `cmdAt`, effect
soundness with calls (`cmdAt_effects`, `run_effects` under `WellUsed`).
SPEC §7.52.

## Positions from 0, item loops (L8, 2026-12-20)

DECIDED by Niklas 2026-12-20, on seeing `for each position in 1 to
count(form.questions)`: 1-based list positions are "unacceptable"; "for
each, but also lists are 0 indexed".

- List positions start at 0: `items |> at(0)` is the first item, the
  last is `items |> at(count(items) - 1)`; `at`'s `inRange` rule is
  `position >= 0 and position < count(items)`. Every positional function
  of `standard` follows (a position that finds nothing is -1). No
  migration tooling (his standing rule); all code was changed directly.
- `for each item in list { }` walks the items directly, in functions AND
  commands (SPEC §7.17.2). It is not new compiler knowledge: the checker
  writes it as the position loop `for each position in 0 to count(list)
  - 1` whose rounds start with `let item := list |> at(position)` (a
  hidden list `let` first when the list could change, e.g. a `var`), so
  the prover proves item loops exactly as it proves position loops
  (prover smarter, no new intrinsic). The item is not a `var`, and loop
  invariants cannot read it.

Claude's mechanics: the prover's own positions, ranks and places of
built lists are 0-based too (Lean `Sums.picked_ranks`); ranges are
written `(<= 0 j) (<= j (- n 1))`, the term a loop over `0 to
count - 1` produces, because the Lean re-check (`--certify`) is
sensitive to the form; a loop from a number runs `(ite (<= 0 n) n 0)`
rounds (`sums::rounds`), so a loop over a list's positions runs exactly
`count` rounds in the same term as the count, which Z3 needs to find
examples. Lean's `itemAt`/`listFind`/`listUpdate`/`listRemoveAt` are
0-based; the quantifier audit lemmas need lists shorter than 2^63 (the
`count - 1` of the scan loop must not overflow).


## Enumerations (N8, decided 2026-12-20, built 2026-12-21; SPEC §7.53)

DECIDED by Niklas 2026-12-20 (thread "Design several declarations in one
file"): "an enum is a refinement with a closed amount of constants". Word
`enumeration` (not `enum`, "doesn't sound like an Entia concept"; not
`choice`, which stays the docs' word for `is A or B`). Own concept, own
file, and it MUST refine a base ("yes it has to refine something"); choices
of values without fields (`value TooLow`) stay as they are.

```
/// AuditOption.enumeration.entia
enumeration AuditOption refines DefinitionKey {
    never := "never"
    daily := "daily"
}
```

Claude's mechanics (told 2026-12-20, no objection):

- It IS a refinement whose one rule is `isCase: value = "never" or value =
  "daily"`, plus one constant per case (`AuditOption.never`). So it fits
  wherever its base fits (the questionnaire engine's `key: DefinitionKey`
  stays non-generic), base -> enumeration is an obligation proved at build
  (E0310 when it can fail), sibling rules apply, it is its base when run,
  and outside input is checked at the boundary (`BrokenInvariant`,
  invariant `isCase`). Nothing new in the prover, Core, run form or Lean.
- `when` must name every case, as `is AuditOption.never`: DECIDED by
  Niklas 2026-12-21 (card), over the short `is never`; a case is written
  the same way everywhere. The checker writes it as an `if` chain,
  last block as `else`, which is right because the value meets `isCase`.
- `constantsOf()` gives the cases in the order written (so `question2`
  before `question10`), and only the cases.
- Importing `enumeration X` brings the type and its cases; cases have no
  entries of their own.
- First milestone limits: case values are literals; base must be `Int` or
  `String` at the bottom of its refinement chain; no own rules or fields.

## The tool shows what it is doing (2026-12-21, SPEC §12.1.1)

Niklas ran the questionnaire app with `entia run start` on Windows: a long
silent start, and Ctrl+C did nothing. He asked for feedback on what
`entia build`/`run` are doing. Found: Z3 catches Ctrl+C itself during each
check (its `ctrl_c` parameter, on by default), gives up that one check and
the proofs go on, so Ctrl+C never stopped the tool; the proofs ran on one
processor; and `build`/`run` read, checked and worked out the constants a
second time after the check. Built (Claude's mechanics): one progress line
on stderr when it is a terminal (`Proving 12 of 40... 2.4 s`, time keeps
counting), taken away before any output; `ENTIA_PROGRESS=always|never`;
Z3 `ctrl_c=false`; proofs per declaration on every processor (results and
order unchanged: each proof has its own solver and a machine-independent
budget); wasmtime compiles in parallel. Questionnaire app, release, 4
cores: start 5.8 s -> 4.0 s; most of what is left is one 2.5 s proof in
`answer` (a full-budget attempt that fails before a focused one works),
a possible prover follow-up.

## Kept functions are compared (L9, 2026-12-21, SPEC §7.50.8)

DECIDED by Niklas 2026-12-21 (questionnaire: texts should name their
definition, `texts.definition = definition`, not its name as a string):
`=` on kept functions means "the same written function", never "the same
results for every input" (uncheckable). `sumOfValues = total` is false
even with identical bodies; a lambda written twice is two functions.
Claude's mechanics: a lambda written once is one function, equal only when
what it read (its captures) was equal, so `above(3) /= above(5)`; values
keeping functions compare like any values and stand for `Item: Value`;
`rule.score = double` compares with a named function; a lambda or a
function-taking parameter as a side is `E0226`. Run form unchanged (`=` of
choices), Lean unchanged, no intrinsic. Prover: equal unknown kept
functions give equal results; an unknown one equal to a written one is not
read through it (`E0311`; would tie engine proofs to definitions).

## Entities made in commands with effects (X1b-1, 2026-12-22, SPEC §7.54)

- PLAN X1b was mostly done already by A2, D2 and the commands with effects;
  what was left was listed as five steps (PLAN X1b-1 to X1b-5).
- A command with effects makes an entity the way it makes an aggregate:
  `let line := OrderLine.create("L1", quantity + 1)`, the constructor as
  the whole value of a `let` (the rule decided for aggregates, §7.28.2), and
  the line is then given to `Order.create(...)`, an action, or a list.
- Constructors of entities work values out like an aggregate's (`let`,
  expressions after `:=`): entity/aggregate parity (Niklas, 2026-12-04).
- The constructor's `requires` is read when the command runs and fails it
  `NotEnabled`, as an aggregate's constructor does; a command without
  effects still proves it at build time for its literals.
- An entity is not a value: `=` on it is an error. Before, `=` on entities
  read from a store was accepted and always gave `false` (a bug, fixed with
  a regression case).
- 2026-12-22 (X1b-1 review): a constructor run from a command with
  effects checks that every identity in what it makes is unique per entity
  type at every depth (`DuplicateKey { key }`, SPEC §7.54.4), as actions
  already did at their appends; the same entity given twice counts as two.
  Before, `Order.create(number, [first, first])` stored two lines `L1`.

## Functions read entities (X1b-5, 2026-12-22, SPEC §7.55)

- A function may take an entity, or a list of one: `function
  lineTotal(line: OrderLine): Int`, called in invariants' lambdas and in
  commands. It only reads it; an entity is still never a result.
- Not done: a whole aggregate as a parameter. Today `order: Order` in a
  parameter means a reference (an identity), so reading a whole aggregate
  needs a spelling; that is Niklas's choice, not taken.


## `if` in constructors (X1b-2, 2026-12-22, SPEC §7.57)

- DECIDED by Niklas 2026-12-22 (decision card in the X1b thread): "Each
  branch returns, like functions". `if express { return Order { ...
  lifecycle: Rush } }` then `return Order { ... lifecycle: Open }`; `else
  if` / `else` as in functions; branches may pick different start states.
  Works the same for constructors of aggregates and of entities (parity).
- Mechanics (mine): each `return` becomes a run-form create of its own,
  with its own let slots (the `let`s and conditions on its way, the
  opposite of a condition for an `else`, then its values) and `path`, the
  slots that must be `true` on the way. A command still calls the
  constructor's first return; the other returns come after every
  constructor's first, listed in its `next`. Running = rules once, then
  try the returns in order, leaving one as soon as a slot of its path is
  false (Lean `workWay`, `pickCreate`; codegen nested blocks). The common
  part before the `if` is worked out again per return tried: pure and
  deterministic, so the same values and the same failure; a value on a way
  not taken is never worked out. Chosen over one create with a chosen
  start state, which would have changed the run form's `RCreate`, Core's
  `Create` and every Lean proof about them; with returns as creates, the
  model checkers (Rust and Lean) start from every return's states for
  free.
- Proofs: the step of a return (§7.44.3) has `ok` = the conjunction of its
  path (Lean `wayExpr`), so each return's invariants are proved with the
  conditions on its way known. `create_sound` takes the path as a
  hypothesis; `workWay_way` proves what `workWay` gives (the values
  `workLets` gives, every path slot `true`). Refinements of the values
  are proved once, in a function of the whole body whose branches return
  (`checked`), not per return (no duplicate diagnostics).
- A command without effects cannot use an entity constructor with `if`
  (it "works values out", E0900), like one with `let`s.
- Review round 1 (2026-12-22): ONE way of running for every constructor:
  a constructor without `if` is one return with no path and no `next`
  (Lean `runStepD` always reads the rules then `pickCreate`s; the wasm
  code always builds the block of returns). Lean `runStepD_create` links
  what runs to `create_sound`'s hypotheses (the return picked, its
  `prepareCreate`, its path true); the Lean executor reads the rules again
  with the return picked (the same rules) so no equality of expressions
  is needed. What stays split, said plainly: the checker reads a body
  with `if` as a tree of statements (`branched_data`, scoped like a
  function body) and one without as a list, and the syntax tree keeps the
  first return's fields on the action and the others in `others`. Both
  give the same run form (one create per return), so only the checker's
  reading differs. Option parameters written alone as a value
  (`day := day`) are expressions in a constructor with `if`, so `is none`
  narrowing applies to them; elsewhere a bare parameter stays a plain
  parameter value. The prover's search for runs that break an entity
  invariant reads the way to a return (its path) too.

## Conditions on data inside `for each` (X1b-3, 2026-12-22, SPEC §7.56)

- `if slot.count > target { slot.count := target } else { ... }` inside
  `for each`: no new syntax, the `if` that already worked outside loops.
  Under it only values for now (moves, appends, `fail` are `E0900`).
- Mechanics (mine): no new run-form statement. Each value becomes a
  `Choose` over all conditions on its way, falling back to what earlier
  values of the loop left the field as, so both branches' changes run in
  order and the last one holds every way's value. Executors, model
  checker and Lean audit needed no change.
- 2026-12-22: a value inside `for each` may also be under a test of the
  aggregate's own states (`if phase is Open`, `where phase is Open`). The
  test is lifted into the action's `tests` (Bool parameters read on the
  state before the step, as for mixed rules, §7.7.1), after the action's
  own, so no executor changed. One condition mixing aggregate and entity
  tests stays E0900.
- 2026-12-22 (X1b-3, moves under data): `if slot.count = 0 {
  slot.status: Open to Empty }` inside `for each`; list edits of the
  loop's entity too. Each entity takes the branch its own condition picks.
  Mechanics (mine): the condition is a `Bool` loop value (worked out per
  entity before the step, like every value); the run form keeps the `If`
  with a new atom `Data (list, slot)`; the Lean executor reads it from the
  slot (`atomOf`, next to the old `subOf` for own-list conditions). The
  state check cannot see data, so the atom is "either way per entity",
  lowered exactly like `Sub` (classes per tag): entities of one tag may
  split, which is sound for every real run (same Lean lowering proofs).
  Proof steps read the condition as the slot's value `= true` (aggregate
  and entity steps; Lean `memberTest` takes a `data` reader, `dataFits`
  bounds the slot). `fail` no longer exists in actions (A1), so nothing
  to do for it.

## Expressions in nested `for each` (X1b-3, 2026-12-22, SPEC §7.12.13, §7.56)

- In a `for each` nested one deep, a field of the inner entity takes an
  expression (reading the inner entity, the outer one and what an outer
  value reads), an `if` may test the inner entity's data, and a nested
  `for each` may sit under an `if` on data. Two deep stays `E0900`.
- Mechanics settled here (no change to what Niklas writes): a nested value
  is a value of the OUTER loop, `ListMap (EntityField (Param 0, field),
  item)` (`Param 0` inner, `Param 1` outer, `Param k+2` data), so the
  Lean `ActionData`/`workEach` did not change. Nested loops get numbers
  after the aggregate's owned lists (`RAggregate.nested`: per owned list,
  each owned list of its entity), carried as `loop` on the nested
  `ForEach`; `Set (field, Each slot)` and `Data (loop, slot)` there pick
  the entity's value among all outer entities' lists (`loopValue`,
  `pickEach` by the entity before the step; identities are unique in the
  aggregate). The Rust level check numbers its data atoms the same way
  (placeholder renamed in `core::elaborate`). The wasm code keeps, per
  nested slot, one array of values per outer entity.
- Proofs: the inner entity's own invariants read the nested value on the
  entity before the step with a stand-in (`Int 0`) for the outer entity,
  only when the value does not read it (`Expr.skips 1`, theorem
  `eval_skip`; Rust `nested_value` checks the same). A value that reads
  the outer entity leaves the field unknown (`E0311` if needed). Reading
  the actual outer entity would need an unknown of entity type in the
  step, which the steps cannot type yet. `entity_sound` takes one more
  assumption, `hents2` (entities in an entity's lists are entity values),
  beside `hents`. (Replaced by one rule at any depth, below.)

## Computed fields when an entity moves state (X1b-3, 2026-12-22, SPEC §7.12.13)

- A field of the state a move takes an entity to takes any expression,
  wherever the entity's own fields do: by identity, in `for each`, in a
  loop nested one deep, under `if` on states or data; `field := field
  else fallback` too. Nothing new to write: `line.status: Open to Held {
  reason := line.price + n }` simply builds now.
- Mechanics settled here (one path, Niklas's rule of 2026-12-22): the value
  is one of the loop's values like `line.f := e`; because a move is a
  filter, the loop holds an `Option` per entity, something only for an
  entity in a source (`Choose (test, Some e, None)`), so an entity the
  move does not reach never works the value out (no `Overflow` from it).
  Run form `Fill::Each` / `CarryElseEach` (Lean `Fill.each`,
  `Fill.carryElseEach`; `fillFields`/`setDim` take a `pick` for the loop's
  values, `noPick` outside loops). By identity it is a let slot like the
  aggregate's move. Refinements of the state's fields are proved under the
  move's sources and the `if`s, with the entity's invariants assumed.
- Found on the way: `none` after `:=` in a move (aggregate's too) was read
  as an unknown name (`E0225`); now the empty option. Left `E0900` for
  fields and state fields alike: by identity inside an entity's list, and
  loops two deep (both done since, next section). Noted for later: `field
  := param` needs the exact type, while any other expression is proved to
  fit (two forms).

## Expressions in loops at any depth (X1b-3, 2026-12-22, SPEC §7.12.13, §7.56)

- Niklas, 2026-12-22: the limit on nested loops was "really weird"; he
  said yes to one rule for `for each` at any depth replacing the special
  case for one deep. Now values, `if` on data and computed fields (the
  entity's own and its state's) work in loops nested at any depth, and a
  change by identity inside an entity's list (`lines[line].parcels[parcel]
  .weight := e`, moves too) takes expressions like one in the aggregate's
  list. Nothing new to write; the `E0900` for these is gone.
- Mechanics (replacing the one-deep special case everywhere, not beside
  it): a value of a loop nested `d` deep is a value of the outermost loop,
  `d` maps `ListMap (EntityField (Param 0, f), ...)` around `item`
  (`Param 0` the innermost entity up to `Param d` the outermost, data
  after). Loops are numbered by path: owned lists first, then per owned
  list every path below its entity in pre-order (Lean `nestedPaths`,
  `REntity.paths`; Rust `core::loop_number`, used by the run form and the
  proof steps); for one deep this is the old numbering. `loopValue`
  flattens the outermost loop's values `d` times (`flatN`) and picks among
  the entities at the path (`pathItems`, `REntity.under`). The checker
  keeps a stack of levels, one per loop; the wasm code builds and reads
  `d + 1` nested arrays by the loops' positions. By identity, the values
  are the action's own, worked out where the change is written (Rust
  `identity_supply`), as for the aggregate's list.
- Proofs: one theorem for every depth (`pick_nest`, by induction on the
  path; `loopOk` reads a value that reads none of the outer entities
  with `d` stand-ins, `standIns`, `skipsUpTo`, `eval_skips_mid`). A loop
  over an owned list is depth 0 of the same rule, with no path of its own
  (review of PR 57): Lean `loopPaths` numbers every loop (`[o]` for owned
  list `o`), `loopValue` and `ECtx.loopExpr` are one definition for every
  depth; in Rust one list of loop values `(slot, entity, chain)` and one
  `loop_value` in the proof steps.
  `entity_sound` now assumes `hunder` (the entities at any path below an
  aggregate's entities are entity values) in place of `hents` and
  `hents2`. Still open, as one deep: a value that reads an outer loop's
  entity is proved from the field's type only (`E0311`), and an invariant
  of an outer entity or the aggregate over the inner entities is not
  proved through nested loops.

## A type name means the whole thing (decided 2026-12-22, built 2026-12-23)

- Niklas, 2026-12-22 (X1b thread), first for functions: `function
  size(order: Order)` takes the whole order. Functions never load: the
  command loads the order and passes it in, and the function only reads
  it. He rejected the worry that one spelling would mean two things
  ("functions don't load, it is passed in from the command").
- Widened the same morning ("B it is ... now that we have the Identity
  concept"), for the whole language: `Order` always means the whole
  order; a reference to an aggregate is always written `Identity<Order>`,
  wherever a reference can be written: fields of aggregates, entities,
  values and state cases, inside `List` and `Option`, and parameters.
  Existing programs, cases and examples are rewritten (no migrations);
  the diagnostics are for the building thread to settle. Entity identities are already written
  `Identity<OrderLine>`, so this makes the two alike.
- This settles the open point in "Functions read entities" (X1b-5).
- Build order (PLAN "Now and next"): one step (step 3) for both, the
  references and functions that take a whole aggregate.
- Built 2026-12-23 (SPEC §7.58, PLAN step 3). Mechanics (ours, not put
  to Niklas): a whole aggregate stands where a whole entity may, as a
  parameter of a function, itself or as the items of a `List`, and in a
  command; anywhere else its bare name is the new `E0298
  misplaced-aggregate` with a fix to `Identity<Order>` (fields of every
  kind, inside `Option` and other types, parameters of actions,
  constructors and operators, a function's result, a function type).
  The compiler has one meaning for the name (`Order` resolves to the
  whole aggregate everywhere; the special cases that turned it into an
  aggregate for commands' parameters and `let`s are gone). The prover
  assumes every invariant of a whole aggregate it is given (also those
  that test its states), as it does for an entity; a counterexample names
  a dimension's state (`order.status = Placed`), for entities too.
  Review round 1: in a function a whole aggregate is a value like any
  other (a `let` holds it, `standard`'s list functions and type
  parameters take and give it); a function parameter may be any nesting
  of `List` and `Option` around a whole entity or aggregate, one rule
  for both, and so may its result and the types of a function a
  parameter takes (`check: function(Order): Bool`). Left out (told to Niklas, PLAN "Noted for later"): a whole
  aggregate as a parameter of an action or a constructor (an action that
  reads another aggregate), and an aggregate's own invariants or actions
  giving the aggregate itself to a function (no name for it).

## One kind of condition (decided 2026-12-22; parts a, b and c built 2026-12-22)

- Niklas, 2026-12-22 ("For now yes" to the regrouped queue, step 1): a
  test of states is an ordinary `Bool` expression and works, alone or
  mixed with data, anywhere an expression does: `requires`, `if`, `for
  each ... where`, deletions, invariants, `let done := status is
  Shipped`, lambdas and `all` / `any`. `when` and `is none` work on any
  expression. There is one condition language; the old tag rules with
  data leaves go, inside too.
- Mechanics (ours, not put to Niklas, SPEC §7.7): the front end keeps
  every condition as one expression. A test of a dimension of the
  aggregate is worked out on the tags before the step and given to the
  data function as a `Bool`, one per dimension and state tested; a test
  `e.d is S` of an entity reads the entity's state as a number. The
  model checker still reads the parts it knows and takes the rest as
  "may be true or false" (§7.7.1). `where c` is `if c`. A `when` on an
  expression keeps its value in a hidden slot first; only a name is
  narrowed by `is none` or `when`.
- The model checker reads an `if` or `where` with data the way it reads
  a `requires`: `then` where the condition may hold, `else` where its
  negation may (each part on data taken as it needs to be, so no limit on
  how many parts). Inside a loop, every condition around a value is
  worked out as an expression for the entity. A command with effects
  tests the states of an aggregate it holds (`order.status is Placed`).
  `when` and `is none` read a `var` once, without narrowing it.
- Part b (mechanics, ours): inside, a condition or a rule is one
  condition whose part on data is a value worked out before the step,
  the tests of states it reads included: `Value` outside a loop (a let
  slot, or one of the action's `rules`), `Data` inside (one per entity).
  A rule that reads data is just its value. An `if` with data is `holds
  and (not fails or value)`, which is the value itself, so the executor,
  the prover, the model checkers and Lean read the same condition; a
  checker takes `then` where it holds with the value `true` and `else`
  where it fails with the value `false`. The prover reads each test over
  an owned list in it as one more unknown `Bool` (review round 1: one
  unknown for the whole condition had lost its exact part on data); since
  2026-12-23 (step 4) it reads the test itself, on the list before the
  step, in a rule, an `if` and a loop alike. The
  run form's `IfData`, the rule's separate `data` field and the checker's
  copy of an action per way of its data conditions are gone.
- Part c (mechanics, ours): a rule of an entity's deletion that reads
  data or tests the entity's own lists is typed once on the entity's
  fields and worked out before the step on the entity the drop's keys
  name (found by identity at each level), as one more value of the
  action; the drop's rule is that value, the same rule form as an
  action's rule on data. A key that names no entity gives `true`, so the
  drop fails `NotFound` as before. A `let`'s name in a condition is read
  as the `let`'s value (its tests of states included), through any chain
  of `let`s: both are read on the state before the step, so the reading
  is exact. A test of states inside a list test's lambda that is not of
  the item is the same for every item, so the list test is read on both
  ways of it (`S and all(B[S := true]) or not S and all(B[S := false])`).
- Left out: a test of an outer loop's entity inside a nested loop, read
  as data by the checkers, moved to step 4 (the whole action proved at
  once). A test of states in the older commands waits for step 2 (they
  have no expressions). A private action that drops an entity whose
  deletion reads data stays `E0900` like every private action with data
  (step 5); a drop inside `for each` is not in the grammar yet (step 5).

## One kind of command (decided 2026-12-22, not built yet)

- Niklas, 2026-12-22: there is only one kind of command; effects are
  optional on it. The older commands without effects (which take only
  literals and are checked at build time) are retired and everything moves
  to the one kind. Standing feedback from the same day: never keep two
  variants of one concept; when a new form replaces or widens an old one,
  move everything over in the same work, or say plainly that two kinds
  remain.

## Lists in aggregates and entities change in place (decided 2026-12-22)

- Niklas, 2026-12-22: "I actually want lists to be mutable when in
  entities or aggregates similar to how we do mutations in general
  there". A list that is a field of an aggregate or an entity is changed
  in place in an action, like its other fields: `tags.append(trim(tag))`,
  `lines.append(OrderLine.create(sku, 2))`. Lists in functions and
  values stay immutable: `let all := tags |> append(tag)`.
- Our reading, not yet shown to Niklas: `tags.remove(tag)` too, any
  expression, for owned lists and lists of values alike; `tags :=
  expression` replaces the whole field, as for any field. That leaves two
  ways to append in an action (`tags.append(x)` and `tags := tags |>
  append(x)`), to settle with the dot rule below. Built in PLAN "Now and
  next" step 5a.

## What the dot means (for now, 2026-12-22)

- Niklas, 2026-12-22 ("sounds good", then "altho I think it will be
  confusing so we need to revisit it"), for now, settling the open question from the
  several-forms survey: a dot call changes something in place
  (`order.confirm()`, `tags.append(tag)`, `lines[l].drop()`); `|>` makes
  a new value (`tags |> append(tag)`). Our reading of today's language,
  not shown to him: a dot on a value also reads a field (`order.total`),
  and after the name of an effect or a type a dot names something that
  belongs to it (`Console.ask(...)`, `FileDb.get(...)`, `Int.zero`,
  `Order.create(...)`). This replaces "the
  dot is for fields only" (2026-12-12); the language already follows it.
- Open: revisit with Niklas before the "one body language" step (PLAN
  "Now and next" step 5) builds on it; he expects two ways of working
  with lists (`tags.append(tag)` in actions, `tags |> append(tag)` in
  functions) to be confusing.

## Build the general rule (Niklas 2026-12-22)

- "we have failed a number of times now where we have made very narrow
  solutions rather than general ones"; "it is a programming language we
  are building after all"; on loops, "it would make no sense if we limit
  loop nesting". Every step builds the general rule its case is an
  example of (PLAN rule 10). The queue was regrouped the same day into
  six general steps (PLAN "Now and next"; Niklas "for now yes").

## One body, read from top to bottom (decided and built 2026-12-23)

- Decided by Niklas 2026-12-23 (PLAN working rule 11, "Yes" to the examples):
  every body is the same language, and a line in an action sees what the
  lines above it changed, as in a function. Until then an action was one
  step whose every line read the aggregate as it was before.
- So the rules that only made sense for one step at once are gone: a rule
  may test what the body moves (`E0207` retired), a body may name several
  entities of one list (`E0234` retired), and a field may be set and a
  dimension moved more than once (`E0222` is now only for a name given
  twice in one pair of braces). Only what the public action leaves has to
  keep the invariants, not each line on its way.
- A loop over a list goes over the positions it has when it starts. A line
  in it may not add to or take from that list, or change one of its
  entities by identity (`E0235`): `line` could be another entity then. Any
  other list may be changed there.
- Inside there is one form (SPEC §11): a body is a function's, a change is
  a `let` of the aggregate made new, what refuses is a `Check`. The prover,
  the code generator, the Lean executor, its type checker and both state
  checkers read that one form. The Lean lowering, the levels, the proof
  steps and their theorems, and the action executor are gone.
- The state checker runs the bodies on what it knows of the states,
  instead of translating them to a machine first. An entity at any depth is
  followed as an aggregate is, by a rewritten body that keeps it in a slot
  (SPEC §11.2). Lean proves the checker right for what an aggregate's
  states show; the rewriting is a tracked obligation (PLAN item 4).
  Loops may be nested to any depth (rule 10), so it forgets what nothing
  reads any more and goes on from a state once per place; the checker in
  Lean stays the plain one the proof is of, and random programs compare
  the two.
- A call that always fails is found at the build wherever it stands
  (SPEC §7.16.4), since what an action leaves is known. An example program
  that shows a failure when it runs therefore takes it from a parameter.

## One grammar (decided 2026-12-23, first part built 2026-12-24)

- Niklas accepted the four rules (PLAN working rule 11) and the grammar
  built from them. SPEC section 3 is that grammar; a test reads it there
  and compares it with the parser, so it cannot go out of date again.
- The parser reads the same body for every declaration, also what a kind
  may not have (`uses` in an action, `requires` in a command). The checker
  refuses by meaning and gives the reason (SPEC §3.6). A syntax error is
  only for what no body has.
- Every `requires` is proven at build time (Niklas 2026-12-23), so a
  command has none: what it is given comes from outside, and it tests that
  with `if`. Built in part 2b; until then an action's rules still run.
- `lines[key]` is a value in every body. Reading one that may not be there
  is not a failure at run time but something to prove, like the position
  of `at`.
- A value never changes in place: `price.amount := 3` is refused, `price
  := price with { amount := 3 }` is the way. Only what has an identity
  changes.
- `none` is a reserved word, as `true` and `false` are. It was a name that
  could be declared and then never read.
- Where the grammar alone leaves two readings, one rule decides (SPEC §3,
  "Read with the grammar"): a `{` after a type's name in front of a block,
  `or` before an UpperName, how far a lambda goes.
- An entity belongs to the aggregate it was put in (2026-12-24, found in
  review; SPEC §7.14.3): what a constructor or an action puts in an
  aggregate is new. Before, a command could take a line that had moved on
  out of one aggregate and give it to another, whose rules took it as
  just made, so a proven rule could be broken. Refused everywhere with one
  rule (`E0301`) rather than one per way in. Moving an entity with its
  state to another aggregate is a feature of its own, not started
  ("Moving entities"). What a function gives back is worked out per
  function, from its body: which of its arguments an entity in the result
  can come from. Looking at an aggregate, in a `where` condition for
  example, gives nothing of it, so the entities stay new.
- An entity's deletion is a body like any other (2026-12-24): parameters,
  rules and lines run where it is called.
- A call as a line of its own is the whole line, a `,` does not start a
  line, and a `(`, a `[` and the value of a `return` stand on the line of
  what they belong to (SPEC §3). The grammar, the parser and the formatter
  are compared on programs changed at random, not only on the
  repository's own.
- Inside, an early `return` in an action needs no new run form: what
  follows the `return` moves into the other branch, and a loop keeps a
  hidden `Bool` that it has ended. The prover, the code generator and Lean
  read ordinary statements.

## Failures are values (decided 2026-12-23, built 2026-12-24, G2)

- Niklas: "the way to deal with outside stuff is with failures", "in a
  command"; to "can an effect fail?": "i guess it has to"; and "Fail and
  try look ok" to the two forms (SPEC §7.60). `fail` and `try` were built
  before "every `requires` proven" (the order in the plan was the other way
  round; told to Niklas 2026-12-24), since a rule that cannot be proved
  about something from outside needs a failure to end with.
- One kind of failure: a declared value, for the program and the standard
  library alike. So the failures of the operations are ordinary generic
  values in `standard/failures`, and the codes the runtime had for
  `EndOfInput`, `NotFound`, `AlreadyStored` and `BrokenInvariant` are gone.
  `NotEnabled` and the `NotFound` and `DuplicateKey` of actions went a
  step later (next section).
- What a command can fail with is worked out, not written ("failures
  worked out", in the accepted proposal), on its typed body. Only an
  `intrinsic operation` says it (`fails { ... }`), since it has no body.
- Every case has to be named in the `when` (Claude's choice, as for
  choices): a failure added in a called command is then seen in each place
  that catches. A block for "any other" is noted in SPEC §7.60.9.
- What `try` gives is one of several types, which only a declared choice
  is the type of (Claude's choice): a `when` asks it, on every run that
  goes on, so it cannot be passed on unseen; where such a choice is
  expected it will fit too (part 3 of the plan).
- `Done` (Claude's name) is what `try` gives for a call that gives nothing.
- A failed `Console.ask` has not waited: after the end of the input it
  fails at once each time, so a `repeat` that goes on there is refused.
- Failures nobody can handle are not values: `Overflow`, `TooDeep` and a
  database file that cannot be read.
- Found while building: the prover used a call's promise in the whole
  body. With a command that never ends well (then: one that repeats for
  ever; now also one that always fails) the promise may be false, and then
  everything was "proved", also what comes before the call. A promise now
  holds only where the call ended well (SPEC §7.60.7).

## What a call needs is proved (decided 2026-12-23, built 2026-12-24, G3)

- Niklas: "all requires are proven at build time"; "the way to deal with
  outside stuff is with failures", "in a command". So no action,
  constructor or deletion refuses when it runs: `NotEnabled`, and the
  `NotFound` and `DuplicateKey` of actions, are gone, and nothing in the
  generated code tests a rule (SPEC §7.15). The same holds for a move's
  state, an entity looked up and an identity appended, as the accepted
  plan said ("every rule and every move's starting state is proven where
  the call is written"; "the identity must be shown to be new").
- Proved in the body first, then at the call (Claude's choice): an action
  that tests what it needs itself asks nothing of its callers, and one that
  does not says so at each call, with the values that break it. Nothing is
  written on the action for it: a rule `requires { there: lines |> any(...)
  }` may be written but is never asked for.
- An aggregate's entities have identities of their own by construction:
  every append and every constructor is proved, so the prover may use it as
  a fact, and `any(lambda l => l.lineId = line and l.status is Open)` is
  enough before `order.pickLine(line)`. The alternative was a longer
  test, or a new form in the language; a smarter prover wins.
- What is appended is compared with the aggregate at that line, not at the
  end of the action: an identity that another list has is free only after
  that entity was dropped (Claude's choice; before, the end counted).
- In Lean a check that is false is an error of the reference (`unproved`),
  not a failure of the program: an accepted program never gives it, and
  the executor would show it. Since 2026-12-24 also for an identity that is
  appended twice and dropped again in one action: the reference asks at each
  append.
- An entity that an action reads (`total := lines[line].quantity`) is the
  same need as one it changes, left to the call the same way (the review
  asked for it; first it had to be in the action's `requires`). The rule
  of a function the action calls stays the action's to prove: the call is
  written there.
- A rule that needs more than the largest `Int` to be worked out ends no
  compiled run, since nothing is tested. The Lean reference then says that
  it cannot tell, not something else (`unchecked`). Letting it go on
  instead would make the state checker's theorem false: it leaves out the
  runs where a rule on states is false, and a rule not worked out is not
  known to be.
- What is needed in a round of a loop is proved of the round alone. (The
  review found it proved from "every round passed", which was only true
  after the loop.)

## Constructors are functions (decided 2026-12-23, built 2026-12-24)

- Niklas: "how can filedb.delete(asdf.purge()) work / but not when i store it
  somewhere inbetween"; "you need to realize the syntax i am aiming for and do
  that rather than these super specific things". So a constructor is a
  function that gives an aggregate or an entity (SPEC §7.25.4), also inside:
  its body is among the program's functions and a call of it is the call every
  function has. `Make` only puts what is new in a slot.
- What it needs is proved where the call is written, in a function, a lambda,
  an invariant or a constant too; in an action or another constructor it is a
  need of that body (Claude's choice, the same as for a called action).
- **One aggregate is in one place** (Claude's choice): a `let` of a command
  holds a new aggregate, or one a store gives. `let again := order` is
  `E0301`: two names of one order that both change would be a second meaning
  of a `let`, or a silent copy. A new one kept in a list and taken out into a
  `let` is refused by the same rule for now.
- **What a deletion gives reaches the store** (Claude's mechanics for Niklas's
  rule): it is kept in a `let`, and every run that goes on gives it to
  `delete` once (`E0299`, `E0244`), found by the same reading of paths that
  finds a `try` nobody asked. It has nothing to read and goes nowhere else:
  then nothing else has to be followed.
- `FileDb.insert(Order.create(...))` is a `let` without a name in front of the
  `insert`, so a store is given an aggregate in one way only.
- `private constructor` is what several constructors share (gone 2026-12-26: a
  constructor like any other). A deletion is not called on `self`, by meaning: who
  deletes an aggregate is outside it, and a rule that deletions share is a function.
- The steps of a run (`--trace`) are the `let`s that hold a new aggregate and
  the calls of actions and deletions. An entity's constructor was one too; as
  a call among others inside an expression it no longer is.
- A constant that calls a constructor is proved as written, not checked by its
  run (found while writing the test programs: nothing asked).
- What a constructor gives, with its identity or without, is the type of what
  it returns and is written nowhere; the checker reads the constructors before
  everything else for it, as it does constants without a type (the review: a
  constructor could not hand on what one without an identity gave).
- A constructor is asked for its own rules and those of the constructors it
  calls by name, and for what lies deeper as one need of the one it calls
  (Claude's choice). Each by its own name at every depth doubled the work with
  every level (the review: 5 deep took 50 s); 9 deep takes about 1 s. What
  the constructor's own body settles is not asked again, and of the rest only
  what the answer depends on is read, so a loop deep down costs what it costs
  in a function (the review: 23 s, now 2 s).

## Aggregates are values in a command (built 2026-12-24, part 3a-2)

- The rule before ("one aggregate is in one place", `E0301` for `let again :=
  order`) kept two names of one order apart by refusing the second name. It
  also refused everything Niklas's syntax asks for: an order out of a list, in
  a `var`, from another command. Now any name holds one, and what is refused
  is going on with an old one: after a change by one name the others that may
  hold the same aggregate are out of date (`E0303`, Claude's mechanics).
- Chosen over shared references (a change seen by every name): an aggregate
  would then not be a value, `let before := order` would not keep what it was,
  and the proofs, which read a name as what it holds, would be wrong.
- Chosen over silent copies (both go on, the later save wins): that loses a
  change without a word.
- What a command does with what it is given is worked out from its body, as
  what it can fail with is: nothing new is written.
- Whether a store holds an aggregate goes with the aggregate at run time, not
  with the name, so the item of a list is saved and deleted as the order it is.
- A field read before a call that changes its aggregate, in one expression
  (`order.total + bump(order).total`), is the one from before the call:
  reading goes from left to right, as calls do. Until the review it was
  refused, and with a `let` for the first part it was not: a refusal by place.
- Found in the review: what was read already of an expression must be followed
  too while the rest of it is read (`out |> append(Order.create(...))` in a
  loop).

## `self` in actions and deletions (decided and built 2026-12-24, G4)

- Niklas: "so it is hard to tell a difference between an entity field and a
  local in an action?" `total := n` stays after the action and `left := n`
  does not, and nothing showed which is which. Now what stays starts with
  `self.`: `self.total := n`. The word is his ("Maybe self instead of
  this?").
- **Where** is his too: actions and deletions, with their `requires`. Not in
  `aggregate`, `entity` and `value` declarations ("i don't want this. for the
  aggregates and the entities"): in their invariants a name is always a field,
  so there is nothing to tell apart. Constructors, functions and commands have
  nothing of their own to name.
- One form: the bare name is gone from those bodies (`E0225` with the fix),
  also for a state, a list, a state's field, and in a text (`{self.total}`,
  for which a text now takes `{name.field}` in every body).
- **`self` alone is a value** (Claude's choice, by "an expression works
  anywhere"): the whole aggregate at that line, what a command holds and a
  function reads. `let before := self` keeps what it was. Its entities still
  belong to it, and it changes only field by field.
- **An action is called `self.recount()`** (decided by Niklas
  2026-12-24): what the call changes is of the aggregate, and a call
  without `self` is always a function, which changes nothing.
- With `self`, a parameter may have a field's name, so `E0285` is retired:
  `action Order.tag(note: String) { self.note := note }`.
- `field := self.field else fallback` (was `field := field else fallback`)
  names what moves, also for an entity: `note := line.note else ""`.
- In the run form nothing changed: `self` is the slot the aggregate was
  already in. Old and new programs were compared: the same run form, so the
  same proofs, code and Lean meaning.
- Found in the review, older than `self` but easy to write with it: a `var`
  that got a place of another slot in a loop (`before := self`, `kept :=
  line`) was read after the loop as another name of that place, also when
  the place changed later in the round: a false rule was accepted. It is one
  only where it holds the same before the loop and at the end of every round
  on every way, and where the place is there outside the loop; else nothing
  is known of it but the loop's invariants.

## What a command calls is a value (decided 2026-12-23, built 2026-12-24)

Part 3a of the four syntax rules ("every call gives a value usable
anywhere"), and two limits Niklas asked for on 2026-12-24 ("make sure we deal
with these later on"). SPEC §7.26.4, §7.46.9, §7.52.3, §7.60.

- **Calls are done in the order they are read**, and not done where their
  value is not needed (the right of `and`, `or`, `implies`, `else`). Claude's
  choice: it is what a reader expects, and what a `let` in front of each call
  would do. Inside the compiler that is what it is: `steps.rs` puts each call
  in a `let` without a name before the statement (in an `if` where it may be
  left out), so the run form, the prover, the code generator and Lean know one
  form of call, and what is only computed stays free of effects.
- **A `lambda`, an invariant and `ensures` call nothing** (`E0277`), by
  meaning: who runs a `lambda`, how often and in what order is up to the
  function it is given to, and a promise that asks a question is no promise.
- **What `try` stands before is the call, not what it is given**: `try
  f(Console.ask("?"))` does not catch the end of the input. Else a `when`
  could not tell whose failure it is.
- **`try` as a choice** needs no `when` at once: the choice names what may
  have gone wrong in its type, so nothing passes unseen.
- **A failure is any declared value**, an enumeration too: its name says what
  went wrong. A built-in type, an identity or a list has no such name. In the
  JSON such a failure has `value` where one with fields has `fields`.
- **The prover reads a loop for all its rounds at once, and what a call
  promised in each stays known after it.** Which rounds ran is part of it: a
  round after one that returned promised nothing. So loops that return and
  change a `var` are read as exactly as those that only return were, and
  a `var` that a round gives a value of its own holds that of the last round;
  before, both were known only through the loop's `invariants`.

## Which of a few it is (built 2026-12-24, part 3b-1, G4)

Part 3b of the four syntax rules ("an expression works anywhere a value is
expected"; "not allowed only because of what it means, never where it is
written"). SPEC §7.61.

- **One question.** `is none`, `is Draft`, `when` over a choice, over an
  enumeration and over what `try` gave were five forms with five sets of
  places. An option, a choice, an enumeration, a dimension and a `try` are each
  one of a few, so `is A or B` and `when` ask all of them, with one report for a
  name that is not there (`E0283`) and one for a missing one (`E0284`).
- **One memory of what was told** (Claude's mechanics): the checker keeps, per
  place, which of its few are left (`functions/known.rs`). A condition says what
  is left where it is true and where it is false; both sides of an `if` meet;
  a change takes away what it may touch, and nothing else. A place is any
  expression worked out from names, literals and constants: it is the same each
  time, so the rule needs no list of forms. A copy of a name starts with what is
  known of the name. It replaces what held only for a bare
  name after exactly `name is none`, the states an action could be in, and the
  case in a block of a `when`. What a place is known to be picks its type.
- **`f := place.f else e` in a move is no form of its own any more**: in the
  braces the state is known to be one of the sources, `place.f` reads its field
  and `else` is `else`. So `else` is refused where every source has the field.
- **A choice in an aggregate is stored** as it is printed, one member that names
  the case; the host tells the module which case the file holds.
- **An assignment tells nothing.** (Changed 2026-12-27, "Setting a place tells what it is".) `note := 3` could
  leave `note` an `Int`, but then what a `var` may be given next would change with the line above it.
- **Asking what is known already is refused** (`E0226`, `E0282`), as it was for an
  option: there the place has the type it holds, which is one of nothing.

## Anything is a value, a case and a part of a text (built 2026-12-25, part 3b-2)

The rest of part 3b of the four syntax rules. SPEC §7.1.3, §7.17.7, §7.29.2,
§7.30.2, §7.61.3.

- **A state is a value.** `order.status` was only something to ask and to move.
  Now it is read like a field: kept in a `let`, in a value, a list or an
  `Option`, given to functions, compared, written out. Inside, a state
  declaration read as a type is a choice whose cases are its states, so all that
  a choice can do holds for it, with no second kind of value. A dimension stays
  the thing that moves; what is read of it is a copy.
- **Any type of a value is a case of a choice.** The list of allowed cases
  (values, six built-in types) was a rule about where, not about meaning. What
  stays is what it means: no value may be of two cases, since `is` could
  not say which (`Int` with a refinement of it), and an aggregate is no value.
- **What is given goes to the one case that takes it** (the review: first built
  for the forms `[]`, `none` and `Box { of := 4 }`, a list of cases and no rule). The
  case of its own type comes first, or else the only one where it could be
  written if that case were the type of the place: `3` in `Positive or String`,
  `true` in `Option<Bool> or String`. With two it is refused.
- **No order decides.** A list on its own was read by its first item, and `=` by its
  left side, so `[pay, Cash]` was a list and `[Cash, pay]` an error. Now the item
  that the others can be read as says it, and of the two sides the one that the
  other can be read as; the widest where several can.
- **A state stays of its `state` where it is known which one it is.** A choice
  known to be a `Card` reads as a `Card`, a type everyone can write; a state is no
  type, so its `state` stays and only its fields come into reach. A command that
  fails with a state fails with the `state`, for the same reason.
- **A `Decimal`, a `Date` and an `Instant` from a store are checked**, and an instant
  is put in its one form, since `=` and `<` and what the proofs know of them
  rest on it.
- **A field that the cases left share is read** by its name; where one of them has
  none it is an option, as it already was for states in a rule.
- **Any expression in a text**, not only a name, a field and a call.
- **`<` on `String`, `Date` and `Instant`** (`>`, `<=` and `>=` come from it). Texts
  are ordered by their characters' numbers, so `"Z" < "a"`; the order of a language is
  a function of its own, some day. They are three new `intrinsic` operators,
  provisional (Niklas's rule: a last resort): how a text and an instant are made
  up cannot be read in Entia, so no body could be written for them.
- **A value that holds itself through an `Option`, a case or a state is `E0900`**:
  it was accepted, and the build crashed on the first body that used it, since the
  prover takes a value apart into all it holds. It has a meaning, so it is a gap and
  no rule; a `List` between them works. (Lifted 2026-12-29: "A value may contain itself" below.)

## An operator is a function with a symbol for a name (built 2026-12-25, part 3c-1)

Item 6 of the queue and the first half of part 3c. SPEC §7.20, §7.22.4, §7.24.5.

- **Nothing is said of operators that is not said of functions.** They take what a
  function takes: any type (a list, an option, a text, a whole aggregate), type
  parameters with limits, a function (`numbers * (lambda n => n > 2)`), a rule. What
  stays is what the symbol means: how many operands it has and how tightly it
  binds are the grammar's, and `=` and `/=` are equality for every value, which the
  proofs rest on.
- **What is built in is not declared again**: `+` of two `Int`s means one thing.
  (Since 2026-12-25: one thing in a file, "A name is taken only where it is seen".)
- **Which one is meant is worked out in one way** for functions and operators, in
  three steps: each argument as it is, then its literals as what the parameter
  asks, then everything as what it can become. The first step with one that
  fits decides, so a declaration for the exact type is never beaten by one for a
  choice it is a case of. A name of `standard` is found by the first step only:
  its generic functions take anything, and one of the program for the
  wider type must not take their calls.
- **The arguments of a generic call are read together**, as the items of a list
  and the sides of `=` are (3b-2, "No order decides"): one function, `agree.rs`,
  answers "what one type can these be read as" for all of them. A value
  whose type is known without help comes before a literal, so in `[0, positive]`
  the `0` is a `Positive` and refused, not the list one of `Int`s.
- **The place is asked last.** What the arguments say comes first, so a call means
  the same wherever it stands whenever that fits; only where it does not is the
  type of the place used. The other way round, a wrong type of a `let` would be
  reported inside the call and not at the `let`.
- **The closest is meant, and a tie is refused** (from the review of pull request
  77): compared argument by argument, never by a sum or a maximum. Before, the
  first of several was taken, so the names of files decided.
- **A call that does not agree says nothing to the call around it.** The first type
  that is said is for the message only. Whether such a call can be read as a type
  is asked of the call itself, with that type as its place, at any depth.
- **`>`, `<=` and `>=` that follow from `<` are calls like any other**, of a function
  with one type parameter, so they read their operands as one.
- **What was looked at once is remembered**: finding a type without checking looked
  into every nested call again for each level, so eight calls inside each other
  took over 20 seconds.

## What a build takes on faith (queued and built 2026-12-23)

- Niklas queued it from the Rattle ideas ("queue 2"), doubting the
  framing: "maybe we can prove some of those by proving the compiler".
  So the list is one rule, not names kept by hand: every link between
  "the rules are proved" and "they hold when the program runs" that no
  Lean proof checked for this program (SPEC §7.59). A link that gets a
  proof leaves by itself: `--certify` takes the solver off, a fact the
  prover assumes leaves once it names a Lean theorem (checked by a
  test), and a proved code generator would take the intrinsics off.
- Where it shows (the coordinator's choice, 2026-12-23, as Niklas was
  away; easy to change): `entia build` prints it, `entia check
  --format json` has it, plain `entia check` and `entia run` do not.
- Intrinsics are named as an `import` names them, operations of
  effects with the word `operation`; they are found in the run form,
  so a use through a generic function counts.

## Proofs trust only written rules (decided and built 2026-12-25)

The proofs of actions assumed that an aggregate is in a combination of states that
the state checker had found. True of what the program makes, not of what a store
gives: an order edited by hand, or saved by an older version of the program, could be in
another, load without a word, and an action proved to keep a rule then broke it.
Asked whether loading should check that, Niklas: "the idea here is that invariants
gets checked at borders so it shouldn't load". Two ways were put to him: refuse
at loading every state that the program of today cannot get to, or let the proofs
know only the invariants that are written and have the error name a missing one. He
picked the second ("yes"). The first would stop old orders from loading when an
action is removed, for a reason written nowhere.

So one list of facts is written, proved, assumed and checked at loading: the
invariants, with identities unique in the whole aggregate (at every depth, as the
proofs assume). SPEC §7.8, §7.37, §7.44.3. Of 204 programs of the repository 9
needed one more rule; each was named by the error. Claude's choices (mechanics):

- **A rule on states is proved like any other**, once, by the prover. The state
  checker keeps two things only it can do: a shortest run that breaks a rule on states
  (`E0300`), shown where the proof of its last step fails, and the warnings. Its
  limit of 8 entity states is gone; where it gives up on those warnings it is an error (below).
  Its false alarms refuse no program any more.
- **An entity that comes in is new.** The prover knows of an entity given to an
  action or to a constructor of its aggregate that it is in a state its own constructors make, since
  nothing else can be given there (`E0301`). That was the state checker's knowledge;
  without it, lines given to `Order.create` would need a `requires` each time.
- **Rules of every entity are proved**, also of one no aggregate owns or that no
  action reaches.
- **The missing rule is searched for** among tests of states too, also of the
  entities of lists (`lines |> all(...)`), in one solver, within a fixed number of its
  steps for each action (at most 3 to 5 seconds in the programs measured, about 1 where it
  finds one). Of what does it, the error names the fewest.
- **Not chosen:** adding the missing rule by itself. A program's rules are what
  is written in it.

## Noted for later (2026-12-22)

- `lambda`: kept for now; Niklas wants to revisit it ("sometimes () sometimes
  not", and `()` reads as an argument list). Ideas so far: `{ line => ...
  }`, `|line| ...` (clashes with `|>`), `given line => ...`. Not started.

## A function is a value (G4 3c-2, 2026-12-25, SPEC §7.39, §7.50)

The rule (Niklas, 2026-12-23: an expression anywhere a value goes, a type anywhere
a type goes): a function type is a type as any other, and a value of it is kept,
given, given back, compared and called where it stands. Before, a parameter that
takes a function and a field that keeps one were two concepts, and nothing else held
one. Claude's choices (mechanics):

- One way for all: `f(a)`, `rule.score(a)`, `pick(true)(a)` and `(list |> at(1))(a)`
  are one kind of call of what an expression gives. In the run form nothing is
  new: a kept function is a case of a choice named by the function type (§7.50.5).
- A name of a function means what a lambda that calls it means, so generic
  functions, those of `standard`, those that take functions, those for wider types
  and those with `requires` are given by name; what they require is proved for the
  types asked (`E0310`). Alone, a name that does not say its types is `E0249`.
- A function type has refinements as every value has (`value KeepsZero refines
  function(Int): Int` with a rule on `value(0)`), and functions are compared
  wherever values are.
- A chain gives its left side to the arguments right after it: `3 |> adder(4)()` is
  `adder(3, 4)()`. A call's result is chained into in parentheses, `3 |>
  (adder(4))()`, as any expression that gives a function is.
- A function type is not wider than another: `function(Int): Int` is no
  `function(Positive): Int`, except for a name or a lambda, which is read as what is
  asked. A value needs `lambda n => f(n)`.
- What is stored keeps no function (aggregates, entities and their states), and
  neither does a failure of a command: data that leaves the program would need a
  name for each function that stays the same when the program changes.
- Ending: a function that is called again through a function it gives back is
  `E0248`, even where it would end; the check follows who writes a function, not
  what is counted down.

## A name is taken only where it is seen (decided 2026-12-24, built 2026-12-25)

Niklas decided on 2026-12-09 that nothing is imported by itself, and that
`standard` is not special. Yet every name `standard` declares was taken in every
program. He asked for that to be dealt with (2026-12-24). The rule, for every kind
of declaration, every library and every place a name is looked up: a file sees its
own folder and what it imports; a name means what the file sees; only two that one
file sees clash (`E0200`, at the import). SPEC §1.5.3.1, §1.5.4. Claude's choices
(mechanics):

- **The clash is reported at the import**, not at the declaration: the declaration
  is fine, and the import is what brings the second one.
- **Own first, then everything.** A call or an operator picks among what the file
  sees; only when nothing fits among all others, so that the message can say
  what to import. "Fits" is asked with care (review of pull request 79): a side that
  says no type by itself (`[]`, the right side of `n is Int and n < 100`, a side of
  a combination) may still be for what the file sees, and then it is. A test puts two
  folders that nobody imports beside one that uses `standard`
  (`names/not-imported-changes-nothing`).
- **What the language gives has one type.** A literal is `standard`'s `Int` also in
  a folder with its own `value Int`; a condition is its `Bool`.
- **A limit has one meaning.** What `Item: Addable` asks for is worked out once for a
  type, `standard`'s operator first, not once for a file: a generic function
  would otherwise mean different things by who calls it.
- **One pass, before the checker.** `entia_check::names` marks each name that means a
  declaration of the program that a library has the name of (U+E000 at its end,
  §11.2.1). Everything after it compares names, as before, and
  nothing else knows of files. The alternative, a file with every name everywhere
  in the checker, the prover, the run form and Lean, is a second way to look up
  for each of them. The mark is taken off where text leaves: messages, results,
  stored files, exports.
- **A top folder named like a library is refused** (`E0266`): `import standard {`
  would mean two things.
- **Left:** two folders of one program that declare the same name (§1.5.6, PLAN
  item 11).

## The state checker follows what is asked (decided and built 2026-12-25)

An entity with 9 or more states lost the run in the error of a broken rule on states and
the warnings about unused states: the checker counted the entities in every combination of
states, and the time doubled or worse with each state more. Niklas: "not sure why it is soo slow to check, it doesn't
sound too difficult", and "we should only prove what needs to be proved (based on the actions)". SPEC §7.8,
§7.9, §7.14.7, §11.2. Claude's choices (mechanics):

- **Ask only what a rule or an action asks.** The checker starts with "any number" for every combination and tells
  "none" from "some" only where a condition depends on it. And each question (is this state reached, does this action ever
  end well, is this rule broken) is answered by following only the state fields and lists it depends on, through the
  actions that change them. 9 states: 6 seconds before, 0.2 now; 20 states with an action for each step 0.5, 40
  states 1.6; three state fields of 6 states each 0.5. (The first build followed all fields together and
  counted lines, not what a line costs; the review found programs that took 40 seconds.)
- **A state is unused when no constructor sets it and no action moves to it** (Niklas: "if there
  is no action to move to a state or a constructor which sets it then the state is unused?"). That needs no
  following at all, so it is said for any number of states. A state that is moved to, but only from where no run gets, is said too.
- **What cannot be followed is refused** (Niklas, 2026-12-25: "so i prefer if the build fails rather than not detect
  unreachable", and "since this is just a thought experiment it is ok if i have unwritable programs for now"): `E0304`, at
  the action or state, naming what it depends on. Before a program is refused each state field is tried as a graph of its own, his
  idea ("just build a graph for a state and their actions"). The checker ends when all that is not ruled out was found, and looks
  first where something new showed up (from the review), so 30 flags asked about together take 0.3 seconds. Refused is a
  program with something unused that only shows when all combinations of 18 or more flags are followed, and no other of the
  repository.
- **Every run shown is a real one.** What the checker follows leaves data out, so a run it finds may be none. It
  now only names calls to try; the solver looks for arguments with which they break the rule, as it does for a rule on data, and only then is
  it shown, with the calls as a command writes them. Runs with one and two entities are tried first, shortest first, and when a
  run is none, the next way is tried without the step that failed. A text with rules, a date, a value or a choice is
  written as one that keeps them. So there is one kind of run and one way to show it, and
  the mark `"approximate"` is gone. For this the runs of every rule make the lists of entities that a
  constructor is given.
- **No twin in Lean, an exception to "Lean for everything".** The checker was written twice, in
  Rust and in Lean, with a proof that it leaves no state out. Since the proofs trust only written rules (above), nothing is accepted by
  what it finds: a mistake in it could lose or misplace a warning, or lose a run. A second copy of the new checker and its proof would cost more
  than all of it is worth. It is tested instead: the Lean executor runs every run shown, in the test programs
  and in random ones, and no warning may say that something is unused that a random run uses. (Niklas: "i dont understand, but you do what you think is right".) What
  the *proofs* rest on stays in Lean: that an entity made outside an aggregate is as its constructor made it (`Outside.lean`).
- **Not chosen:** a bigger limit for the old counting (the cost grows the same way), or no checker at all (the solver alone finds runs of up to
  five calls to a broken rule, and cannot tell that a state is unused).

## What always fails is refused (decided and built 2026-12-25)

Queue item "Catch more always-failing calls when building" (Niklas 2026-12-23). SPEC §7.62, `E0305`. What a call needs has been
proved since 1b; left were the failures no rule speaks of.

- **The rule**: what is certain to end in `Overflow` or `TooDeep` on every run that comes to it is refused, wherever
  it is written and through every kind of call, with what is known at the call. Not only literals: `a * b`
  where both are known to be above 10,000,000,000.
- **Only what is certain** (told to Niklas 2026-12-25): `a + b` of unknown numbers builds as before.
- **Nothing about stores.** The queued case `MemoryDb.delete(order.purge())` after `FileDb.get` is out. Niklas
  2026-12-25: "wrong store makes assumptions about the stores which we won't know anything about in the future?" An
  error for it needs the compiler to know how each store works; a store of a library may share its data with another.
  The run fails with `NotFound` as before. It belongs to the review of how the compiler knows stores (PLAN "To review
  with Niklas"). The same goes for a `get` after a `delete` and for inserting twice.
- **A reading of its own** (Claude's choice, mechanics): the prover reads each body once more, only as it runs, after all proofs are
  done. It cannot make a proof succeed or fail, so what the build trusts is the same, and Lean has no
  twin of it, as with the state checker.
- **Known loops and calls are read through, up to 40,000 expressions**, so that the build stays quick; past that a body is
  read without them.
- **The first round of every loop is read** (review 2026-12-25), as nothing but what holds before the loop is needed for it. Later rounds of a
  loop whose number of rounds is not known would take following it or an induction; left.
- **One solver looks for runs that end well**, and each run found settles all it comes to, so the time does not grow with
  the number of branches.
- **A hole in the proofs, closed 2026-12-25** (found by the review; in main until then): what a loop's `invariants` say was known after it
  also of runs in which a round had returned, though such a round need not keep them. So `g(p, n)` could promise `result > 0`
  and give -5. Now it is known only where no round returned (SPEC §7.19.7). No program of the repository rested on it. Lean could not have caught it: with
  `--certify` it proves the formulas the prover makes, and that these say what the program does is trusted (PLAN, `vc_sound`).
- **Tests that ran into an `Overflow` on purpose** now get the number as an argument of a command, since the literal ones do
  not build.
- **Too long to follow is not an error, "for now"** (Niklas 2026-12-25, who asked whether it could be "too complex", as in the
  state check, `E0304`): it would refuse correct code, as a sum over 100,000 rounds, and trusts nothing false: a number
  too large stops the run and nothing is saved. PLAN "To review with Niklas".

## A run shows every aggregate it made (queued 2026-12-23, built 2026-12-25)

Queue item "Show every aggregate a run made" (Niklas 2026-12-23, "queue those 3"). SPEC §12.4.1.

- **The rule**: an aggregate is made where a constructor gives it, wherever that call is written. The result of a run
  has every one that no store took and that was not deleted, in the order they were made, each as it is now. Until then it had what
  each `let` of the command held at the end, so a loop showed its last round and a list nothing.
- **What follows from it** (Claude's choices, sent to the coordinator before the merge): one made only to read something of it is
  shown (`Order.create(...).total`), also in a function; so is one a called command made, whether it hands it back or not, and one whose
  `var` got another value. So more commands print a result than before. What a rule works out, and an
  `Order { ... }` that a constructor writes and does not return, is not made.
- **A command that failed after `try` made nothing**, as it stored nothing (§7.60.5). What its caller made for its arguments stays.
- **Why not "what can still be reached at the end"**: whether an order shows would then depend on names, and one that was
  forgotten, which is what one wants to see, would not show.
- **How it is known which one is which**: an aggregate gets a number when its constructor gives it, and every change
  keeps the number. Comparing what they hold does not do: two orders may be alike. No program can read the number.
- **One evaluator in Lean, not two**: it is written once for "work out a value" and "work out a value and keep what is made", with a
  proof that both give the same value (`callFn_keeping`). So what is proved of functions is still about what runs.
- **Everything in an expression runs from left to right** (SPEC §7.26.4). Before, what is only computed ran after the commands
  called in the same expression, unless it read what they change. With the made ones in order that could be seen
  (`[Order.create(1, 5), makeOrder(2)]` gave 2 before 1); random programs found it. The one rule replaced the exception.
- **The same order without a command, and once** (SPEC §7.17.3; found by the review). The fields of a `Name { }` ran in the
  order declared, `a > b` with one's own `<` made `b` first, and `box() is Yak or Zebra` ran `box()` once per case. Nothing showed
  it before aggregates were listed. The rule is set once, where an expression becomes the run form (`Expr::in_turn`, and the
  form `once`), so what runs, the proofs and Lean read the same; none of them has a rule of its own about it.
- **Left then**: stores, `withIdentity` and `Unidentified<...>` did not run in Lean; done in the next section.

## Every command runs in Lean (queued 2026-12-23, built 2026-12-26)

Queue item "Run every command in Lean" (Niklas 2026-12-23, "queue those 3"). SPEC §7.28.8.

- **The rule**: the run form carries every command the compiler accepts, and the reference runs what it carries. There is no
  list of what it cannot run, so nothing new can be added to the language and left out quietly: the refusal is gone.
- **One model of a store, for every store**: `FileDb` and `MemoryDb` differ only in what is there at the start and what is
  kept at the end, which is the host's. The operations are written once, by the store's name, and a third store needs nothing in Lean.
- **A store holds JSON, not values**, as the file does. So the model says what happens with a file edited by hand, and members
  the program does not know. That what is written reads back the same is a theorem (`read_write`) and not an assumption.
- **What a failed command undoes is one record** (`Run`): the aggregates it made and its stores. `try`, a failed run and a failed
  argument all go back to it, so "all or nothing" is one proof and what is added to a run later is undone with the rest.
- **What a store gives is checked in Lean by the run form's types** (`members`, with refinements), which the code generator
  now reads too; before it worked them out for itself.
- **The reference executor runs the model that the theorems are about**: it adds only the terminal, the file and the trace.
- **Found on the way, fixed in the compiled side**: a run that ended because of a broken `db.json` lost its `--trace`; two
  identities in a hand-written file that are no numbers were ordered as they stood; a case in a list was called a "state" when its value had a
  member of that name. All three from comparing the two on random changes of `db.json`.
- **One reading of `db.json`** (found by the review): the compiled side read it with a library that rounded numbers no command
  uses, wrote `\b` where §12.4 says `\u0008`, and stopped at a depth nobody had said. Both sides now have the same small reader and writer,
  so the bytes and the words of a refusal agree, and the limit of 128 levels is in the SPEC (2,000 since 2026-12-29).
- **An aggregate goes to a store under a name beside it** (`Order/number/{...}`, as `get`, `all` and `delete` ask), not with a member
  `identity` mixed in with its own: a field or a state of that name was lost when it was stored. Older than this work; the review found it.
- **The audit is of what a statement leaves**, not of steps: an aggregate a function made and a store was given is in no step
  and no result, so it was checked nowhere.
- **Left**: that the text of the file is read as the JSON it is, and the replacing of the file, are trusted. A rule whose
  numbers pass the largest `Int` on the way still ends the reference and not the program (SPEC §7.26.8), since rules are proved and not run.

## A limit is checked where the type is given (queued 2026-12-25, built 2026-12-26)

Queue item "Enforce type parameter limits at calls". Niklas 2026-12-25: "i am surprised that it doesn't work that way since
this was the intention all the time with those constraints". SPEC §7.22.1, §7.22.3, §7.22.4, §7.24.3, §7.49.3.

- **Why it was not so**: a function took no entities when type parameters were built, so every type was a `Value` and there was nothing to
  check. When functions began to take entities and aggregates, `Value` got a meaning at the call and the check was not added.
- **The rule**: a type parameter stands only for a type within its limit, and that is checked in one place wherever one is
  filled in: a call, an operator, a function given by its name, the choice between functions of one name, a value with
  type parameters, a shape, and the types `standard` declares (`Identity`, `Unidentified`, `Deleted`). The error names the type,
  the limit and why, and is never inside the function.
- **The kinds**: everything is a `Type`; an aggregate or an entity is an `Entity`, an aggregate an `Aggregate`; the rest are values.
- **`Entity` and `Aggregate` are limits** of functions, operators and shapes, with `Identity<Item>` and `Unidentified<Item>`. What
  an `Identity<Item>` holds differs per entity, so a body cannot read it. Such a function is proved for every type, used or not,
  with a `String` in place of the entity and of its identity: the body knows no more of them than of any type.
- **A call in a generic body means one function for every use** (found by the review), and so does a function given by its name. It was chosen again for each use, so
  a use with an aggregate could take a `kind` for aggregates that gives another type, and the error came inside the function.
- **A shape asks for functions with its type parameter inside other types**, as `Identity<Item>`: the first thing one wants of a shape for
  entities. The rule against it was a shortcut of X13.
  What the shape asks for is called as any function is, with its arguments read for the shape's types,
  and a use runs the one with exactly those types.
- **A generic value holds what its fields hold**, not what a function in them takes: `Reader<Order>` with a field `read:
  function(Item): Int` is a value, as `Box<function(Order): Int>` is.
- **A shape's own limit counts** (decided by Niklas 2026-12-26: "No, only what Ordered asks for"): `Ordered<Item: Type>` lets an
  aggregate with its own `<` fit, so `=` is not allowed in a function limited to `Ordered`. Before, every shape allowed `=`, which was
  only right while every type was a value. The other way was that only values are `Ordered`.
  A type parameter that the header puts in a value (`List<Counted<Key>>`) stands for values only and is compared.
- **`standard` says what it means**: `Unidentified`, `Deleted` and `withIdentity` are for an `Aggregate`; they said `Entity` and the
  compiler had the rest as a rule of its own.
- **A value holds only values, whatever the limit says**: `Box<Item: Type>` may be written with a wider type parameter in the header of a
  function (else no operator with the limit `Ordered` could take a `Box<Item>`), and the type parameter then stands for values
  only, told at the call.
- **The identity of an entity is a value everywhere**: a field of a value or an aggregate could hold `Identity<Order>` and not
  `Identity<OrderLine>` (`E0232`), a rule by place left from E5. It made `countBy(lambda line => line.id)` an error inside `standard`.
- **Nothing in Lean**: a limit is settled when a program is checked, and no type parameter reaches the run form (SPEC §7.22.5).
- **Found on the way, fixed**: `Identity<Money>` was a fault of the compiler (`E0901`, in a field of a value a crash), and a function kept
  in a generic value by a generic function was `E0201`.

## What a type holds may be wider (queued 2026-12-25, built 2026-12-26)

Queue item "Let lists of cases fit wider lists". Niklas 2026-12-25 said yes to one rule: if a value fits somewhere, it also fits
inside a `List` or an `Option`; the same for functions. SPEC §7.63.

- **One question, asked in one place** (`functions/fitting.rs`): whether a type becomes another, and how. A list, an option, a value
  with type parameters and a function become another when what they hold does; a function the other way for what it is given.
  A name of a function, a lambda, a `let` with a function and a field all go through it; the separate rule for functions given by
  their names is gone.
- **A generic value is judged by its fields**, not by a mark on its type parameter: nothing for the author to write, and
  a value that holds a function taking `Item` goes the other way by itself. Its rules are proved again, since equality and the
  like can say another thing of the wider type.
- **Nothing inside is proved** (changed the same day, see "What fits, fits everywhere").
- **Copying**: a value is made again as a case is, so nothing at run time knows of two shapes of a list. It costs time in the length of the
  list, and nothing where the values are the same when the program runs (`List<Positive>` as `List<Int>`).
- **A function stays the same function** when it is read as another type, over one type or several (SPEC §7.50.8), so `=` does not depend on which
  `let`s it passed through.
- **The order of what is written does not decide** (found by the review): both sides of `else`, a list written beside a name in `=`,
  and a type parameter that functions say, are read as the type that all of them can be read as. A lambda that writes a wider type for
  its name has that type in its body.
- **Two cases of one choice** may not be a list of a type and one of its base, as the two are the same values. A
  generic value or a function of other types is made again and so another value: `Box<Positive> or Box<Int>` is allowed.
- **Lean**: the list is a new form of the run form (`listMap`), with its type and that it always evaluates; the rest is made of functions,
  choices and records that were there.
- **Found on the way, fixed**: a choice with a function type over a refinement as a case crashed the build, and so did a rule of a value with type
  parameters that calls `contains`.

## What `<` gives (queued 2026-12-25, built 2026-12-26)

Queue item "Make all comparisons work where `<` does". Niklas 2026-12-25 said yes to: if `a < b` works, so do the other three, with
their meaning from the same `<`. SPEC §7.24.4.

- **The rule**: `a > b` is `b < a`, `a <= b` is `not (b < a)`, `a >= b` is `not (a < b)`, wherever that has a meaning. It asks nothing of
  the types. Before, both operands had to say one type that fits the shape `Ordered`, so `card > Cash`, a `<` with `requires`, a `<` of
  a weight and a number and most of lists were refused though the `<` worked.
- **Nothing special in the compiler**: an operator of `standard` with a body means its body (SPEC §7.21.4), as `/=` always did.
  The extra condition for these three is gone. The files in `standard` say the same as before, and so do the imports.
- **Two types, one way**: `weight < 3` says nothing of `3 < weight`, so `weight > 3` is refused where only the first is declared.
  The other choice, `weight > 3` as `not (weight < 3)`, is wrong for a weight of 3.
- **One's own `>` goes with the `<` it is proved to agree with.** With a `<` for cards and one for payments, a `>` for payments was meant for two
  cards too, so `a < b` and `a > b` could both be true. Now the `<` for the operands decides, and the `>` is only a quicker way to work out that one.
  The `<` that a `>` goes with is the one that its own file means, as that is what the proof reads; the file of the use may see another.
- **The library's own `>` on numbers obeys that too**: it goes with the library's `<`. A program with its own `<` for `Int` gets `>` from that
  one, by `operator ">"(Item, Item)`. What a limit asks for stays the library's in every file.
- **A built-in type is not read as an `Option` of it for an operator**: a file that sees only the program's `<` for two options does not get it for
  two texts, where the texts have one of their own; it is asked to import that. Before, `"x" > "a"` was false there without a word.
- **A `>` of functions is proved for each function it is given**, like one with type parameters for each list of types: there is nothing to
  call before that.
- **What is proved of one's own operator is of where both have a meaning**: what the `<` `requires`, and that an operand is of the refinement
  it takes, is assumed. That a `>` says something where the `<` does not is allowed.
- **`=` is not part of it** (coordinator 2026-12-26, from what Niklas decided 2026-12-09): it has one meaning for all values.
- **Nothing in Lean**: which `<` is meant is settled when a program is checked, and the run form has the call of it.

## What fits, fits everywhere (queued and built 2026-12-26)

Queue item "Accept more types that fit": what the two builds before had left out. Niklas, 2026-12-26: "Queue all of them". One rule: a value
that can be shown to fit a wider or a refined type fits it, wherever it stands. SPEC §7.63.7, §7.63.1, §7.18.3, §7.24.3, §7.46.7.

- **One proof for every item** instead of "nothing inside is proved". The reason against it was that nobody sees the proof; it is the same as for one
  `Int` given as a `Positive`, and the report says which rule. The function that makes the one of the other `requires` the
  rule, so proofs, constants, `--audit` and reports read it as they read any `requires`: there is no second kind of obligation.
- **No new syntax** to say "all of these are positive": `where`, `all` in a `requires` and loop invariants say it.
- **A bigger choice** takes a smaller one case by case. It stays another type and is made again, as a case is.
- **A shape's field takes what becomes it**, by the same question as every place asks; the separate comparison is gone. A
  limit speaks of types and not of values, so nothing can be proved for it, and a field that needs a proof does not fit there.
- **In a generic body a field, a call or an operator of the limit is of the type the limit says**, in every use. Otherwise `item.pay is
  Card` would be an error for a type whose `pay` is a `Card`, inside a function its caller did not write.
- **A limit gets the operator that `a < b` means**: the closest that takes both. So `cards |> max()` works with a `<` for payments.
- **Which function is meant** where an argument becomes several: first those that need no proof, then the one that becomes the others.
  This made a `List<Payment>` closer than a choice with that list as a case, which was `E0247` before.
- **A proof reads a function inside itself while what it is given gets smaller** and is written out, up to 1,000 times. So a tree written in
  a body is proved to the last leaf. A tree nobody knows is not: that needs a proof by induction, which nothing here writes.
- **Found on the way, fixed**: a list made by a loop inside another loop left a name in the proof that nothing declared, so
  every proof about it was `E0311`.

## Rows of `if`s (queued and built 2026-12-26)

Queue item "Prove long actions with many ifs". Niklas, 2026-12-26: "Ifs that don't depend on each other shouldn't cause multiplication of
scenarios". SPEC §7.19.8, §7.46.11.

- **The rule**: where the sides of an `if` come together, what has to hold later is proved to hold there already, and what follows is read
  from that alone. So a row of `if`s is as many small proofs. Lean: `Entia.Run.row_keeps`.
- **Only in the prover.** No syntax, no `requires`, no splitting of an action. A hand-written "this holds here" was not chosen: a program
  would say for the solver what the prover can work out.
- **What to look for is not guessed**: the invariants of what changed, and what the lines after need, read ahead with every `if` on the way left out.
- **It only adds proofs.** What it does not prove is asked of the body read whole, as before, and errors and examples come from there.
- **One change in several `if`s** (`if isNew { append }`, `if isNew { count }`): an `if` that breaks what held before it is settled together
  with those after it, where that holds again.
- **The body whole first, where that is almost nothing to prove** (2026-12-27; a 50th of a proof's budget with
  at most four `if`s, a 250th with more): a short body keeps the proofs it had. With
  more budget the solver also proves six `if`s so, in a moment, but Lean then takes minutes to re-check them. For the same reason a body with
  more than four is proved whole only where the proof's core tests at most four conditions.
- **Lean gets what a proof rests on** (2026-12-27): where an `if` ends more is proved than what follows turns out to need. With `--certify` only
  the facts in the unsat core of a later proof are re-checked, from the body's own proofs backwards; a fact that cannot be told
  in a script counts as needed, and one that is not needed is taken out of the script Lean gets, so none is trusted unchecked. Without this the checks on GitHub took 4.5 hours in place of 45 minutes.
- **What two sides share is written once** (`x + (a or 0)`, and not two values that each hold all of `x`), for the bodies read whole.
- **Reading ahead assumes nothing of a value that may not exist**: a command that always fails may promise a value of a type whose rules
  contradict each other, and everything follows from such a value. Found by trying to break it, before it was merged.
- **Every reading asks what the body asks**: what a `requires` itself needs is asked in the readings of rows too, through the same function. The
  first version left it to the body read whole, which is skipped when the rows prove everything, so a false promise was accepted. Found by the review.
- **The line a loop is at** is a copy, read again after each change: where an `if` ends, that it is still the line in the list is one of
  the things proved there. Without it a row that changes the line and the total was `E0311` from nine `if`s.
- **A sum of a term with many conditions** (SPEC §7.46): a comparison that reads what many `if`s left is one condition as it is, not worked
  out into all its ways, and a condition is an `if` around the term, not a factor of it. So such a sum is the same however often it is read, and stays linear.
- **What the body promises is asked of what is there now, too** (2026-12-27, found by the review): read ahead through the plain lines that follow, a
  promise speaks of all they add, and what the next `if` needs does not follow from that. An action never had this, as its invariants are asked
  of the aggregate as the `if` left it. It is one reading ahead with and without those lines, so it is so in every kind of body.
  What is proved from a loop's `invariants` that are not proved themselves is still asked of the whole body, for the example: it breaks that too.
- **A limit on what is asked, not only on the answer** (2026-12-27): the solver's steps do not count what it takes to read a question, and what is left
  of a list after n removals doubles n times. So a script too long written out is not asked, and the sum of a too long term is not worked out
  (SPEC §7.44.8). Without it thirteen removals in a row took over a minute though settling them takes two seconds, and a wrong row could take minutes to refuse.
- **What a rule of a loop needs itself is asked** (2026-12-27, found by the review, also so before this work): a call in `invariants` has its `requires` proved like any other.
- **From others**: Rattle (Niklas's pointer) has its proofs written by hand, so it has no such problem and no answer to it. The idea of a fact at the
  place where paths join is that of loop invariants, here found by the prover.
- **Found on the way, fixed**: `last := next` in a loop that also changes `next` was taken for a round that leaves `last` alone, so a
  false `ensures` was accepted, with numbers, texts, `Bool`s and values with fields (also before this work). SPEC §7.46.10 now says what such a `var` is.

## `--certify` is on hold (decided 2026-12-27)

Niklas: "put the certify on hold for now". Lean proving every answer of the solver again was the slowest check on GitHub by far (45 minutes, once
4.5 hours), and work on the prover went into what is easy for Lean and not into what programs need. SPEC §7.48.

- **What stops**: the checks on GitHub and the default local check no longer run it, and nothing is changed only to make a program pass it.
- **What stays**: the flag, its code and its cases, and its promise that a program it accepts was re-checked. The Lean proofs of the core, the
  reference and the comparison of the compiler with it are not part of this and go on.
- **What it costs**: day to day Z3's answers are trusted, as they always were in a build without `--certify`. A newer feature may be refused
  with `--certify` though it is right.
- **What brings it back**: the incremental build, which keeps Lean's proofs from one run to the next. What to do then is in PLAN.md, "Left with `--certify` on hold".
- A conformance case about `--certify` is checked without it as any other case (mine): not one is skipped, and the runner says how many there are.

## Rules that contradict each other (decided 2026-12-27)

Asked whether rules that nothing can ever keep, such as `low > high` and `high > low`, should be a build error, Niklas said "Yes". The idea is
Dafny's, which warns. SPEC §7.64, `E0306`. The rest here is mine (mechanics).

- **An error and not a warning**: nobody means it, and everything can be proved of such a value or in such a function.
- **Everywhere something else has to keep the rules**: `invariants` of every kind of value, entity and aggregate, `requires` of everything that is
  called. `ensures` and a loop's `invariants` are proved of the body they stand in, so contradicting ones were refused already.
- **Not known is accepted**: the prover may only refuse what it has proved. A refused program would otherwise depend on how hard its rules are.
- **It is asked apart from the proofs**, as "nothing keeps these rules", with a tenth of a proof's budget. It gives the proofs nothing, so it can make no
  program accepted. Checking a program takes about 20 ms more.
- **An action that another one calls may have a rule against the invariants**: a case of the suite does just that on purpose
  (`action-calls/runs-only-through-calls`): between two lines of an action they need not hold. So there, and in what such a body calls, the
  invariants of entities and aggregates do not count. For what only commands call they do.
- **One mistake is one error**: what follows from the contradiction (the rule that is broken at each call, the action that never
  runs) is left out. The rules named are a smallest set: with any of them gone it is not proved any more.
- **A use is not the declaration**: a value or a function with type parameters whose only use cannot keep the rules has
  nothing wrong with them, also when nothing in the type has a rule (three different `Bool`s). So only a use that stands for every one
  is asked: with `String`, which values now have too, used or not, and with functions nobody knows, each parameter its own. For a type parameter limited by a
  shape there is none yet: that is a build of its own (PLAN, "Prove generic functions for every type"). The first version asked every use; the reviewer found it.
- Tried on random rules against every combination of small values: no rule that something keeps was refused.
- **A line that never has what it needs is an error too** (second part, SPEC §7.64.6, `E0310`): what an action needs and does not settle is left to its
  callers, and nobody noticed when no caller could ever give it. Now that is asked with the needs that are left open, as the opposite of each.
- **Of a call the whole call is asked, not each need in it**: `toggle(n)` may move only `if n > 0`, and a caller where that move never works may
  still call it with `0`. A first version refused that; random actions, run on every small value, found it.

## Setting a place tells what it is (decided 2026-12-25, built 2026-12-27)

Asked whether Entia should know that `note` is 3 right after `note := 3`, as it does after a test, Niklas said "yes": setting a value tells as
much as testing it does, for options, choices and fields, until something may have changed it. SPEC §7.61.3. The rest is mine (mechanics).

- **One memory**: it is the one of what tests tell (`functions/known.rs`), with the same rules for when it ends, so a called
  action and another identity end it as they end a test. A place is set in one function (`Checker::tells`), for names, fields, states and new aggregates.
- **The whole value is read, not only its outside**: `box := Box { note := 3 }` tells `box.note`, and `[Card { ... }]` its item, at any depth.
- **It only accepts more**, which is what Niklas was told. A test narrows the type of a place, so that asking again is refused (`E0226`); had an
  assignment done the same, `let pay: Payment := Card { ... }` and then `when pay { ... }` would have stopped building, and `var n := note`
  could no longer be set to `none`. So each fact keeps what tests alone say, an expression is read by that first, and by what
  was set only where that fails. It is done for each expression, so one line can do both.
- **Not from a function's body**: `note := half(4)` tells that `half` gives an `Int`, or an option if that is its type, and `result` of an `ensures` says no
  more here. That is what a type is for; a test of the same call would tell no more.
- **In a function for any type** a call of another such function has no run form, since what it calls is made in each use. What is known is known of
  run forms, so such a value told nothing, by a test either. It now has one that stands for it (`functions/unmade.rs`): a call of a function that is not
  there, the same for what is written alike and calls the same, with all it reads, so that it ends as any other. Where the call that is made would be no
  place that something is known of (a `lambda` in it, a list made again item by item), it is like no other. Nothing runs it.
- **Tried** on random bodies with options, choices, loops and lines, compared with an interpreter written apart, with main's compiler
  (nothing it accepts is refused) and with the Lean reference.
- **Through loops** (2026-12-27): what a round may change was forgotten at the loop, also where every round leaves it a
  number, which refused right programs. Now a loop is read with all that is known before it, and again with less where a round leaves less, until the
  rounds leave what they start with (`Checker::rounds`): the most that is true of every round. What the readings before the last one
  added is taken back. A loop in a loop starts from what it left the last time, so the readings add up over the depth and do not
  multiply. All of it counts as set, not as asked, so a test in a round that was right stays right.
- **A block that no run comes to** (its test says the place is not what it was set to) says nothing of what is known after it (`never` in
  `functions/known.rs`); only what was asked is joined with it as before, so that nothing is taken away.
- **What holds in one case only** is not kept where the place may be another. Tried and taken back: a field that several cases have is read in one way for all of
  them, so such a fact without its condition accepted a wrong program. Queued as a build of its own, "Remember what holds in one case".
- **Found on the way, fixed**: `let n: Option<Int> := x else 4` gave `x` and never `4`, as `x` was taken for the value of an `Option<Option<Int>>`.

## Identities with rules of their own (decided 2026-12-25, built 2026-12-27)

`identity number: OrderNo`, with `value OrderNo refines String { ... }`, was refused, though a value of several fields with
rules was not. Niklas: "queue it". SPEC §7.35.1. The rest is mine (mechanics).

- **The general rule**: a refinement or an enumeration may stand wherever what it refines may, as the identity or as a field of one. An
  `Identity<Order>` already held whatever type the field has, so only the check of the declaration had said no. A combination
  is a value with fields, so it counts by its fields.
- **A literal has to keep the rules where it becomes an identity, not where it is compared**: `order.number = "A"` is `false`, as for any refinement.
  It is the literal that is let off, not the type: an `Identity<Order>` read as one over the bare base was a second type of the same
  name, and through a type parameter it reached a function that counts on the rules (found in review).
  The same holds next to a refinement, by the same path (SPEC §7.23.4), also in a list and after `else`.
- **A literal is an identity where it chooses, too** (SPEC §7.14.9), as it already was a refinement there. This changes programs that
  built before: with `f(a: Decimal)` and `f(a: Identity<Floor>)`, `f(3)` now means the second; with `value Mark is Decimal or
  Identity<Floor>`, `3` could be either and is `E0226`; `id < 3` uses the program's own `<` for that identity, not that of `Int`.
- **A value made from one with type parameters** (`Two<Int>`) is a value whose fields are simple, so it may be an identity.
- **The rules hold from outside too**: a command's argument for an `Identity<Order>` is checked by the type it holds.
- **A store gives plain `Int`s only** (Niklas was not sure about stores that promise which numbers they give): `ensures` on operations
  is noted for later in PLAN.md.

## The word `generated` is gone (decided 2026-12-27)

`generated identity number: Int` was Claude's word, asked about twice in December, never answered and built anyway. Niklas, when he saw it: "It is
not syntax I want", "If the store accepts an unidentified and returns something with identity then no new syntax is needed". SPEC §7.34.

- **The aggregate says what its identity is, not where it comes from.** A constructor that returns `Unidentified<Order>` leaves it out, for any
  aggregate and any type of identity.
- **"It is up to the store what it allows"**: `FileDb` and `MemoryDb` give an `Int`. Niklas wants a store's own signature to say it. `Aggregate<Int>` was shown to
  him: "Not sure". Until that is settled the compiler knows it of the two stores, as one fact in one place (`Library::store_gives`), and what they
  cannot give is an error at the `insert`.
- **Standing rule from this** (Niklas: "you made too specific decisions again to solve problems", "Be really careful about simplifying things like this", "Even when you tell
  me it is hard to see due to all the text"): a new word, a special case or something the compiler knows by name is shown to him before it is
  built, as a message of its own with one small example.

## A command's arguments are read as a store's values are (decided 2026-12-25, built 2026-12-27)

A command could be started with an `Int`, a `String` or a `Bool` only, though `FileDb` had long read dates, decimals and instants from
outside and checked them. Niklas: "queue it". SPEC §7.26.4, §7.26.6.

- **What can be typed is what is one word.** Asked how a value with several fields should be typed (as in Entia or as JSON), Niklas: "lets skip that support
  for now, the program level command don't need to support it for now". So choices, lists and options wait too: an `Option<String>` of the word
  `none` could be either.
- **One reader and one check**: an argument goes through the code that reads and checks what a store gives, in the module and in Lean. So a
  broken rule is reported with the type whose rule it is (`OrderNo`), as from a store; it was the parameter's type (`Identity<Order>`).
- **Any type may be a parameter of any command.** Whether a command could have a `Question` as a parameter used to depend on whether another command
  called it (`E0900` if not), so taking a call away broke the declaration. Now starting it from the terminal is what is refused.

## Dates and decimals in texts (decided 2026-12-25, built 2026-12-27)

`"Total: {price}, due {day}"` was `E0226` for a `Decimal`, a `Date` and an `Instant`. Niklas: "queue it, but we need to revisit it later together with
formatting". SPEC §7.30.

- **What goes into a text is what is one word**: the types a command takes from the terminal, by one rule in the compiler (`is_one_word`) and one in Lean
  (`oneWord`), written as a store keeps them. A state or a choice is still refused (Niklas, the same day).
- **A text tells equal numbers apart.** `12.50 = 12.5` is true and their texts differ, so "the same call gives the same result" does not hold of
  numbers that are only equal. In the proofs a `Decimal` stays its number, and what must be the same, not equal, also has the same digits after the point (SPEC §7.30.5).
  Keeping one form of each number (`12.5` for `12.50`) would have avoided it, and would have taken `99.50` out of what is saved and shown.
- **What a lambda read is compared by its digits** (SPEC §7.50.8; Claude): "equal functions give the same results" was promised already, and
  without it `of(12.5) = of(12.50)` would be true of two functions that write different texts. The other way, `=` on functions that says nothing of their results,
  gives up a promise that programs use. Values, lists and choices are compared by number as before.
- **An enumeration refines any type that is one word** (`Decimal`, `Date`, `Instant` and `Bool` too, SPEC §7.53.1), so its cases follow the same rule. A case is a number, not its
  digits: `0.5` is the case `low := 0.50`, and a text shows it as it was written.
- **An identity is no base of a refinement or an enumeration** (`value DayId refines Identity<Day>` is `E0260`, SPEC §7.23.1; nor is an `Unidentified` or a `Deleted`; Claude): its rules are
  written on the type it holds (§7.35.1). It was accepted, and the first literal for it crashed the check.

## What a list holds follows from what made it (decided and built from 2026-12-27)

A `where` of an order's lines lost its total, and a list turned round its sum: each way to make a list needed something of its own in the prover.
Niklas agreed 2026-12-27 to build the general rule instead of one list case at a time, with nothing new to write. SPEC §7.46.12, §7.46.2.

- **A sum over a list is a sum over what made it.** That one rule gives "the same items", "some of them" and "the same and one more"
  (Niklas's "unchanged" and "subset"), for every loop that appends, not for named functions. There is no word for them in the language and no such notion
  in the prover either: they are what comes out.
- **How often, not whether.** Niklas: take inspiration from Liquid Haskell and SPARK. Liquid Haskell describes a list by the set of its items, SPARK
  by how many times each occurs. A set cannot carry a sum, so it is the second (Claude); the count of one item is a sum like any other, and no fact
  "for all items" is stated.
- **A sum is at most another where each of its terms is**: one fact in place of the two on signs. "Some of a list of positive numbers
  never add up to more than all of them" is an instance of it.
- **A proof reads these facts only when it fails without them**, those that compare the sums before the others: given to every proof,
  two commands took 60 seconds and not 3 in the trial.
- **A round appends a part of the list, not an item** (Claude, 2026-12-28; SPEC §7.46.13): how many items, and which one at each spot. "At most one item" is the
  case of a part of 0 or 1, so there is one rule for a `where`, two appends in a round and a list of lists made one, and nothing was added for lists in lists.
- **`=` on two lists is read as what it means** (Claude, 2026-12-28; SPEC §7.46.14): as many items, equal at each position. Before, the proofs had it as an unknown
  answer, the same for the same two lists. That two loops made the same list then needs one rule: the same places (a round, a spot in it, and so on) hold an item in both.
  It replaces a rule for each pair of ways to make a list; `reversed`, `where` and rows in rows are instances. The old way stays only for a list in items of its own type,
  which would never end.
- **Where lists are compared, a proof is looked for before an example** (Claude, 2026-12-28): looking for an example among lists of any length took most of
  the time of a refused promise and has no end of its own. Now only short lists are tried, and a proof that failed is not
  tried again. The examples that are lost by it are found by running (below).
- **What a loop's own `invariants` say is known after the loop**, however the loop is read (Claude, 2026-12-28). One that cannot be proved is reported where it
  is, and what follows from it is not reported again.
- **An example is worth a second look.** Where the solver gives up, short lists (at most 3 items) are tried, so that a false promise still gets an example.
- **An example is run before it is shown** (Claude, 2026-12-28, as SPARK and Why3 do; SPEC §7.46.15). The proofs know less of a loop than a run makes, so "does not
  hold" was sometimes said of what is true. Instead of a list of what is known exactly, one rule: the body is read again with the example's values, each loop round by round, and
  only what breaks there is false. The same run gives an example for the `invariants` of a loop, which never had one.
- **A number in an example is one an `Int` or a `Decimal` can be** (Claude, 2026-12-28; SPEC §7.46.15). The solver counts with all numbers, so it "found" a third. Only its
  example is looked at, and another asked for: said of every number from the start, it would make every proof longer.
- **What reads made lists gets a third of the steps** (Claude, 2026-12-28, measured): the proofs found in about 2,000 programs took less, and the rest only made a refusal wait.
- **A solver that was stopped is not asked again** (Claude, 2026-12-28): Z3 crashed on one program when it was (`list-items/a-solver-that-was-stopped`).

## A change is kept by a save (decided 2026-12-25, built 2026-12-28)

`order.confirm()` on a stored order used to change the store too, without a word in the command, and a command that was given an order changed its
caller's store without naming it. Niklas: "explicit saves i think", and 2026-12-28 "try explicit saves". SPEC §7.28.3, §7.52.1.

- **`FileDb.save(order)` is the only way a change is kept**, for every store and wherever the order comes from. An action changes what a name holds and
  nothing else, so it can no longer fail with `NotFound`, and a command changes only the stores it names.
- **`save` replaces, it never adds** (Claude): `NotFound` where the store has none with that identity. So a deletion is not undone, and a new order
  is still given to `insert`. Where the order came from does not matter (a constructor, another store): a rule about that would need the compiler
  to know which store an aggregate belongs to, and it no longer has to.
- **`save` is a statement that gives nothing** (Claude), as `delete` is, and every `save` may fail with `NotFound` in what `entia check` prints, also right after
  the `insert`: the declaration says it, as for `get`.
- **A forgotten `save` is no error, for now.** Niklas: "wait with the rule for now, we discuss it again later". He finds it weird that the compiler would know
  kinds of effects, and a rule "give it to some effect" would be satisfied by logging the order. PLAN "To review with Niklas".
- **Two builds at once, as a trial** (Niklas 2026-12-28: "can some stuff be done in parallel and still avoid too much merge conflicts?"): this one beside
  "Know where a list's items come from", which works in the prover.

## An order loaded twice is one order (decided and built from 2026-12-28)

Two `get`s of one order gave two copies, and the later `save` replaced the change of the earlier one without a word. Niklas 2026-12-28: "loading the same
order twice in one command should resolve to the same instance?" SPEC §7.28.2.

- **One rule: after you change an order, keep using the name you changed it through** (Niklas: "ok, keep the build error", "fine for now i think").
  It does not matter how the other name came about: `let b := a`, a second `get`, an item of a list. The program shows that two names are not one
  order by an ordinary test (`if fromId = toId { fail SameAccount }`).
- **Not chosen:** that both names see every change, as in C# (a line that changes `a` would change what is known of `b`), and that an order can be loaded only
  once in a command (two lines of an order may have the same product).
- **What is loaded again is the order as the run has it**, also where the change is not saved (shown to Niklas). So the store keeps the run's changed
  orders beside its own and gives those; only a `save` moves one over (Claude). The compiled program tells the store of each change, so called commands, `all`
  and a caught failure need nothing of their own.
- **Each store has its own orders** (Claude, after the review of PR 109). An order is of the store that gave it, or the first one a new order was given to. Given to
  a second store it stays where it was, and that store gets a copy as it is at that line. An order that is of both stores was tried first: then what a change reached
  hung on the name and on whether a called command had done the `save`. Whether a store has an order is asked of that store alone.
- **That two names are two orders is proved, not worked out from the text of the program** (Claude; "making the prover smarter wins"). `held.rs` follows where each
  name's order came from. Where two are surely one it reports; where they may be one it asks the prover, at the statement that makes the change, that the
  identities are different (`Near`, `apart.rs`). So any test, promise or invariant that shows it will do, and lists need no rules of their own.
- **At the change, not at the use** (Claude): there the two names hold what they held, in every round of a loop. A test after the change therefore does not count.
- **What a called command changes is read from its body**, with those it calls; nothing is written for it, as for its parameters. A call with the same
  arguments is read once, and after 1000 calls read for one call the build takes it that anything may have changed.
- **The proofs use that a store has each identity once.** The compiled program keeps it so, but a file written by hand need not: `all` and `get` therefore
  refuse a type with one identity twice (`BrokenDatabase`), and Lean states it (`all_apart`).

## A state is set by an assignment (decided 2026-12-25 and 2026-12-28, built from 2026-12-28)

A state was changed by a statement of its own, `self.lifecycle: Draft to Confirmed { ... }`, which Niklas had taken "for now to see how it feels" (2026-12-12)
and was not happy with. Shown `self.lifecycle := Confirmed { ... }`: "yes this is what i want something that looks more like an assignment". SPEC §7.12.3.

- **`:=` sets a state as it sets a field**, on every place that has one. The states it may come from are not written in the action: `transitions` in the state's own
  file say it, so they are said once. An action for fewer states than that asks for it in its `requires`.
- **Every field of the new state is written** (Niklas: "i liked the automatic moving of fields between states", then "i am not sure tho, since it is less explicit
  than the rest of the language", then "ok, lets go with write them out"). A forgotten one is a build error that names it. Both ways of
  taking a field along are gone, also the one that made an option of it.
- **A loop does not skip**: `if line.status is Picked { line.status := Shipped }`. The old form left out every line in another state without a word.
- **The state before is proved, as everything a call needs** (Claude): in the action where a test says it, or else at every call. Where no state the dimension
  can be in has a transition to the new one, it is `E0294` in the action itself.
- **The state before is read as it is anywhere**, `self.by`, and `self.lifecycle.by` where the aggregate or another dimension has a field `by` (Claude). Nothing new was needed: the
  braces are worked out before the state is set.
- **Any expression that gives a state may be set** (`self.lifecycle := before`), as after `:=` anywhere (rule 11): a state is a value, so nothing is said about how it was
  come by. `transitions` still decide, from what is known of the state now and of the value; also for the start state in a constructor.
  Inside, it is one change with the state picked by the value, not an `if` per state: a row of `if`s made the proofs of twelve states take a minute (Claude, 2026-12-28).
  A new aggregate is made once in the same way, with the state of each dimension picked on its own, so the ways to start do not multiply.
- **The Lean reference follows a run past a rule it cannot work out** when the run then ends with `Overflow` or `TooDeep` itself, as where a value too large
  is set (Claude, SPEC.md §12.3): only where the run would go on does it say nothing.
- **The name after `:=` is a state of the dimension first** (Claude), also where a value or an entity has that name: the place says what is expected.

## An error points at the part that breaks the rule (decided and built from 2026-12-28)

A mistake in the definition of the SDQ questionnaire was reported at the whole constant, a file of hundreds of lines. Now the error is at the wrong item, and
at both where a rule compares two. SPEC §10.4.

- **The rule is run again, and each value remembers what decided it** (Claude), so what `all`, `allPaired`, `countBy` or one's own function means is read from its body. A
  list of known functions in the compiler was never an option (no compiler magic).
- **Not chosen: taking items away until the rule holds.** It says the wrong thing where positions matter (`allPaired`: without the item between them two others are neighbours).
- **Tests that came out true come before those that came out false.** What a search passed by is all the items; what it stopped at is the one. Only a search that finds nothing
  is explained by what it passed, and then what it looked for is the common part.
- **All the items is the list.** "At least three" or a sum that is too large is not the fault of any one of them.
- **Two items that are alike are both shown**, the later one as the error, since the earlier was right when it was written.
- **A reader of its own beside the compiled run and the prover's `Runs`** (Claude): the compiled run gives a yes or a no, and `Runs` works on terms of the solver. It only places
  an error that is already found, so a fault in it can show the wrong line but never accept or refuse a program.
- **An error with an example is read the same way** (Claude): the example's values are what the body is given, and what the example does not say is not known and decides nothing.
- **What a call needs is the fault of its arguments**, never of the call, however deep the rule is in what is called; a value that a call made and that breaks a rule is the fault of the call.
- **A promise is shown at the `return`**, since the promise is what the writer meant, and what is returned is what breaks it. The promise is listed under it.
- **After an action the fault is the change**, not what was there before nor the `if` that led to it (Claude). So `E0300` moved from the invariant to the action: the invariant is
  what the writer meant, and is listed under the error.
- **`related` is printed as text too**, for every error that has it: the first of two declarations with one name was only in the JSON.

## The same call gives the same (built from 2026-12-28)

The AUDIT app was refused in four places where the proof needed only that a function gives the same for the same values. Looked at in small programs, there were two
causes: the proof had the fact and drowned in others, and one value had two names. SPEC §7.43.5; mechanics chosen by Claude, nothing changes in what is written.

- **One value has one name** wherever it is read. A list made from others is known by what it is made of, so two readings of `sheet.life.answers` are one list. A list of
  which some items are not known, or that one reading of a loop made, keeps a name of its own.
- **Least first.** Every proof is tried with what the calls gave as plain values, and constants not looked into, before anything is said of how they came about. More facts
  never made a false thing true, but they hid the short proof. The last try, of all, says of each call that it is its function on its arguments: given always, that lost other proofs.
- **A call is known by its function and its arguments**, also for every item of a list, where a body that names something of its own has no reading that is good for all items.
- **Ask first whether the arguments are the same** (follow-up the same day: the whole AUDIT app was still refused, though each part of it was accepted alone). An unrelated rule
  (`cutoffsInOrder`) used up the steps of a proof about the questions, and leaving it out or changing its form won it. So for a rule that reads what a repeated call gave, "were the two given
  the same?" is a small proof of its own, tried first; the rule then takes about a hundredth of the budget. Not chosen: a larger budget, which only moves the size of app at which it breaks.
- **The nearest facts first.** What a proof asks on its way is tried with the facts that share a rare name with what is asked, then those near to them, and with everything only after that.
- **A script the solver cannot read is a fault of ours, never "cannot be proved".** Z3 said nothing about 168 of them in 15 test programs; a build for tests now stops at one.
- **What is exact is not remembered for comparing.** A call whose body is one known term is read the same when it is read again; keeping 90,000 of them made a list of 300 items slow.
- **Equal arguments, equal results, everywhere, but last.** Comparing every call with those of its function before it (`if xs = ys { total(xs) = total(ys) }`) made the AUDIT app
  two to four times slower when it was always known. So a body is read once more with it only for what is not proved otherwise, and only for a goal that reads what
  such a call gave. That reading proves nothing about the lists on the way, only says it with its condition: proving it for each pair took minutes where the rule was false.
- **Functions that do the same are one function here**, so a `lambda` written twice is one. It is about proofs only: `=` between two kept functions still asks where they
  were written (SPEC §7.50.8).
- **What a second reading of a call names is what the first named**, one name by one, so what is made of it is one value too.
- **A list that is made empty has the items of what it was** in the prover (none is ever read) and only its count says so. Two places read the items without the count and
  took a loop with `if d { lines := [] }` for one that changes nothing; found by random programs. Whoever adds a reader of made lists must read the count.

## What the rounds of a loop keep is guessed (G21, 2026-12-29)

SPEC §7.46.16; step 2 of the list work (Niklas 2026-12-26: "We are really struggling proving all kinds of stuff for lists it seems").

- **Niklas, 2026-12-28:** hand-written `invariants` and variants on loops "would be ok as long as they follow the expression syntax", "if that helps", and "i don't want to
  have to express it in a proof language". So guessing comes first, and writing is for where nobody can guess. "The items so far" in a written rule is said with "an ordinary function", `marks |> take(i + 1)`
  in `standard`, in a loop over positions; no new syntax (his choice on 2026-12-28, the name as in LINQ on 2026-12-29; not built yet, PLAN "Now and next").
- **As Liquid Haskell does** (Niklas 2026-12-27: "Take inspiration from them too"): many simple guesses, of which those that are not proved are dropped until the rest hold together. Theirs come from a list of
  patterns; ours come from what is asked in the program, read backwards to the end of the loop, so that no name of a function is in the prover and an error can later say what was missing.
- **In two steps:** first guesses from what is asked, then, only for what was dropped, what one round needs of the one before. All at once was several times slower.
- **A guess is tried on small values first** (`crates/entia_check/src/decided/tried.rs`): it is run, not proved, and only throws guesses away. Nothing is ever accepted because of it.
- **Only after a proof failed without guesses**, and only for the loops it reads, so a program that needs none costs what it did.
- **A loop of no rounds has no last round.** What was guessed of the round's number or of the items walked so far was first taken to hold after every loop; with `1 to count(xs) - 1` and an empty list that proved
  something false (found by random programs, `loops/not-what-rounds-keep`). It holds after the loop only where a round ran.
- **A guess about a function is not read inside its own guess**, and a guess has a limit on its size: a long row of `if`s doubles it for each one. One that is long when it is read in full goes before anything is asked, since what
  is taken to hold is in every question (a random program with lists of entities took minutes).

## A value may contain itself (decided 2026-12-25, built from 2026-12-28)

A menu with submenus could be written through a `List`, but a tree with `left: Option<Tree>` was refused: a limit by place. Niklas: "queue it". SPEC §5.3, §7.29.4.

- **Whether a choice takes a value is asked of each choice once** (Claude). A case that takes the value only by holding the same choice again is no answer to which case
  it is. So the check ends, and `3` is a `Positive` in `value Note is Option<Note> or Positive`, with nothing to choose between.
- **It is refused only where none can ever be made** (`E0208`, Claude). What can be made is found from the ends up: a value when all its fields can, a choice when one case can, a `state` when
  what one of its states has can; a `List`, an `Option` and a function always. The way to say it that was there before, "a cycle with no list in it", was about how it is written.
- **Going around what a type is stays refused**, even where an end is there (`value Ping is Pong or Int`, `value Pong is Ping or String`): nothing new is held on the way, so one
  value would be of the type in endlessly many ways. With an `Option` in between it is a part, and fine.
- **The prover holds a part that leads back as a list of one item** (Claude). A list was the one thing that it did not write out to the end, and everything it knows of lists then holds
  of such parts too: one way in place of a second one for trees. What the invariants say of a part is stated where the part is read. Invariants of a type are proved once for each value that
  is made, so they are known at every depth without a proof by induction.
- **What is known of a part is stated where it is read, for every list whose items hold values of the type around them** (Claude, after the review): of a part, an item of the value's
  own list, and an item for every position (`all`), then once also for what the rules of those read. What `=` knows of the parts of two equal values goes the same way. Where a rule reads on
  past that, an example is asked for that ends there, so that it is one that can be made; with none, the rule is not proved (`E0311`) and not called false.
  Runs with one item in each list, and with none, are tried first: where loops go down a tree many deep, that is quick and the solver is not.
  Of lists in a tree that would be equal, at most 1,000 pairs are noted: loops in loops have as many as pairs of rounds.
  A value that holds the same one twice, and that one another twice, has twice as many parts for each level, though little is written: of a copy the checker knows all up to three steps deep (a field or an item of a list), and further in the least deep up to 1,000 parts
  (2026-12-29; it knew all, and compared each with each: ten levels took 20 seconds), and the prover looks at 500 parts to tell two calls apart quickly.
- **Whatever goes through two values side by side stops where a list holds lists of its own type**: comparing them (`=`) did, and saying that the same call gave the same did not, which used
  all memory for two trees; found by random functions over trees. Each level gets short names, as the names and conditions of all those above it made a walk 1,000 levels down take 6 GB. And what is known of two equal lists is taken back with the reading it came from.
- **A value too deep for a run ends it with `TooDeep`** (Claude), an ordinary failed run that saves nothing, since the memory of a run ends somewhere. No depth is promised by a type, but
  10,000 levels work everywhere. The result is written before anything is saved, so a result that is too deep saves nothing either.
- **`db.json` holds 2,000 levels, not 128** (Claude): a fixed number, so that what one run saves every other can read. A program that saves more fails with `TooDeep` when it saves.
  Lean's reference has the same limit and says the same.

## The same items in another order (G24, 2026-12-29)

SPEC §7.46.17; the second piece of step 2 of the list work.

- **"The same items" is said with a weight nobody knows.** Counting each item asks for a value to count, for every item of either list, and the solver finds none of it. A sum of `w(item)` for a function `w` of which nothing
  is known is one number, and the rules for sums that were there already do the rest: what a round appends adds one `w`. What is proved for a `w` that is not known is so for each.
- **After the loop the list is the other one through two functions that undo each other** (where each item went, where it came from). So sums, counts, `all`, `any` and `where` read it with the rules for lists made of other lists; no
  promise in `standard` and no name of a function is needed.
- **Tried first and alone**, before what is asked is guessed: it needs nearly nothing of the others, and with them the steps ran out before it was proved.
- **Compared place by place it is nothing known** (`rounds.rs`): two lists of the same items are not equal. Every reader of made lists has to look at `any_order`.
- **What is promised of a list is tried on every list between it and the one that is walked**, not on lists that are known to have the same items: which list is made of which is read from the calls, so it works for `where` and `select`
  too, and a wrong guess (the highest of what `where` leaves is not that of all) is dropped when it is run on small values. Only where the rounds change something of what is promised: else a round that ends the loop says it already, and one
  fact more lost a proof. And only where nothing else that is guessed says what is promised: false ones that no small run shows wrong used up the steps that the right one needed.
- **The list after a loop is the other one where the loop is reached**; that it is reached is not said in the list again (`(ite (not up) ...)`): a list made of that list was then not seen to be made of the first one.
- **A list that a loop gives an item more gets the item, not a copy of itself**, when known values are read round by round. Every place that held on to the list for later (an `if` that is decided already, what an `if` may have to settle) made a
  copy in every round.

## What plainly has no proof is not looked for (G25, 2026-12-29)

SPEC §7.46.18; asked for by Niklas on his questionnaire app ("it took a really long time to prove some things, also the state check took forever even in this tiny application").

- **The time went to proofs that do not exist.** One that does is mostly found in few steps; a budget is only spent in full where there is none. So speed comes from seeing that early, not from a faster solver.
- **Unsure is always "look as before".** That a need is open, and that rules can be kept, is said only from an example that holds whatever the rest is (tests that read something else are taken for the worst).
  So a mistake there can lose a proof, never accept something false, and Lean has nothing to state.
- **A fact is about what its rule reads, not about what it was worked out from.** A rule on the answers names the lists of a constant; the state is in none of them, and the need of `cancel` hangs on the state alone.
- **"Every position" is written out where the positions are few**, in one place (`positions.rs`), before the facts about texts are taken away: the solver finds a model in few steps then. It writes each
  position in what it says, so there are limits on how much (at three items for each list some scripts were over 1 MB; two are enough).
- **Another example may be shown than before**, and an error may point at another of the parts that break a rule together. Nothing else that is reported changed, in 1,244 cases.

## What a value is not is written `is not` (G26, 2026-12-29)

SPEC §7.61.1; asked for by Niklas ("Yes queue it").

- **One form**: `x is not y` in place of `not (x is y)`, which is an error (`E0104`) that says how to write it. It has a code of its own and is no syntax error, so the grammar of SPEC §3 stays the
  plain one: `not` before one test is refused for what it means. It is read as the form it should have, so nothing else is reported because of it.
- **`is not A or B` is neither** (Niklas 2026-12-29): the exact opposite of `is A or B`, with the same names after it.
- **No operator**: `is` is none and is not imported, so `is not` is not the `not` of `standard` either.
- **No `is not` in a `when`**: it would be an `else`, and a new case is to be seen at every `when` (SPEC §7.61.2).
- **Inside, one test with a flag** in the syntax (`ValueExprKind::Is`), and the opposite of a test from there on, so what is known, the proofs and Lean needed nothing new.

## The order of rules never matters (G27, 2026-12-29)

SPEC §7.19.9; decided by Niklas ("i think order should not matter", then "Yes" to `big: n is not none implies n > 3` in place of `big: n > 3` below `there`).

- **No rule reads what another one says**, rather than each reading all the others: two rules could then each rest on the other, and neither would have a meaning of its own. It also makes a rule true or false whatever the others are,
  which is what a check of data from outside needs: that check works out every rule, and one that counted on another crashed where that one was broken.
- **Together they are known in the body**, and what they say together may hang on several of them. So they are told until nothing new is learned, and a side of a test that is known not to be so is left out; else a rule
  that had to be written with `implies` would tell the body less than it did.
- **What a rule itself asks of the caller stays with that rule** (`self.lines[key]` in a rule of an action): the caller proves it, whatever the other rules say. Within the rule it is known.
- **What is inside a value comes before its own rules** (found in review; on main it crashed): in data from outside a rule is worked out only when all that its value has inside is sound, since what the rule needs is proved for such
  values. One rule for refinements, values, entities and aggregates, in place of asking which rules lean on what. The price: a rule of an order shows as broken only after what is broken inside the order is mended.
- **The message says what to write**, with the place as it is written (`self.life is Sent implies ...`); in a body the same message shows an `if`.

## Only some of the items, and lists walked in another way (G28, 2026-12-29)

SPEC §7.46.19; the third piece of step 2 of the list work.

- **"Some of the items, each once" is the same question as "the same items"** (G24), with a weight that is never below 0 and "at most as much" in place of "as much". It is only guessed where all the items are not
  proved, and never where the rounds are read exactly: that says which items they are, and a list of which only that it has some took the place of it at first and lost proofs.
- **Any place that is worked out from the number of the round is a way to walk a list**, not a list of ways (from the end, every second one). The items so far are said to be those at the places of the rounds.
- **What is said of `n - 1 - i` is said of the place itself** (`turned.rs`), in every reading of `all`, `any`, a search and a loop that returns. Not in a sum: that is compared place by place already (V3), and said the other way round it lost a proof. The solver finds what is known of an item by the term that reads it,
  and a place with something worked out in it is no such term: two loops in each other from the end were proved or not depending on the names in the program, until the last of those readings said it so.
- **Which list is made of which says only what to guess**, so it is read without regard to the order of the lines: every value a name is given, and every list that a loop walks as it gives it. A list that the rounds
  around still make is left out of that: what is asked of it there is about more than they have read.
- **A call is known again where the conditions hold under which it was read**, not only where there were none. Before, a sorted list in an `if` was read anew for each guess, each time with an order of its own, and the
  proof that these are one used up the steps.

## A constant holds values and functions only (G29, 2026-12-29)

SPEC §7.42.2; decided by Niklas ("not sure if we should allow non-value constants tbh", then "yes").

- **Why**: `constant firstOrder := Order.create(1)` was not one order but a new one at each use, and no action could be called on it. An aggregate has an identity and changes; a constant has and does neither.
- **By type, and by value for functions**: the type of a constant says what is in it, but for a function: `nextAfter(Order.create(1))` is a `function(Int): Int` that keeps an order. That is seen when the
  constant is worked out, whose value then has an order in it. A type for each function that says what it keeps would be a new thing to read for a case that hardly comes up.
- **`none` and `[]` of such a type are refused too**, by the type alone: nothing useful is lost, and one rule is enough.
- **The codes that were there**: `E0298` for an aggregate and `E0232` for an entity where none may stand; no `fix` to `Identity<Order>`, which would not fit the value.
- **Every constant is a literal now**, so the way for one that stayed a body, run at each use, is gone from the compiler and from what `--certify` gives Lean. The prover never knew of it.
- **Found on the way**: an option that holds `none` became `none` in a constant (`Option<Option<Int>>`), as the JSON that a run gives writes both as `null`. A run whose value is read back writes the inner one in a list.

## Counts by key add up, and what a loop gives is known for every item (G30, 2026-12-29)

SPEC §7.46.20; the fourth piece of step 2 of the list work.

- **Two rules about sums, none about `countBy`**: a sum in a sum either way round, and "only the first of several rounds adds something". Its total, its total by key, and a table added up by rows or by columns all
  follow from these.
- **A sum in a sum is read from the function that it is worked out with**, not from the sums that were compared before: those are written as they were first read, and a list that got one more item was not found among them.
- **What is asked inside a `lambda` takes the one path of what is asked of a call** (`asked_of_calls`), with a name of its own for the item. What was missing was only the asking: loops of a call there were read for every item already.
- **Which of several things it is, is guessed by each `Bool` that the rounds change**, and by nothing else: a test on a number would be as many guesses as there are numbers. Of numbers it is guessed that they changed in every round but those that set such a `Bool`, up to three of them: that says it for any `or`, `implies` or `>=`, so no pairs of tests are tried for the rest.
- **The rules of the values that a body makes or is given are among what its proof reads**: they were not, so what the rule of a value asked of a function was not guessed.
- **Two that may be `none` are equal where neither is there or both hold the same**: each of the two cases says of one what it says of the other, which "only the first of several rounds" needs. As it was written before (`a = b`, and if `a` then the same) it says nothing of one of them alone.
- **Found on the way, on main too: a false promise about `Decimal`s was proved.** What a sum is told besides its round was declared a whole number, and the solver turns `2.5` into `2` there without a word. A sum is now told numbers of their own sort (`Prefix::args`), and a truth value as 1 or 0; what the names of a script are is noted where they are declared (`Sums::declared`). The same cause made a script that the solver cannot read where the key of `countBy` is a `Bool`.

## Loops in loops are read once (G31, 2026-12-29)

SPEC §7.46.21; the fifth piece of step 2 of the list work.

- **The time went into reading, not into proofs**: for each name that a loop changes the body was read again, to see what a round leaves there. A loop in the body is read by the same path, so the times multiplied. Now
  one reading answers for all names (`written`, `added`), and a name whose new value is not made from the old one is not asked for a sum (`may_add`).
- **Guesses in guesses**: a guess was read without the guesses of its own function, but with those of the functions it calls, and of those they call. A random program with six loops took over a minute to refuse for it.
  Now a guess is read without any. No saved program was lost by it.
- **Lists the same**: those that a round does not append to are left out together (`picked`), where each list was read by itself as soon as one was no such list.
- **Knowing more made an example cost more**: with numbers known of loops in loops, a run on an example that is too long for its rounds read each of the loops left over again and again. It is given up now (`NOT_RUN`).
- **A question that found no proof is remembered** (`Lemmas::asked`), and only that: a found proof says its facts by names that may mean something else the next time a body is read.
- **Left for a build of its own**: a list that a function of one's own builds in a loop in a loop. It needs a guess about the first `i` lists of the outer loop together with the first `j` items of the inner, which is not a matter of time.

## `take`, and the rule that is missing (G32, 2026-12-29)

SPEC §7.46.22; the sixth and last piece of step 2 of the list work.

- **`take` walks positions up to the smaller of the two**, not all items with a test on how many there are: a loop that adds one item in each round is read exactly, and then everything asked of `take` in the trials is proved in half a second.
- **The error says what was guessed and not proved**, found again from the one rule that is not proved (`missing.rs`), so it takes no proof more and changes none. That it would be enough is not claimed.
- **Not said**: a guess that some run shows to be wrong, since writing it would not help anyone.
- **What is said can be put in the loop as it is written** (one test puts every one there). So everything Entia can write is written, by the one writer that the rules named in an `E0310` use too (`expr_text`), and a name that is taken gets a number. Left out
  are only what goes over a list in another way than from its first item on, what only one caller knows, and what only a proof has: there are no words for them at that loop.
- **A number of the items so far is that of the ones before and that of the last one together** (`of_each_part`): guessed of every call that gives a number, not only of `sum`; it is wrong of a highest and then dropped.

## `is` asks a refinement's rules (G33, 2026-12-29)

SPEC §7.61.1; asked for by Niklas ("queue it").

- **One rule**: `e is R` is what the rules of `R` say of `e`, for everything that `R` refines. An enumeration is a refinement, so `text is AuditOption` came with it, and so did a refinement of one of the few
  things that something can be (`found is PositiveInt` for an `Option<Int>`).
- **What a call takes, `is` asks**: `e is R` is allowed where `e` fits an `R` with something to prove, by the one rule for what fits (§7.63), and asks what would have to be proved. So a `Card` is asked whether it is a `BigPay` that refines `Payment`.
- **Never a conversion, never a quiet `false`** (Niklas 2026-12-25, "perfect"): `n is PositiveInt` with a `String` is a build error, since no `String` can be one. For the same reason what is always true is one.
- **The type stays** (Claude's pick): after `text is OrderNo`, `text` is still a `String`, of which it is proved that it fits an `OrderNo`. Had it become one, a value that is known to be of two refinements would need two types,
  and `text = other` would be an error between siblings inside the `if` only.
- **`when` takes no refinement**: it promises that exactly one block fits. Several refinements may fit, or none.
- **A rule that overflows ends the run**, as it does written by hand; `false` would contradict the proofs, which read numbers without a limit.
- **Inside, a function `is R`** for each refinement that is asked about, since the run form has no refinements. So the run, the proofs and Lean have no new form.

## The list functions say what they give (G34, 2026-12-29)

SPEC §7.43.6. Niklas: it "should have been there from the start".

- **A promise adds to the body, it does not replace it** (§7.43.4), so it can cost: what is always known makes programs that are refused slower. Each promise was measured on the questionnaire app and a quarter of
  the test programs that use these functions, and those that cost and helped nothing were left out.
- **The hard loops are proved by hand, once, in `standard`**: with `invariants` in `max` and `orderBy` nothing hangs on guessing, `max` of texts takes 0.3 seconds and not 6.
- **`f(a) < f(b)` is an order whatever `f` does**, so a proof is tried first with what a called function calls in its turn not read where it has a loop (`Reading::Kept`, §7.43.5). A `<` that has such a loop itself is read, and not every real order is proved then: `E0311`, which says what to do.
- **A `<` that is no real order is a build error for `max` and `min`** (Niklas, 2026-12-29). `orderBy` takes it still, as it promises only the count.
- **Reported at the program's `<`**: `standard` is right for every type that has what a shape means, and nobody can change it. One rule for all of `standard` (`at_what_was_given`), with no name in it.

## Proofs follow real programs (2026-12-29)

Niklas: "I am worried that we are spending too much time on the guessing stuff for the rules", and "I don't mind us having to help with the guesses with invariants etc in loops". PLAN.md working rule 12. Three queued builds
went to "Noted for later": sorted lists in order, two loops that give the same, more about loops in loops.

## `areUnique` (G35, 2026-12-30)

SPEC §7.41.5. Niklas, of `countBy(...) |> all(lambda counted => counted.count = 1)`: "maybe some kind of areUnique/isUnique (x => x.key) function to avoid all of that?".

- **Turned down before by its name**: of `allDifferent` (2026-12-15, "too specific") he says "it was probably the name which put me off". All five uses of `countBy` in his app were "each one once".
- **`areUnique`, not `isUnique`**: it is about all the items of the list.
- **Written with `count` inside `all`, not with `countBy`**: both were tried on the questionnaire app, 7.9 seconds against 12. What a count inside `all` is, is read exactly (§7.46.6); `countBy` first builds a list.
- **Both stay**: `areUnique` for "each one once", `countBy` for the counts.

## Closing the gap between language and prover (decided 2026-12-30 and 2027-01-02)

PLAN.md "Next" has the twenty steps. Niklas: "as soon as i write some new code the prover cannot handle it", "i expected every new language thing to be understood by the prover as it was built", "closing the gap and not widening it is critical".

- **What the trials said**: main proves most ordinary code. What is refused has few causes: "as many pass as there are", unique keys with a loop or inside a list, less being known inside a lambda, and one proof, that the loop of a command matches that of a function, which is hard for every prover (Dafny needed three loop rules and four lemmas).
- **Lists the way Dafny has them, not Z3's own**: a fixed set of facts about lists proved 24 of 24 questions in about 20 ms, the same in every run; Z3's built-in sequences 19 to 22, and some answers changed from run to run. Tried outside the compiler only, so it goes in behind a switch and is measured first.
- **A call is proved from promises only** (Niklas: "it does not look at the body it looks at the implicit created ensures"). One `return` is its own promise; without that rule 42 more test programs would be refused.
- **Six list functions become `intrinsic`** (Niklas, 2027-01-02): `all`, `any`, `contains`, `count` with a test, `sum`, `take`. Promises are written with them, so they cannot have one. Claude had proposed to keep their bodies and have the prover know them anyway; he turned that down.
- **No name outside `intrinsic`** (Niklas: "For now intr I don't want name magic outside intri"): then the declaration itself says what the compiler knows. Working rule 13.
- **Loop rules**: he would rather write rules than have the build guess, and they have to be easy to read. The one proposal (step 15) speaks of the whole list and never of a position.
- **`assume` only in the strict form**, so that it never hides what could be proved or is false.

## How much is proved is counted (2027-01-02)

`count/`, asked for by Niklas ("i'd rather see many small steps in the plan so we see steady progress").

- **Not conformance cases**: those say what Entia means and must pass. The count has programs that are right and refused, and a pull request should show that number move.
- **What is not proved is written down by name** (`count/record.txt`), so a pull request's diff shows what it gained and lost, and the check on GitHub fails when the record is not what the compiler does. The record holds the totals too, so a program that is taken away shows. Of the programs that claim what is false it holds the number; one that is proved fails the check.
- **Each program once**: the sets of the trials had some programs twice.
- **The questionnaire app stays outside**: Niklas keeps it out of git. The same tool counts its rewrites from a folder.

## As many pass as there are (G36, 2027-01-02)

Step 2 of the plan to close the gap (SPEC §7.46.23).

- **One fact about sums, none about `all`, `count` or `where`.** They are loops in `standard` and no name is known that is not `intrinsic`; the fact is of what one round adds. It takes the place of "a sum is at most another where each
  term is", which is its first half, so there is still one way to compare sums.
- **Only on a second try**, as that was: a proof that does not need it reads nothing more.
- **What is known is read as what is to be proved is.** Before, only the comparisons in the goal were turned into one sum against 0. "As many pass as there are" stands among what is known.

## What the items of a list keep (G37, 2027-01-02)

Step 3 of the plan to close the gap (SPEC §7.46.24).

- **The gap was not about equal keys.** `texts |> select(...) = options |> select(...)` was proved of a value by itself. Said of every item of a list, `select` was read by its arguments alone, since a reading "for every position" can state nothing and name nothing, so the
  invariant of a value read out of a list was there and said nothing.
- **One way to say something of every item** (`every_item`): first as before, and where that took a call by its arguments alone or a name, as a round of a loop over the items, where a name is a function of the position. What rules say of changed items had this already for names;
  invariants of items, entities in an aggregate and values that contain themselves had not. All four go through it now.
- **What calls give is read only when a proof is not soon found without.** Read at once, it lost one of the questionnaire app's 50 rewrites (option keys once with `countBy`, in the proof of `answer`), and took 50 seconds to say so. Taking it out of the script alone did not help, as the sums it
  brings stay; so the body is read again. Trying everything without it first took the app with `select` on both sides 30 seconds; leaving a proof that is not soon found takes 11 (9 as it is today).
- No name of a function is known for it, and `allPaired` stays: it says something other than "equal" of two lists too.

## A lambda knows what is known around it (G38, 2027-01-02)

Step 4 of the plan to close the gap (SPEC §7.46.25).

- **The gap was larger than the count showed.** The count had four such programs. Of 54 ordinary ones written for this step main proved 2: every lambda that needs anything was proved for anything of its types. They are in the count now (`count/lambdas.txt`).
- **Asked where it is called, not said beforehand.** The body that the lambda is written in is read as always; where it gives or keeps one that is not right for everything, the function it is given to is read, and where that calls the lambda, what the lambda needs is asked of that call.
  The other way, to work out for each list function what it gives its lambda and state it, needs the names of those functions or a promise nobody has written.
- **First for anything, but only briefly**: most lambdas need nothing of what is around them, and that is proved in few steps. What is not is asked where the lambda is written before a long proof for anything is looked for: most often there is none, and looking for it took 11 of the 26 seconds of the questionnaire app with one `select` more. After that long proof, a body is proved again only where it goes by a lambda of which more is proved now, so a wrong program is refused as soon as before.
  The long way is still taken where the lambda is not proved where it is written, so nothing is lost.
- **"Anything of its types" is known only of the call it stands for.** There may be no such value (`Torn`, whose rules contradict each other), and then everything would follow from it in the whole body. It is a fact under a condition of its own, which nothing else knows.
- **Kept means anything.** A lambda in a field, a list or a `let` must be right for every argument of its type, also where the build could see each call. What it reads around it does not change, so what is known of it there may be used. That is the line between this and a false promise.
- **Silence is an error.** The review found that the rules of a function that is given a lambda were read without asking the lambda, and that a constant was not asked once it was worked out. So every place in the function that calls the lambda, gives it on or keeps it has to have asked; where one has not, the lambda has to be right for anything. Constants are proved for this as they are written.
- **Read from the body, in one place** (`Unit::read_calls_of`). Niklas's rule for step 7 is that a call is proved only from promises, never from the body. Both ways to keep that rule stay possible: the build works out "what it calls this with" as a promise of each function, or one writes it. It is his to decide (PLAN, step 7).

## Unique keys, however they are said (G39, 2027-01-02)

Step 5 of the plan to close the gap (SPEC §7.46.26).

- **Not a rule about keys.** "At most one counts" and "no two different rounds count" are the same fact about a count, whatever it counts. The build names the first round and the second as functions of what the count is told (the key), so that two items with one key name the same two rounds. Named by the position that asks, as before, each round named would ask again, without end.
- **A round knows what the rounds before it left** where the whole loop's result is known: the same reading, with the round before as the last. That makes the `seen` loop exact, and every chain of `var`s that read each other one way. Two that read each other both ways stay with `invariants`.
- **The narrow form went.** The facts about two rounds for one position, and the first round for the counts that the new rule covers, are gone; the first round alone stays for a count whose range reads a position that the count is not told.
- **Wrong programs must stay quick.** An example is looked for without the new facts, as they follow from the rest and only make it harder to find.
- **Loops in loops are read again** for each loop around them that asks what came before. That is counted, and given up at a fixed number, where the loop is read as before. Eight loops in each other were lost until then.

## Databases and queries (talked through 2026-12-30, nothing queued)

Decided by Niklas:

- RavenDB first, "but i don't want to get locked in"; SQL Server and Postgres later. This replaces "RavenDB only".
- Not LINQ: "everything cannot be translated i don't want that". Everything one can write in a query works.
- No query language of its own: "have Something<Entity> and build functions on that". No common `Query<T>`: `SqlQuery` with `SqlServerQuery` and `PostgresQuery`, and `RavenQuery` by itself.
- No layer over all databases ("the OR abstractions in general are pretty crappy"). A command may be tied to its database, and does queries too. `SqlServerDb` and `PostgresDb` are kinds of a common `SqlDb`.
- `query` is the companion of `command` that only reads.

Leaning (Claude's proposals, no objection):

- Not locked in means that aggregates, actions and functions never know the database; each database is a library, with nothing of it in the compiler, and the build lists every use.
- Entia's meaning wins over the database's: `=` on texts, spaces at the end, where `none` sorts.
- An index is an ordinary value (`map`, `groupBy`, `reduce`), and the build proves that `reduce` gives the same in any order.
- An effect brings the part of the host it needs (Niklas: "an effect can include the rust stuff it needs and effects can declare those things"), so the host and the compiler need no list of databases. Needing a Rust compiler to build an app "would suck".

Open: what the lambda of a query's `where` gets, so that one rule works on a row and on a real order; a query after changes that are not saved; indexes that lag.
