# Proving invariants at compile time

Design, 2026-12-08. Status: **proposed**. Niklas asked for it on
2026-12-08: "code written in entia should be proven somehow, for instance
invariants on entities, aggregates should be able to be proven for all
input, similar to how it is done in [Dafny]/Lean etc. and if code breaks an
invariant then it is a compile error". Nothing here is implemented. The
choices marked *Niklas* are his to make; the rest are Claude's proposals
and can be changed. CONTEXT.md "Invariants proved for all inputs" carries
the summary and the decisions; PLAN.md V1 to V5 carry the steps.

## 1. What changes for the person writing Entia

(Written 2026-12-08, before it was built. Since 2026-12-25 the proofs carry invariants
over tags as well; see "Tags and data together".)

Today an `invariant` may only talk about state tags (`fulfillment is
Shipped implies payment is Captured`), and the state checker proves it by
exploring every reachable combination of tags. Data is invisible to it.

With this design an `invariant` may use full expressions over the data of
the aggregate or entity it sits in:

```entia
aggregate Order {
    total: Int
    lines: List<OrderLine>
    lifecycle: OrderLifecycle   // state OrderLifecycle { start Draft {}, Placed {}, Cancelled {} }

    invariants {
        totalMatchesLines: total = sum line in lines: line.price * line.quantity
        placedIsNotEmpty: lifecycle is Placed implies count of lines >= 1
    }
}

entity OrderLine {
    identity lineId: String
    price: Int
    quantity: Int
    status: LineStatus          // state LineStatus { start Open {}, Shipped {} }

    invariants {
        positiveQuantity: quantity > 0
        noNegativePrice: price >= 0
    }
}
```

`entia check` then proves, for every action, that **for all
inputs** and for every state that satisfies the invariants before the
action, the invariants still hold after it (unless the action fails, which
changes nothing). There are exactly three outcomes per action and
invariant:

| Outcome | What the author sees |
| --- | --- |
| **Proved** | nothing; the build passes |
| **Broken**: the solver found inputs that break it | error `E0310` with the concrete inputs, before and after |
| **Can't prove**: the solver gave up within its budget | error `E0311` naming the obligation, the reason, and a suggested hint |

A broken invariant is always a compile error, and so is "can't prove"
(Niklas, 2026-12-08): there is no way to mark an invariant as checked at
run time instead.

Nothing about this reaches the deployed program. Proofs happen in
`entia check` / `entia build`; the `.wasm` carries no proof machinery and
no runtime checks for proved invariants.

One keyword: `rule` (reserved today, used for data rules in the stress
test) is dropped. A data rule is an `invariant` like any other, so there is
one way to write a rule (principle 5).

## 2. How it works: one proof per action, by induction

This is how Dafny, Verus and SPARK work, simplified by Entia's shape.

The compiler proves an **inductive** statement per action `A`:

> For all states `s` and all parameter values `p`: if every invariant holds
> in `s`, `A`'s `when` guard holds in `s`, and running `A(p)` on `s`
> succeeds with state `s'`, then every invariant holds in `s'`.

And per constructor: for all parameters, if it succeeds, the invariants
hold in the state it creates.

Together that proves the invariants hold in every state any sequence of
actions can produce (induction over the sequence), which is "for all
inputs". `delete` needs nothing. Commands need nothing: they only call
actions, and actions are atomic. An action that another one calls is proved
on its own like any other; at the call its body is read on the aggregate as it
is there, and every invariant is proved again right after it (SPEC §7.13.5),
since it need not hold before the call.

### Why Entia's VCs are easy

The statement above is turned into one logic formula, the
*verification condition* (VC), and handed to an SMT solver, which either
proves it valid or returns a counterexample. In Dafny the hard part is
loops: every `while` needs a loop invariant written by the author. Entia has
no `while` and no recursion (decided in E5). Its only loop is `for each`
over an owned list, and a `for each` body cannot edit the aggregate
(`E0235`) and so cannot depend on other elements. So a `for each` is a
**map**: element `i` after = body applied to element `i` before. That is a
quantified formula, not a loop, and needs no loop invariant. The author
never writes one.

### Building the VC

The VC is built from Core (v3 statement trees plus the expression
language from G6) by symbolic execution of the body, a weakest-precondition
pass:

| Core statement | In the formula |
| --- | --- |
| `requires` rules, invariants before | assumptions |
| field edit `self.f := e` | `f' = e` (e reads the aggregate as the lines above left it, as everywhere in a body) |
| state move `self.d: A to B { x := e }` | `d = A` on the path, `d' = B`, carried fields per §7.12.3 |
| `if c { ... } else { ... }` | both branches, with `c` / `not c` as path conditions |
| `self.lines.append(x)` | `lines' = lines ++ [x]` |
| `self.lines[k].drop()` | `lines'` = `lines` without the element whose identity is `k` |
| `self.lines[k].f := e` | element with key `k` changed, every other element unchanged; that the key is there is an obligation of its own (SPEC §7.15.1) |
| `for each x in self.lines { body }` | `length lines' = length lines` and for every `i`, `lines'[i] = body(lines[i])`; elements in other states are unchanged (the move filters) |
| call to another action | its body, run on the aggregate as it is at the call; then each invariant is an obligation there, and known after it |
| integer overflow | a failure (the semantics contract makes it a checked error), so the success path carries the in-range facts and the proof can use mathematical integers |

Every invariant of the aggregate and of every entity kind it owns is
assumed before and must be shown after. Unchanged fields and elements are framed
automatically: a by-key edit proves the entity invariant for the touched
element only, because the formula says all other elements are equal.

### Types in the solver

| Entia | SMT-LIB theory |
| --- | --- |
| `Int` | integers (`Int`), overflow handled as above |
| `Decimal`, money amounts | rationals (`Real`) with the fixed scale as a constraint; rounding as a defined function |
| `Bool` | `Bool` |
| `String`, `Instant`, `Date` | equality only, unless an invariant uses length or order (then strings / integers) |
| state dimension | an enumeration datatype; a state's fields are fields of its case |
| `value` | a record datatype; its invariants hold for every value of the type (section 2, "Values") |
| `Option<T>` | datatype `none | some(T)`; `x is set`, `x else d` |
| `List<E>` of entities | sequence of records; `key` uniqueness is an invariant the compiler adds |
| `xs |> all(lambda x => P)` / `any` | bounded quantifier over indexes, with generated triggers |
| `sum x in xs: e`, `count of xs` | a function per distinct body, defined by its value on `[]` and on `xs ++ [x]` |

Authors never see or write SMT, triggers, or the encoding.

### Tags and data together

Changed 2026-12-25 (Niklas: the build trusts only the invariants that are
written; SPEC §7.8, §7.44.3). Every invariant, over tags, data or both, goes to
the solver, and each is shown preserved while assuming all of them, which is
the usual sound mutual induction. Tags are enumeration values there. What was
planned first, and was so from V1b until then, is that the state checker proved
the invariants over tags and that its reachable combinations were a fact for the
solver. That was sound for what the program makes and not for what a store
gives: an aggregate in a combination no run reaches was assumed not to be there,
and nothing checked that when it was loaded.

- An invariant over tags now has to be inductive, as one over data. Where it is
  not, the missing one is searched for and named (SPEC §7.47.2).
- The state checker still explores the reachable combinations, for the warnings
  (`W0301`, `W0302`) and for runs to try when a rule over tags is not proved; the solver
  replays one before it is shown. Nothing depends on it, so it may give up, and it has no twin in
  Lean (CONTEXT "The state checker follows what is asked").

### Values, functions and outside input

Values carry their own invariants and are always valid (CONTEXT "Values
(decided 2026-12-08)"). For the proofs that means:

- Wherever a value appears (a parameter, a field, an element of a list),
  its invariants are **assumed**. Nobody re-checks `amount >= 0` on a
  `Money` that was passed in.
- Wherever a value is **built** (a literal `Money { ... }` in an action or
  function, or a copy `price with { amount := x }`), its invariants are
  an obligation, proved like an aggregate invariant: broken is `E0310`,
  can't prove is `E0311`. A copy is proved again in full.
- A function's `requires` is proved at every call (a currency mismatch in
  `add(price, fee)` is a build error), and is assumed inside the function's
  body. A function's result is a value, so its invariants are proved there.
- Outside input (a command's parameters, from a client or another service)
  is the one place the compiler cannot prove anything. There the runtime
  checks each value's invariants once, before the command runs, and rejects
  the command with a built-in failure naming the value and the rule. That
  check is generated, never written by the author.

So a rule on a value type is the way to state "valid from here on": the
check happens once at the edge and every proof after it can rely on it.
A rule that relates a value to the aggregate (`line.unitPrice.currency =
currency`) still belongs in a `requires` rule of the action, and the proof
forces it to be there.

Nested entities follow the per-level rule Niklas picked on 2026-12-04: an
invariant lives at the level that owns the data and reads one level down.
The solver does not need that limit, but keeping it means a data invariant
and a tag invariant obey the same rule, and it keeps each VC small. An
entity invariant becomes, at the owning level, `all x in list: inv(x)`
(the same `Each` construction E6 uses for tags).

## 3. Worked examples

All examples use the `Order` and `OrderLine` above.

### 3.1 Proved without help

```entia
action Order.addLine(line: OrderLine) {
    requires {
        isDraft: self.lifecycle is Draft
        positiveQuantity: line.quantity > 0
        noNegativePrice: line.price >= 0
    }

    self.lines.append(line)
    self.total := self.total + line.price * line.quantity
}
```

`positiveQuantity` and `noNegativePrice` for the new line follow from the
two `requires` rules. For the old lines, they were true before and the
lines are unchanged. `totalMatchesLines` needs `sum (lines ++ [line]) =
sum lines + line.price * line.quantity`. That is a library fact (section
5): the compiler adds it, so the solver proves the action in a few
milliseconds. `price * quantity` is a product of two unknowns, which in
general is undecidable, but here the same product appears on both sides,
so the solver treats it as one term.

### 3.2 Broken: a compile error with a counterexample

Remove the rule `positiveQuantity` and keep only the append:

```text
error[E0310]: Order.addLine can break invariant OrderLine.positiveQuantity
  --> sales/Order.addLine.action.entia:5:5
   |
 5 |     lines.append(line),
   |     ^^^^^^^^^^^^^^^^^^ after this, `quantity > 0` is false for the new line
   |
   = for example (confirmed by running the action):
       before:  lifecycle is Draft, total = 0, lines = []
       input:   line = { lineId := "a", price := 0, quantity := 0, status: Open }
       after:   lines = [{ lineId := "a", quantity := 0, ... }]
   = the invariant is in sales/OrderLine.entity.entia:6:5
   = help: add a rule `positiveQuantity: line.quantity > 0`
```

Every counterexample is **run** through the Rust executor before it is
shown: the before-state and the inputs go in, and the broken invariant
must be false afterwards. If running it does not reproduce the break, the
compiler reports an internal error instead of a wrong counterexample. So a
counterexample is never a solver or encoding mistake.

A real bug that tests rarely catch, rounding:

```entia
action Order.discount(percent: Int) {
    requires {
        isDraft: self.lifecycle is Draft
        validPercent: percent >= 0 and percent <= 100
    }

    for each line in self.lines {
        line.price := line.price * (100 - percent) / 100
    }
    self.total := self.total * (100 - percent) / 100
}
```

```text
error[E0310]: Order.discount can break invariant Order.totalMatchesLines
   = for example (confirmed by running the action):
       before:  total = 2, lines = [{ price := 1, quantity := 1 }, { price := 1, quantity := 1 }]
       input:   percent := 50
       after:   total = 1, but the lines add up to 0 (each price rounds down to 0)
```

### 3.3 Too hard for the solver, and the hint that fixes it

Raise every price by a whole factor:

```entia
action Order.raisePrices(factor: Int) {
    requires {
        isDraft: self.lifecycle is Draft
        atLeastOne: factor >= 1
    }

    for each line in self.lines {
        line.price := line.price * factor
    }
    self.total := self.total * factor
}
```

*Status (2026-12-14, E8, SPEC §7.12.13):* this action builds today with
no hint: the prover takes the common factor out of the sum itself (facts
proved once in Lean, §7.46), so the rest of this section is the original
design and is not built.

This is correct, but a plain solver cannot prove it. To show `total * factor
= sum line in lines': line.price * line.quantity` it needs

```
sum line in lines: (line.price * factor) * line.quantity
    = factor * (sum line in lines: line.price * line.quantity)
```

That needs **induction** over the list (it is true for `[]`, and if it is
true for `xs` it is true for `xs ++ [x]`), and SMT solvers do not do
induction. It also multiplies unknowns (`factor` by a sum), which is
outside the decidable linear fragment. The solver times out or answers
"unknown":

```text
error[E0311]: can't prove that Order.raisePrices keeps Order.totalMatchesLines
   = the solver could not decide it within its budget (not a counterexample)
   = needed: a fact about `sum` over every line; facts about sums over a
     list need induction, which the solver does not do on its own
   = help: state the fact as a lemma proved by induction on `lines`,
     and use it in the action:

       lemma sumTimes(lines: List<OrderLine>, factor: Int) by induction on lines {
           (sum line in lines: line.price * factor * line.quantity)
               = factor * (sum line in lines: line.price * line.quantity),
       }
```

The fix, in two files:

```entia
// sales/sumTimes.entia
/// Multiplying every price by `factor` multiplies the total by `factor`.
lemma sumTimes(lines: List<OrderLine>, factor: Int) by induction on lines {
    (sum line in lines: line.price * factor * line.quantity)
        = factor * (sum line in lines: line.price * line.quantity)
}
```

```entia
// sales/Order.raisePrices.entia
action Order.raisePrices(factor: Int) {
    requires {
        isDraft: self.lifecycle is Draft
        atLeastOne: factor >= 1
    }

    for each line in self.lines {
        line.price := line.price * factor
    }
    self.total := self.total * factor
    using sumTimes(lines, factor)
}
```

What happens:

1. `by induction on lines` makes the compiler prove two small goals with the
   solver: the statement for `[]` (both sides are 0), and the statement for
   `xs ++ [x]` assuming it for `xs` (it is the `sum` definition plus
   distributing `factor` over one addition). Both are easy for the solver.
   The induction rule itself is proved once, in Lean.
2. `using sumTimes(lines, factor)` adds the lemma's statement, with these
   arguments, as a known fact in the action's proof. Like every expression
   in an action, `lines` means the list as it is at that line.
3. With that fact the VC is linear in the unknown sum and proves at once.

The compiler's `help` already contains the lemma text, because this shape
(a `sum` whose body changed by a common factor or term) is recognisable.
For an AI author the loop stays edit, check, fix.

## 4. Hints, when the solver needs help

Three forms, all word-based, no symbols beyond the expression language
(`=` compares, `:=` assigns, `and or not implies`):

- **`fact <expr>`** in an action body: an intermediate step. The solver
  proves it at that point (from what is known before it), then uses it.
  Like Dafny's `assert`. A false `fact` is `E0312` with a counterexample.
- **`lemma name(params) { <expr> }`**, one per file, in a group: a
  statement proved for all values of its parameters. Optional
  `by induction on <list parameter>`. A lemma that can't be proved is
  `E0313`. Lemmas are pure statements; they cannot read an aggregate
  except through their parameters.
- **`using name(args)`** in an action body (or in another lemma): bring a
  lemma in at these arguments.

Deliberately not included: triggers, `decreases` clauses, loop
invariants, ghost state, or proofs written in Lean inside an Entia program.
Each is something Dafny or Verus needs and Entia's restrictions make
unnecessary, or (Lean) would put a proof assistant into the dev tool. If
the hint forms above turn out not to be enough, Lean-proved lemmas are the
next step (section 8, V5).

## 5. The lemma library

Common facts are built in and proved in Lean, so authors only write
lemmas for unusual ones. The compiler adds a library fact to a VC when the
VC mentions the shape it is about:

- `sum` and `count` over `[]`, over `xs ++ [x]`, over `xs` without the
  element with key `k`, and over `xs` with one element changed (the
  difference is the change of that element);
- `sum` over a `for each` map: the sum after equals the sum of the body
  applied before;
- `count` is at least 0; `sum` of non-negative terms is non-negative;
- key uniqueness is preserved by `append` of a key proved to be new (SPEC
  §7.15.1), by `remove`, and by edits that do not touch the key.

Each library fact is a Lean theorem about the Lean semantics of lists;
the solver receives it as an axiom. So adding a library fact never adds
trust.

## 6. The solver and how it ships

- **Z3**, statically linked into `entia.exe` through the `z3` Rust crate
  (its vendored build compiles Z3 from source). MIT licence. Z3 is the
  solver Dafny, Verus and F* use, and it is the strongest at the
  quantifier, datatype and sequence mix that Entia's VCs have.
- It ships inside the one `entia` dev tool (decided 2026-12-03 that the
  tool is dev-only). Nothing to install separately, nothing at deploy time.
  The executable grows; the exact size is measured in V1.
- The Z3 version is pinned. Results are cached by a hash of (VC text, Z3
  version, budget), so an unchanged action is never re-proved, which keeps
  the edit loop fast (principle 3). VCs of different actions run in
  parallel.
- Budgets use Z3's resource limit, not wall-clock time, so "can't prove"
  is the same on every machine and in CI. A run that is close to its
  budget is flagged (`W0310`, proof is fragile) so it is fixed before it
  starts failing on some other change. CI re-proves with several random
  seeds to catch fragile proofs early, as Dafny's tooling does.
- Rejected: calling a separate `z3.exe` over SMT-LIB text (an install
  step and version drift); cvc5 as the main solver (weaker on this mix
  today; see V5 for where it fits).

## 7. How the Lean work fits

Niklas (2026-12-09): Lean stays for everything, not only for the core, so
every step below lands with its Lean theorems in the same milestone.

Lean was not the wrong tool; so far it proves the compiler, not the
programs. This design keeps that division and closes the gap between them:

1. **The VC generator is proved sound in Lean.** Lean gets the same VC
   generator, written over Core with expressions, and a theorem in
   `proofs/Entia/Core/Verify.lean`:

   ```lean
   theorem vc_sound (a : Aggregate) (act : Action) (h : Valid (vc a act)) :
     ∀ s p s', invariants a s → run a act s p = .ok s' → invariants a s'
   ```

   `run` is the existing Lean executor (W1b), so the statement is about
   what the program actually does, not about a separate model. Together with
   the existing checker theorems this gives `reachable_satisfies_invariants`
   for programs whose VCs are valid.
2. **Rust against Lean, as everywhere else.** The Rust VC generator is the
   one in the dev loop. The conformance harness exports Core, runs both
   generators, and compares their SMT-LIB output, as Rust and Lean
   checkers are compared today. For production builds (PLAN 2.8) the Lean
   generator is the one that runs.
3. **Library facts and the induction rule are Lean theorems** (section 5).
4. **What stays trusted** (stated openly, principle 6): Z3's "valid"
   answer (not with `--certify`, point 6), the SMT-LIB encoding of the
   Lean formula type, and the Lean kernel. Counterexamples are not trusted
   at all: they are re-run.
5. **Types and the prover split the work (2026-12-10, PLAN 0.6).** Type
   soundness is proved in `proofs/Entia/Core/Types.lean`
   (`type_soundness`): a well-typed function never gets stuck; it gives a
   value of its type or fails with `Overflow`, `TooDeep` or `Unproved`
   (or `Unchecked`, where a rule of an action cannot be worked out within
   those limits, SPEC.md §12.3).
   `Unproved` is exactly what the prover must rule out: `remainder(a, b)`
   with `b <= 0`, `toInt` of a text that is not a whole number, the value
   of a `none`. So the theorem the VC work adds for functions is "a
   function whose VCs are valid never fails with `Unproved`", and with
   `type_soundness` that leaves only `Overflow` and `TooDeep`.
6. **Z3 out of the trusted base (V5, built 2026-12-13, SPEC.md §7.48):**
   with `--certify`, every formula Z3 proved (or only the assertions of it that
   Z3 needed, a stronger claim) is stated word for word as a
   Lean theorem and Lean proves it itself (`grind`, with hints it proves in
   the same file), the kernel checking each proof. Planned here was cvc5
   producing proofs that Lean reconstructs (Lean-SMT); not done, since it
   ships a second solver and needs Lean-SMT and Mathlib, and Lean
   re-proving gives the same guarantee. A proof Lean does not find is
   `E0314`, so `--certify` is for release builds. **On hold since
   2026-12-27 (Niklas), until the incremental build:** the checks on GitHub
   no longer re-check the suite's proofs, so in daily work Z3 is trusted. The
   Lean proofs of the core and the comparison of the compiler with the Lean
   reference go on as before.
7. **Rules on constants: two runs agree (N6b, 2026-12-19, SPEC.md
   §7.42.6.3).** Since N6 a constant's own rules are checked by the run
   that works it out (compiled code with tests), not proved. With
   `--certify` the Lean reference evaluator (`Entia.Core.Eval`, with the
   tests of `Entia.Core.ConstantRules`) runs each such constant again and
   must reach the same value; its source files are handed to `lean` as
   they are, so no build of `proofs/` is needed. This is a second,
   independent run, not a kernel proof: Lean's interpreter (`#eval`) runs
   it, and the definitions are trusted as spec text. A kernel-checked run
   (`decide`) was not chosen: far too slow for constants with hundreds of
   entries. The interpreter is about a hundred times slower than the
   compiled run, whose fuel budget bounds every constant: at the edge of
   it (3,400 keys counted inside `all`) Lean takes about two minutes.

## 8. Steps

Each is one milestone (PLAN.md working rules), and each ends green with
conformance cases and Lean statements.

- **X1 Expressions in Core** (prerequisite, G6): one small pure expression
  language (arithmetic, comparison, `and or not implies`, field reads,
  Option `is set` / `else`, literals), its Core form and Lean semantics;
  data conditions in `if`; edits with expressions. Needed by everything
  else and by the run path anyway.
- **V1 Data invariants on an aggregate's own fields.** Expressions in
  `invariant`; the VC generator for actions without lists; Z3 linked in;
  the state checker's reachable tags as a fact; counterexamples re-run;
  `E0310`, `E0311`, `W0310`; caching and budgets. Lean: VC generator and
  `vc_sound` stated, and proved for this fragment.
  *Built 2026-12-13 (SPEC §7.44):* the obligations ("steps") are part
  of the run form, in its own expressions, and the prover that proves
  values and functions proves them; Lean makes them again
  (`Verify.createStep`, `Verify.actionStep`) and the audit compares.
  *(Replaced 2026-12-23: there are no steps any more; see the note on one
  body form under V2. What this and V2 say of `create_sound`,
  `action_sound`, `entity_sound` and `entity_rules_sound` is history.)*
  Different from the plan above: the comparison is of the steps, not
  of SMT-LIB text (the translation of a step to formulas stays trusted).
  The reachable set (V1b) is one more fact at the end of a change
  action's `requires`; `action_sound` covers it with the same hypothesis
  as the invariants over states (it holds of every reachable aggregate),
  and the audit checks the listed tuples include every tuple Lean's
  state checker reaches. (Gone 2026-12-25: the proofs assume the written
  invariants and nothing else.)
  `vc_sound` is proved for constructors and change actions
  (`create_sound`, `action_sound`). Constructors with `requires` and
  computed fields are built (D2, SPEC §7.25.1). `W0310` is built (V1c,
  SPEC §7.44.8); the cache waits until proofs are slow (PLAN.md V1c has
  the measurement); re-run of counterexamples moved to V4.
- **V2 Lists and entities.** `xs |> all(lambda x => expr)` / `any`, entity data
  invariants, by-key edits, `append`, `remove`, `for each` as a map,
  nested levels per the E7 rule. `vc_sound` extended.
  *V2a built 2026-12-13 (SPEC §7.45):* an entity's invariant on its own
  data needs no list reasoning at all. Values written into an entity are
  parameters (an entity's field is set from a parameter or a value of
  the action, never from the entity's own data), so one step per change
  action and owned list (at any depth) proves "one entity that keeps its
  invariants before, keeps them after": the entity a member by identity
  names, or any one a `for each` walks (moves are filters there).
  Unchanged entities are framed for free, `append` adds an entity a
  constructor made, `remove` takes one away. Constructors of entities
  got `requires`, proved for a command's literal arguments at build
  time.
  *V2b and V2c built 2026-12-13 (SPEC §7.45.8-9):* no new syntax and
  nothing by name. The prover learned entities (an item of a list of
  entities is an entity that keeps its invariants) and what each change
  of an owned list leaves (`append`, `drop`, by identity, `for each` as
  a map with moves as filters), so `all`/`count`/`any` stay plain Entia
  read through the prover's exact loop reading (Y1). Lean proves the
  aggregate's steps for owned lists sound (`action_sound`). *V2d built
  2026-12-13:* Lean proves entity steps sound (`entity_sound`,
  `proofs/Entia/Core/VerifyEntity*.lean`): every entity of the list after
  the action was kept, came in an argument, or was reached by the action,
  and the step follows a reached one exactly. Left: nested list changes
  and moves into states with fields.
  *2026-12-23 (PLAN step 4):* the per-entity steps are gone. One step per
  action proves the invariants of the aggregate and of every entity at
  any depth over the aggregate the action gives back (`entityGoals`),
  following nested loops, changes by identity at any depth and moves
  with fills. Lean states it as `entity_rules_sound`
  (`proofs/Entia/Core/VerifyEntityRules.lean`), proved with
  `action_sound` for bodies at any depth (no `sorry`). The step and the
  run agree up to what states hold, which no invariant reads.
  `remove` from a list of values is followed too.
  *2026-12-23 (one body form, SPEC §11):* the steps are gone from the run
  form, and with them the second description of an action that
  `create_sound`, `action_sound` and `entity_rules_sound` compared with the
  run. An action, a constructor and a deletion are bodies of the one
  language of functions; the prover reads the body that runs, as it reads a
  function's (`crates/entia_prove/src/steps.rs`). So `vc_sound` is one
  obligation now, for functions and actions alike: that the formulas say
  what a body does. It is **open** (PLAN.md), as it was for functions.
  What a loop leaves is proved (`proofs/Entia/Core/Rounds.lean`,
  `Sums.lean`), `--certify` has Lean prove the formulas, and the random
  programs of `run_differential.rs` and the audit test the whole.
- **V3 Sums, counts and hints.** `sum`, `count`; the lemma library proved
  in Lean; `fact`, `lemma`, `by induction on`, `using`; `E0312`, `E0313`;
  suggested lemmas in `help`.
  *Built 2026-12-13 (SPEC §7.46), without hints:* the prover reads a
  loop that only adds to its `var`s exactly and works the sum out with
  the library facts of section 5, proved in `proofs/Entia/Core/Sums.lean`
  for every commutative ring. The induction a lemma would do is done once
  there: a sum the prover cannot split further is a function `P` whose
  steps are the term (it always exists), so `sumTimes` of section 3.3 is
  "the factor comes out", needing no lemma. Section 4's hints are not
  built: no case needs one yet. The §3.3 action itself cannot be written
  yet (a change of an entity from its own data is `E0900`).
- **V4 Is the counterexample reachable?** An inductive counterexample may
  start from a state no sequence of actions can reach (the invariant is
  true, but not provable one action at a time). The compiler then searches
  for a short real sequence of actions from `new` that reaches the
  bad state. If it finds one, it shows the sequence; if not, the message
  says the start state may be unreachable and suggests the extra invariant
  that would rule it out.
  *Built 2026-12-13 (SPEC §7.47):* the sequence is looked for by reading
  the constructor and the actions one after the other, one formula per
  length that picks the call at each place (every run of up to five
  calls, shortest first), and shown as lines of a command;
  the tests re-run every one a conformance case shows in the Lean
  executor, so a shown run is never trusted (section 7, point 4). The
  extra invariant is found, not guessed: of simple forms, the largest
  set that every constructor makes true and every action keeps (with the
  aggregate's invariants assumed), cut down to the ones the proof uses,
  so adding them makes the program prove once its other invariants are
  proved too.
- **V5 Proofs re-checked by Lean** (built 2026-12-13, SPEC.md §7.48):
  `--certify` has Lean prove every formula the solver proved, so the
  solver leaves the trusted base (section 7, point 6).

## 9. Decisions

- *Niklas, 2026-12-08:* "can't prove" is always a compile error; the fix
  is a hint or a simpler invariant. Rejected: a marker to check an
  invariant at run time instead (an AI author under pressure takes an
  escape hatch whenever it exists, so the guarantee would be gone in
  exactly the hard cases).
- Settled by this design (supersedes the runtime fallback in "Guarantee
  levels and data rules", 2026-11-30, which Niklas called provisional):
  data invariants on an aggregate and its entities are proved at compile
  time for all inputs; a broken one is always an error. Level 2 (rules
  across aggregates in one command, checked at commit) and level 3
  (reconciliation across services) are unchanged.
- Claude's choices (change them if wrong): `rule` dropped in favour of
  `invariant`; Z3 linked in; hint forms `fact`, `lemma`, `by induction on`,
  `using`; per-level reading rule kept for data; counterexamples re-run
  before being shown; error codes `E0310` to `E0313`, `W0310`.
