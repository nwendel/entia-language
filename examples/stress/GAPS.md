# Gap report: order flow stress test

## 2026-12-12: the sketch is now a program

The order flow below was written on 2026-11-30 as a sketch in the Entia we
wanted; it never compiled. On 2026-12-12 it was rewritten in the Entia that
exists, so `entia check` accepts it and every command runs (see
[README.md](README.md)). What the language could not express was cut; this
section says what happened to each gap, and lists the gaps found while
making it run (G23 to G28). The sketch itself is in the history of this
folder (last at commit 9328f8a); the report of 2026-11-30 follows
unchanged, and its file names point at the sketch.

### What happened to each gap

| Id | Now | In the program |
| --- | --- | --- |
| G1 | Open | `Order.billing` and `Payment.status`, and `StockItem.reserved` and the reserved lines, are kept in step only by the flows that call both. Nothing checks it. |
| G2 | Decided (commands all or nothing) and built | `outOfStock` fails before `reserve` and keeps nothing. |
| G3 | Open: an aggregate's invariants are about states only | Rules on numbers are `requires` of actions (`enough: quantity <= available`). `StockItem` keeps `available` and `reserved` instead of `onHand` and `reserved`, so `reserved <= onHand` cannot be broken. A field of a refinement type (`value Count refines Int`) would be proved by the prover in every action, but see G26. |
| G4 | Avoided | `fulfillment` has no `PartiallyShipped`: an order ships whole. |
| G5 | Decided (commands work across groups) and built | The commands in `flows/` call actions of all five groups. |
| G6 | Built for fields and parameters | Actions compute (`reserved := reserved + quantity`) and have rules on data. Still missing: reading a field of an entity, given or in the list (`refund.amount`, `lines[k].item` in `requires`), and appending anything but a parameter. So `requestRefund` and `refundFailed` take the amount again, and nothing checks it against the refund. |
| G7 | Cut | A shipment carries a whole order, not some of its lines. |
| G8 | Choices built (C1), but not as fields; enumerations built (N8) | A choice cannot be a field or state field of an aggregate, nor a command parameter. The carrier and the cancel reason are `String`s; `PaymentMethod` is cut. The carrier would be an enumeration (`enumeration Carrier refines String { postnord := "PostNord" ... }`, SPEC.md §7.53, without the sketch's data on a case), but the flows that prepare a shipment are commands without effects, which cannot give a refinement yet (G26) and take only literals and `let`s as arguments (§7.16). The cancel reason's cases carried data, which an enumeration cannot. |
| G9 | Cut | Prices are `Int` cents in one currency. |
| G10 | Open | No clock, and a command cannot take an `Instant`, so the states hold no times and nothing expires on its own (`Payment.expire` exists, no job calls it). |
| G11 | Cut | No PSP call, job or webhook: commands stand in for the PSP's answers (`authorize`, `decline`, `refundSucceeded`). |
| G12 | As described | Commands run their steps in order; an action reads its aggregate as it was before the action. |
| G13 | Built (2026-12-24) | A command fails with a declared value (`fail OutOfStock { available := mug.available }`), and does not build unless it has tested what `reserve` asks for. |
| G14 | Cut | No order total: the payment's amount is given by the caller. Refunds keep a running `refunded` counter instead of a sum. |
| G15 | Cut | No derived fields; `available` is stored. |
| G16 | Partly | `listStock` reads every `StockItem` with `FileDb.all()`. Other queries are cut. |
| G17 | Deletions built (D1) | `OrderLine.drop` removes a line from a draft. Anonymizing keeps the email, see G23. |
| G18 | Open | `FileDb` holds the whole file while a command runs. |
| G19 | Built (I5), not used | The flows give their numbers as literals. |
| G20 | Built | A constructor sets a field to any expression: `reserved := 0`. |
| G21 | Fine | `entia check` on the program takes well under a second. |
| G22 | Refinements built (X10), `unique` dropped for now | SKUs and emails are plain `String` identities. |

### Found while making it run

- **G23. An identity cannot be erased.** `Customer` is kept by its email,
  so `anonymize` cannot remove it. Personal data as an identity is a trap
  a generated identity (I5) avoids; the program keeps the sketch's choice
  to show it.
- **G24. A command with effects cannot make or read entities.**
  `OrderLine.create(...)` there is `E0900` ("does not make entities yet"),
  and `line.item` on an element of `order.lines` is `E0226`. So the order
  flow cannot be kept in `FileDb`: the flows are commands without effects
  that run in memory, each from the start. Only customers and stock are
  kept in `db.json`.
- **G25. A command cannot look at an aggregate's states.** A dimension is
  `E0224` in `x.field`, so a command cannot decide "release the stock only
  if the order was placed"; each flow knows it.
- **G26. A command without effects cannot give a refinement**
  (`E0900`, "a command cannot prove its rules yet"), and a constructor has
  no `requires`. So aggregate fields that a flow sets stay `Int`, and the
  prover cannot keep stock at zero or above (G3).
- **G27. A function cannot take entities** (`E0232`), so no
  `orderTotal(lines)` (G14).
- **G28. An entity's constructor needs no import.** `OrderLine.create` in
  `flows/` works with only `aggregate Order` imported, and importing
  `entity OrderLine` there is `E0263` (unused). Every other name must be
  imported (SPEC.md §1.5).
- **Fixed on the way:** in a program with commands of both kinds,
  `entia run` could not run a command without effects ("expected 13
  imports, found 0"); the host now links the imports of the others as
  traps that are never called.

## The report of 2026-11-30

Date: 2026-11-30. Input: SPEC v0 (E3, plus E4 private actions as
designed), SPEC §7.14 owned lines and §7.15 failure (decided, E5,
commit 496681a, used as written and not redesigned here),
docs/CONTEXT.md and PLAN.md. The example is in
this folder; see [README.md](README.md) for the syntax it assumes.

### Verdict

Nothing built in E0–E3 has to be thrown away. Aggregates, state dimensions
with carried data, actions as the only mutation path, `new` start states,
private actions and the tag model checker all carried the example without
strain, and they are the parts of the example that read best.

What the example shows is that **the simplification is not in what was
built but in what the guarantees were promised to cover.** The tag model
checker proves facts about one aggregate's state tags. In a realistic order
flow most of the rules people care about are about **numbers** (stock
reserved never exceeds stock on hand, refunds never exceed the capture) or
span **several aggregates** (the stock counter equals the reservations on
order lines; the order's payment state matches the Payment). Neither kind
is reachable by the current proof story, and two decided principles do
not survive contact with them:

1. "Preconditions at the edge, no mid-body business-rule failure"
   (CONTEXT core principles, PLAN 2.4 and 2.7) cannot hold for a command
   that touches several aggregates (G2, G12).
2. CONTEXT says both "only the owning group's commands mutate its
   aggregates" and "other groups call actions through commands". The order
   flow needs one of these to be chosen, and the stricter one turns the
   core flow into eventually consistent event chains (G5).

Three design decisions are needed before commands are specified: the
consistency tiers (G1), the failure guarantee of a command (G2), and the
ownership rule (G5). The data-rule checking design (G3) comes right after
and decides whether the "proven at compile time" promise extends past
tags.

### Severity scale

- **Critical**: threatens a decided principle or the proof story; needs a
  decision before the next kind (commands) is specified.
- **High**: a real application cannot be written without it; design it
  before or with commands.
- **Medium**: needed for a real application; can come later in phase 5.
- **Low**: ergonomics.

### Summary

| Id | Gap | Severity | Threatens |
| --- | --- | --- | --- |
| G1 | Cross-aggregate consistency is outside every proof | Critical | "everything checkable is checked", Lean story |
| G2 | "No mid-body rule failure" does not hold for multi-aggregate commands | Critical | core principle, PLAN 2.4/2.7 |
| G3 | Data rules (numbers) cannot be checked by the tag checker | Critical | "proven over the graph", checker finiteness if done naively |
| G4 | Summary dimensions and data-decided targets give spurious counterexamples | High | usefulness of the model checker |
| G5 | Group ownership rule is contradictory in CONTEXT; strict reading forces events for the core flow | Critical | ownership, atomicity |
| G6 | Expressions in action bodies | High | Core v1, Lean semantics size |
| G7 | References to an owned line from another aggregate | Medium | SPEC 7.14.1 |
| G8 | No union / enum kind | High | — |
| G9 | Money and decimal arithmetic without operator overloading | Medium | "no operator overloading" |
| G10 | Time, durations, deadlines, instance-scheduled jobs | Medium | — |
| G11 | External calls, inbound webhooks, idempotency | High | one-transaction commands |
| G12 | Commands are sequential, action bodies were pasted in (closed 2026-12-23: both are sequential) | High | E4 semantics, G2 |
| G13 | Failures: data can-checks lost, `fail` in `new`, shapes across actions, command failure sets | Medium | SPEC 7.15, CONTEXT can-checks |
| G14 | Sums over owned lines in rules and edits | Medium | SPEC 7.14.4 (E0235) |
| G15 | Derived fields | Medium | — |
| G16 | Queries and aggregates | Medium | known open |
| G17 | Deletion, references, anonymization | Medium | known open |
| G18 | Concurrency on hot aggregates | Medium | — |
| G19 | Generated sequence numbers | Low | — |
| G20 | Literals in `new` and edits | Low | — |
| G21 | State-space size with several dimensions and item counts | Medium | checker budget |
| G22 | Constrained values and `unique` on values | Low | SPEC 5.4 |

---

### Critical

#### G1. Cross-aggregate consistency is outside every proof

**Where:** `inventory/StockItem.aggregate.entia` (comment), `inventory/reservationDrift.query.entia`,
`sales/Order.aggregate.entia` (`payment` dimension), `shipping/Shipment.aggregate.entia`,
`sales/onPaymentEvent.job.entia`.

**What the domain needs.** The rules that matter most in this domain are
relations between aggregates:

- `StockItem.reserved` equals the sum of `quantity` over every order line
  with that SKU in state `Reserved`.
- `Order.payment` (a mirror dimension) agrees with `Payment.status`.
- Every line of a `Shipment` is `Shipped` on its order and points back at
  that shipment.
- An order is `Delivered` only when all its shipments are.

**Why the design can't.** The model checker is per aggregate, over that
aggregate's tags (SPEC §7.4–§7.8). Actions are single-aggregate and atomic.
Commands coordinate several aggregates, but nothing states, let alone
proves, a relation between them. Every relation above is maintained by
hand-written command or handler code, and a forgotten call (see the
`Declined` branch of `sales/onPaymentEvent.job.entia`, which expires the order
but never releases the stock) compiles cleanly.

**Conflict with decided design.** CONTEXT: "Everything checkable is checked
at compile time. Enforcement hierarchy: unrepresentable by types > proven
over the graph > checked at the declared edge." For cross-aggregate rules
none of the three applies today. This is not a bug in E0–E3, but the
promise reads larger than what the design can deliver, and the order flow
is mostly cross-aggregate.

**Direction.** Make the guarantee tiers explicit in CONTEXT and in the
authoring doc, so authors (and AI agents) know which kind of rule they are
writing:

1. **Aggregate invariants and rules** (one aggregate): proved (tags) or
   discharged locally per action (data, G3). Strongest.
2. **Command rules** (several aggregates in one transaction, same group):
   a declared `ensures` on the command, checked at commit at runtime, with
   a typed failure that aborts the transaction. Later, perhaps, proved per
   command by the same local obligations as G3, since a command is a
   finite sequence of action calls.
3. **Cross-group relations** (eventual): declared as a **reconciliation**
   (a query that must return nothing, like `reservationDrift`) that the
   runtime runs and alerts on, plus TLA+ for the protocol (PLAN 5.14).

Separately, reduce the need: prefer **one owner per fact**. The `payment`
mirror dimension on `Order` exists only because the Order cannot see the
Payment's state in its guards. If guards could read a referenced aggregate's
tags *in the command* (not in the action), the mirror would disappear.
Stated design pressure worth recording: put facts that must agree in the
same aggregate, accept bigger aggregates, and let G21 decide where that stops.

#### G2. "No mid-body business-rule failure" does not hold for multi-aggregate commands

**Where:** `sales/placeOrder.command.entia`, `sales/cancelOrder.command.entia`.

**What the domain needs.** Placing an order reserves stock for every line.
Whether line 3 can be reserved is known only after its `StockItem` is
loaded, and (when two lines share a SKU) only after lines 1 and 2 have
been reserved. A failure on line 3 must undo lines 1 and 2.

**Why the design can't.** The principle wants every precondition checked
before the first write. With several aggregates, preconditions depend on
loaded data and on earlier writes in the same command (G12). Evaluating
all of them "at the edge" either needs the command to precompute the
effect of its own writes (it is then a second interpreter of the body) or
is unsound when one aggregate is touched twice.

**Conflict with decided design.** CONTEXT core principles ("Nothing below
[the edge] (no mid-body business-rule failures)"), PLAN 2.4 and the Lean
obligation 2.7 ("no mid-body rule failure").

**Direction.** Replace the principle with the one that is both true and
what users care about: **a command is all-or-nothing**. Every action call
returns a typed Result; `?` aborts the command and discards the
transaction (in RavenDB: no `SaveChanges`). PLAN 2.7 becomes "no partial
write": a command either commits all its action effects or none. That is
easier to prove than the original and survives every example here.
Keep edge preconditions as a **derived** feature for single-action
commands (the client's disabled-button can-checks), not as a language
guarantee.

#### G3. Data rules cannot be checked by the tag checker

**Where:** `inventory/StockItem.aggregate.entia` (`reservedWithinStock`),
`inventory/StockItem.reserve.action.entia`, `inventory/StockItem.adjust.action.entia`,
`payments/Payment.aggregate.entia` (`refundsWithinCapture`),
`payments/Payment.requestRefund.action.entia`.

**What the domain needs.** `0 <= reserved <= onHand`; refunds never exceed
the captured amount; `refunded` equals the sum of succeeded refunds.

**Why the design can't.** SPEC §7.4: field data is not part of the
abstract state. `where` guards are over-approximated as "may be true"
(§7.10), so the checker never sees numbers.

**Conflict with decided design.** The naive fix, putting numbers into the
explored state, breaks **checker finiteness** (state spaces become
infinite) and the Lean proofs that rely on a finite graph. The other
naive fix, checking rules at runtime after each action, reintroduces the
mid-body failure that G2 is about, and in the worst way: as an assertion
the author did not plan for.

**Direction (recommended).** Check data rules **locally, per action, not by
exploration**: for every action and every rule of its aggregate, prove
`rule(pre) and path(pre) implies rule(post)` for every branch path of the
action that does not reach `fail` (SPEC 7.14.6 variants), where `post` is
that path's edits applied to `pre`. This is a Hoare-style obligation per
action. It needs no state graph, so finiteness is untouched, and it is
decidable when rules, guards and edits stay in **linear integer and
decimal arithmetic** over the aggregate's own fields (Presburger arithmetic
and linear real arithmetic are decidable). `StockItem.reserve` is exactly
`reserved <= onHand and q <= onHand - reserved implies reserved + q <= onHand`.

- Discharge: an SMT solver in the dev loop, with the obligation and the
  answer exported as Core; Lean re-checks for `entia build` (Lean's
  `omega` covers linear integer arithmetic; decimals need scaled integers
  or a certificate). New SPEC section, new Lean statement:
  `action_preserves_rules`.
- Outside the fragment (multiplication of two fields, string rules, sums
  over items, G14): the rule is **checked at runtime** after the action
  and failing it is a typed failure of that action. The checker reports
  which rules fell back (a warning, so authors see the boundary).
- Rules that describe **physical facts** (`StockItem.adjust`: someone
  counted fewer items than are reserved) must not be enforced by refusing
  the action, because refusing does not make the goods reappear. The
  domain needs an "oversold" state instead. Worth a line in the authoring
  doc: a rule is something the system controls; a fact recorder must be
  total.

This is the decision that most affects how large Entia's "proven" claim
can be. It is also the natural next step for the Lean work, since it
reuses Core expressions (G6).

#### G5. Group ownership is contradictory; the strict reading makes the core flow event-driven

**Where:** `sales/placeOrder.command.entia`, `sales/cancelOrder.command.entia`,
`shipping/shipOrder.command.entia`, `inventory/onShipmentDispatched.job.entia`,
`sales/onShipmentDispatched.job.entia`.

**What the domain needs.** Placing an order changes `Order` (sales) and
`StockItem` (inventory) together. Shipping changes `Shipment` (shipping),
`Order` lines (sales) and `StockItem` (inventory).

**Why the design can't (decide which).** CONTEXT, "Groups": "aggregate
ownership (only the owning group's commands mutate its aggregates)".
CONTEXT, "Mutation model": actions "must live in the aggregate's owning
group (the ownership rule: other groups call actions through commands but
cannot declare new ones)". These disagree.

- **Strict** (only the owner's commands call its actions): `placeOrder`
  cannot reserve stock. Every cross-group step becomes event plus handler,
  in a later transaction. Shipping is three transactions in three groups.
  Each handler failure needs a compensating flow (the customer cancelled
  while the parcel was being packed), and nothing forces anyone to write
  it. Atomicity is lost exactly where the business most wants it.
- **Loose** (any group's command may call public actions of aggregates
  in groups it `may use`): `placeOrder` is one transaction. Ownership
  still means "only the owner declares how its aggregates change", which is
  the part that gives "clear definitions for how an aggregate can be
  mutated".

**Direction.** Recommend the loose reading, stated once in CONTEXT:
**owners declare actions; any group that `may use` the owner may call its
public actions in a command; the dependency DAG stays acyclic.** Events
remain for real decoupling (other deployables, slow work), not as a
consequence of the ownership rule. This also keeps the deployment split
feasible: a command that calls another group's actions pins both groups
to the same deployable, which the compiler already plans to report.

---

### High

#### G4. Summary dimensions and data-decided targets give spurious counterexamples

**Where:** `sales/Order.shipLines.action.entia`, `sales/Order.recordPartialRefund.action.entia`,
`sales/Order.recordFullRefund.action.entia`, `sales/Order.aggregate.entia` (`fulfillment`).

`Order.fulfillment` is a summary of the line states (all shipped means
Shipped). When an action ships some lines, whether the order becomes
`Shipped` or `PartiallyShipped` depends on which keys were passed (data).
The checker has to assume both branches, so the invariant
`shippedMeansNoOpenLines` gets a **spurious counterexample** (Shipped with
a Reserved line left). The same happens with partial and full refunds,
decided by comparing amounts on another aggregate.

The risk is behavioural: authors silence spurious counterexamples by
adding states and guards that encode data, the aggregate grows dimensions
that mean "a number crossed a threshold", and the model gets worse.

**Direction.**
- **Derived dimensions**: a dimension whose state is computed from the
  item counts, never moved by an action, for example
  `fulfillment: derived state { Shipped when no line in lines: line.status is Open | Reserved, ... }`.
  With the capped counts of SPEC 7.14.7 the checker evaluates it exactly,
  so the summary can never disagree with the lines and needs no proof.
  Cheap, and it removes a whole class of invariants.
- A **`one lines.status is S`** atom. The capped count already tracks
  "exactly one" (7.14.7), but no quantifier exposes it. With it, shipping
  one line by key can choose `Shipped` when it is the last Reserved line,
  exactly, without data.
- (Closed 2026-12-25: every rule is proved, and an `E0300` is shown only for a
  rule that is not.) Even with these, an `E0300` over lines is marked `"approximate"`
  (7.14.7). Authors will learn to ignore approximate counterexamples
  unless replaying them with real lines (the "later step" in 7.14.7)
  arrives early. Recommend scheduling it with E5, not after.
- For thresholds over numbers (partial vs full refund): let a G3 rule tie
  a tag to data (`rule fullMeansAll { payment is Refunded implies refunded == captured, }`)
  and check it locally per action. The tag checker still over-approximates,
  but the author no longer needs extra states.

#### G6. Expressions in action bodies

**Where:** almost every action (`reserved = reserved + quantity`,
`captured = amount`, literals in `new`).

SPEC §7.12.2 allows only `field = parameter`. This is expected and
planned, but its size should not be underestimated: arithmetic, field
reads, owned-item reads (`refunds[refund].amount`), function calls,
literals of every type, and union constructors. Core v1 has no
expressions, so Core v2 (or v3) gets an expression language with a Lean
semantics, and every later proof (G3) depends on it.

**Direction.** Design one small pure expression language, shared by
data `if` conditions, `rule`, edits, derived fields (G15) and functions, with its Core
form and Lean semantics in one milestone. Keep it total (no partial
operations) except for arithmetic overflow, which the semantics contract
already makes a checked error.

#### G8. No union / enum kind

**Where:** `shared/Currency.union.entia`, `sales/CancelReason.union.entia`,
`payments/PaymentMethod.union.entia`, every `...Failure` union, `shipping/Carrier.union.entia`.

Closed sets of cases with optional data are everywhere: currencies,
payment methods, cancel reasons, carriers, failure sets, event payloads.
CONTEXT mentions tagged unions (Traxible's UserEvent) but there is no kind.

**Direction.** A `union` kind whose cases use exactly the state-case syntax
(`Name { field: Type, }`), with exhaustive `match`. A state dimension is
then "a field of a union type that only actions may move", which is a
pleasant unification and makes the deferred reusable machines
(`lifecycle: OrderLifecycle`) fall out.

#### G11. External calls, inbound webhooks, idempotency

**Where:** `payments/onOrderPlaced.job.entia`, `payments/pspWebhook.endpoint.entia`,
`sales/cancelOrder.command.entia`.

A payment service provider call cannot sit inside a database transaction.
The flow is: commit Pending, call out with an idempotency key, commit the
result. The PSP then calls back through a webhook, repeatedly until it gets
a success. Today:

- there is no kind for an inbound endpoint that is not called by a user;
- a command is one transaction, so a job that calls out needs two
  transactions (`transaction { }` blocks, guessed here);
- calling an action that is not enabled (capture twice) is a failure, so
  redelivered webhooks fail forever unless every handler re-checks state
  by hand;
- the window between "PSP authorized" and "we recorded it" is a state the
  aggregate does not name, and invariants like `cancelledHoldsNoMoney` force
  extra states such as `CancelRequested`.

**Direction.** (a) An `endpoint` kind (or `command ... called by system
with signature ...`) for inbound integration. (b) Declared idempotency on
commands and jobs (`idempotent by key`), implemented by the runtime with a
dedupe record in the same transaction. (c) An optional `ignoreIfDone` mode
on action calls: a call whose move's target already holds is a no-op
instead of a failure. (d) Accept that external integrations add states;
the authoring doc should show the Pending / Requested pattern.

#### G12. Commands are sequential, action bodies were pasted in

**Closed 2026-12-23** (SPEC.md §7.12.11): an action runs top to bottom like a
command, and so does a private action it calls, so moving logic from one to
the other keeps its meaning. What follows is the gap as it was.

**Where:** `sales/placeOrder.command.entia` (two lines with the same SKU),
`sales/onPaymentEvent.job.entia` (`recordAuthorization` then `confirm` on
the same order).

E4 deliberately made calls inside an action **pasted in**: every guard
reads the state before the step. Commands must be **sequential**: the
second `reserve` on the same StockItem must see the first one's effect,
and `confirm` needs the `Authorized` that the previous call just set.
Both are right in their place, but there are now two composition
semantics, and an author who moves logic from a command into a private
action changes its meaning silently.

**Direction.** Keep both, and make the boundary loud: private actions are
for "these moves belong together in one step"; anything that needs to
see an earlier effect is a command. A diagnostic for a private action that
reads a field another callee of the same expansion edits (it reads the
old value, which is almost always a bug) would catch the common mistake.
Each action call in a command is one model-checker step, so commands that
call two actions on one aggregate are checked as two steps, which is
consistent with the per-aggregate proofs.

---

### Medium

#### G7. References to an owned item from another aggregate

`Shipment.lines` must point at one line of one order (`sales/LineRef.value.entia`).
SPEC 7.14.1 says lines that need a lifecycle across aggregates should be
aggregates. Making `OrderLine` an aggregate would lose the capped counts and
the one-step-per-order actions, and bring back G1 for every line, so the
reference is a plain `(Order, lineId: String)` pair the checker knows
nothing about. It inherits G17 (the line is removed) and G1 (nothing ties
the shipment's copy of `quantity` to the line's). Line keys are also
caller-supplied (`refundOrder` has to invent a `refundId`). Direction: a
built-in read-only `LineRef<Order.lines>` type resolved through its owner,
no mutation through it; and an optional runtime-generated key.

#### G9. Money and decimal arithmetic

No operator overloading means `addMoney(a, b)?` everywhere, and Money
comparisons in `where` and `requires` (`refundOrder`) need a currency check
each time. Rounding is a business rule (VAT per line, half-even, two
decimals) and Decimal has no rounding contract. Direction: either a
built-in `Money` with currency-checked arithmetic as part of the semantics
contract (Kani-verified, PLAN 1.8), or currency as a type parameter
(`Money<SEK>`) so mismatches are type errors. The second fits "unrepresentable
by types" best but complicates multi-currency orders.

#### G10. Time, durations, deadlines, instance-scheduled jobs

`expireUnpaidOrder` needs `Duration`, `Instant + Duration`, `now()` under the
Time effect, and a job scheduled per instance on entering a state, which
must re-check that its condition still holds when it fires. For the
checker this is easy: a scheduled action is just another step, and the
deadline is data (over-approximated). Direction: `Duration` built-in, `on
enter` scheduling as designed in PLAN 5.4, re-check by calling the
action (it is simply not enabled anymore).

#### G13. Failures

Since 2026-12-24 an action does not fail: what it asks for is proved where
a command calls it (SPEC 7.15.1), and the command tests it and fails with
a value of its own (`fail`, SPEC 7.60). What follows was written before
that:

- **Data can-checks are gone.** CONTEXT promised that `where` data
  preconditions on actions give the client can-checks (disabled buttons
  with reasons). 7.15.1 makes `when` (tags only) the only thing a client
  can see before trying; "out of stock" is known only by trying
  (`StockItem.reserve`). Either accept that and say so in CONTEXT, or keep
  a `where` clause for data preconditions that are pure functions of the
  aggregate and the parameters, evaluated client-side.
- **`fail` in `new` is reserved** (7.15.2), but validating input on
  creation is the common case (`Shipment.prepare`).
- **Shapes are consistent per action only** (E0237). `InvalidQuantity`
  raised by `StockItem.reserve` and by `Order.addLine` can differ, and a
  command that calls both gets two incompatible cases of one name.
  Direction: a failure name declared once per group (or a `failure` kind),
  like any other type.
- **Commands** need their failure union (`PlaceOrderFailure`). Direction:
  same as actions, a `fails` list in the command header, with a `fix` that
  adds missing names (as E0238 already does).

#### G14. Sums over owned lines

`Payment.refundsWithinCapture` sums over refunds in some states.
That is outside linear arithmetic over fields (G3 fragment) unless sums
are kept as counter fields. And a `for each` may not edit the aggregate
(E0235), so a running total cannot be updated per line inside the loop;
`Order.total` and `Payment.refunded` must be derived or edited outside
it. Direction: allow
**aggregate edits** inside `for each` only as a declared fold
(`total = sum(line in lines ...: ...)` written once, outside the loop), and
keep running totals as fields maintained by the same action that changes
an item, so G3 obligations stay linear.

#### G15. Derived fields

`StockItem.available`, `Order.total`. Without them every caller recomputes,
and rules restate the formula. Direction: `name: Type = expr`, pure,
over the aggregate's own fields and items, never stored, usable in `where`,
`rule` and queries. Not stored means queries over them need indexes (G16).

#### G16. Queries and aggregates

`ordersAwaitingShipment` filters on tags, reads state-carried fields
(`lifecycle.confirmedAt`, only valid in some states), counts items,
pages. `reservationDrift` joins across groups and sums. Known open; the
example adds one concrete need: reading a state-carried field in a query
must narrow (the `where order.lifecycle is Confirmed` before
`order.lifecycle.confirmedAt`).

#### G17. Deletion, references, anonymization

`Order.purge` would leave `Shipment.order` and `Payment.order` dangling,
and law keeps orders for years. `Customer.anonymize` must keep the aggregate
(orders reference it) and erase personal data. Direction: deletion of a
referenced aggregate is refused unless the reference type says otherwise
(`Option<Order>` cleared, or the referencing aggregate deleted too);
anonymization is a normal action once G6 and G20 exist.

#### G18. Concurrency on hot aggregates

Two customers reserving the last unit both load the same `StockItem`;
optimistic concurrency makes one fail with a conflict. That is correct,
but popular SKUs make it frequent, and every command's failure set gets
`ConcurrencyConflict`. Direction: the runtime retries a command on
conflict a bounded number of times (safe because commands are
all-or-nothing, G2, and external calls are outside them, G11); only the
final failure reaches the caller. Spec it with the TLA+ work (PLAN 5.14).

#### G21. State-space size

Order: lifecycle 5 x payment 6 x fulfillment 5 = 150 tag states. With
the capped counts of SPEC 7.14.7 (none, one, many per line tag), 4 line states
give 3^4 = 81, so 12,150 abstract states. A realistic order with returns
and invoicing dimensions and 6 line states reaches about 10^6. BFS over
that is fine as a batch check but is close to the 200 ms edit-loop budget.
Direction: measure now with the stress aggregate (it is the first realistic
one); the model check only reruns when guards, moves or invariants
change (CONTEXT), and derived dimensions (G4) remove a dimension from the
product. Partial-order or symmetry reduction only if measurements demand.

---

### Low

#### G19. Generated sequence numbers

`OrderNumber` "SO-2026-000123" needs a gap-free per-year sequence. A counter
aggregate is a hot row (G18). Direction: a host-provided sequence effect, or
accept gaps (RavenDB HiLo identities).

#### G20. Literals in `new` and edits

`new` must set every field from a parameter, so empty lists, zero counters,
`false`, empty Money and union constructors need literals. Falls out of G6.

#### G22. Constrained values and `unique` on values

`Sku`, `CountryCode`: a value that is a String with a format. `unique` is
limited to String, Int and Date (SPEC 5.4), so `sku: Sku unique` is E0211.
Direction: value-level `rule`s checked at construction (a value can only
exist if valid), and `unique` on single-field values.

---

### What held up

- **Actions as the only mutation path.** Every change in the domain has a
  file and a name; the list `Order.*` is the honest answer to "how can an
  order change". No pressure to bring back setters.
- **State-carried fields.** `Placed { placedAt }`, `Captured { capturedAt }`,
  `Cancelled { reason }`: nothing nullable anywhere in the example.
- **Owned entities (SPEC 7.14).** Order lines and refunds fit as entities;
  `for each` with filtering moves, `if` on tags and the quantifiers wrote
  `place`, `releaseLines` and three line invariants with no workaround.
  The limits found are all about data and about references from outside
  (G4, G7, G14), not about the line design itself.
- **Several dimensions.** lifecycle, payment and fulfillment are naturally
  independent and the tag invariants between them
  (`noShippingUnpaid`, `cancelledHoldsNoMoney`) are exactly the kind the
  checker proves well. All five tag invariants on `Order` hold by hand
  tracing over the actions given here.
- **`new` start states and `delete` with guards** fit without change.
- **Private actions** (`Order.releaseLines`) earned their place: cancel and
  expire share the release moves, and pasted-in semantics is what a step
  should mean. The tension is only at the command boundary (G12).
- **Dotted file layout.** 93 files in six groups stay navigable; the
  composed views would make `placeOrder` one document.
