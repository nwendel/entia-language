---
name: entia-authoring
description: How to write Entia code. Read before writing or changing any .entia file. Covers the entities track (values, entities, state dimensions, actions, invariants).
---

# Writing Entia (entities track, v0, through E4)

SPEC.md is the authority; this is the working summary. Each section grows
with the milestone that implements it.

## Files

- One declaration per file. The file is named after it: `Order.entia` holds
  `entity Order`. Folders are free for now (groups arrive later).
- Run `entia check <dir> --format json` after every edit. Fix the first
  error first; later ones are often caused by it. Many diagnostics carry a
  `fix` with exact replacement edits (misspelled type, wrong name casing,
  missing comma): apply it rather than guessing.
- Run `entia format <dir>` after editing; never hand-tune layout. It refuses
  files that have syntax errors, so check first. `entia format --check <dir>`
  lists files that are not in the canonical layout.

## Values and entities

```
value Money {
    amount: Decimal,
    currency: String,
}

entity Customer {
    name: String,
    email: String unique,
}
```

- `value`: immutable, compared by content, embedded where it is used.
- `entity`: has identity (an implicit `id`; never declare one), stored on
  its own. A field whose type is an entity is always a reference.
- Types: `Bool Int Decimal String Date Instant List<T> Option<T>`, plus your
  values and entities. There is no null: use `Option<T>`.
- `unique` only on top-level entity fields of type `String`, `Int`, `Date`.
- Every member ends with a comma, the last one too.
- Names: types and states `UpperCamel`, fields and dimensions `lowerCamel`,
  invariants `lowerCamel` too
  (`noShippingCancelled`). No hyphens, no underscores, no abbreviations.

## State dimensions

Model lifecycle as states, not as status fields plus booleans. Put data that
only exists in some states inside those states.

```
// sales/Order.entia
entity Order {
    number: String unique,

    lifecycle: state {
        Draft {},
        Placed { placement: Placement, },
        Cancelled { placement: Placement, reason: String, },
    },
    payment: state {
        Unpaid {},
        Captured { capturedAt: Instant, },
    },

    invariant cancelledIsUnpaid {
        lifecycle is Cancelled implies payment is Unpaid,
    },
}
```

- Independent concerns get separate dimensions (lifecycle, payment,
  fulfillment), not one dimension with combined states.
- A dimension is written like a field: `lifecycle: state { ... }`. The old
  keyword-first form `state lifecycle { ... }` is a syntax error.
- Write the business rule as an `invariant`. The compiler explores every
  reachable combination of states and rejects the program if the rule can
  break, showing the shortest sequence of actions that breaks it.

## Actions: the only way to create, change and delete

Every mutation is an `action`, one per file, named `Entity.name` and stored
next to the entity's file (no per-entity folder):

```
// sales/Order.open.entia
action Order.open(number: String) new {
    number: number,
}

// sales/Order.place.entia
action Order.place(placement: Placement) {
    lifecycle: Draft -> Placed { placement: placement, },
}

// sales/Order.cancel.entia
action Order.cancel(reason: String) when payment is Unpaid {
    lifecycle: Placed -> Cancelled { reason: reason, },
}

// sales/Order.capture.entia
action Order.capture(at: Instant) when lifecycle is Placed {
    payment: Unpaid -> Captured { capturedAt: at, },
}

// sales/Order.purge.entia
action Order.purge() delete when lifecycle is Cancelled
```

- The file name is the dotted name: `Order.cancel.entia` holds
  `action Order.cancel` (`E0213` otherwise), the entity must exist (`E0218`)
  and its file must be in the same folder (`E0219`).
- A change action holds moves (`dimension: From | Other -> To`) and field
  edits (`field = param`, `list.append(param)`, `list.remove(param)`). It may
  move several dimensions at once, but each only once. Its `when` guard may
  only talk about dimensions it does not move (`E0207`).
- Fields of the target state that exist with the same name and type in
  every source state carry over (`Cancelled` keeps `placement` above). Every
  other target field must be supplied from a parameter:
  `To { field: param, }` (`E0223` names the missing ones).
- Values in a body are parameters only, of a fitting type (`E0225`,
  `E0226`); expressions come later.
- A `new` action sets every top-level field and may pick a start state per
  dimension (`lifecycle: Placed { placement: p, }`); unmentioned dimensions
  start in their first state. The model checker starts from the start states
  of all `new` actions (or the first states if there are none).
- A `delete` action has no body and only an optional `when`.
- Several actions share changes through a **private action**: a change
  action with `private` in front (`private action Order.stopFulfillment(note:
  String) { ... }`, in its own file like any action). Call it from a change
  action's body with `stopFulfillment(reason),`: arguments are your own
  parameters, by position. A call is pasted in, not run: the caller and
  everything it calls are one step, every guard and source state is read
  before that step, so a dimension may move only once and a field be edited
  only once across all of it (`E0222`), and no guard may mention a dimension
  any part moves (`E0207`). Only private actions can be called (`E0229`),
  calls must not form a cycle (`E0231`), and a private action nobody calls
  is `W0303`. A move a helper wrote shows `via` in a counterexample.
- Reading an `E0300`: `path` lists the steps, each an `action` with its
  `moves` (`dimension`, `from`, `to`); the first step is the creating `new`
  action when there is one (its moves have no `from`). `found` is the state
  that breaks the rule. Pick the step that should not have been allowed and
  guard its action with `when` (or split the action), rather than weakening
  the invariant.
- Warnings for unreachable states (`W0301`) and actions that can never fire
  (`W0302`) usually mean a missing action or a contradictory guard.
- An old `transitions` block is `E0220`. Run `entia fix <dir>` to move each
  transition into its own action file (named `toTarget`, with parameters for
  the target fields that do not carry), then rename the actions to verbs.

## Not yet available

Commands, queries, functions, screens, permissions, `requires`/`where` on
actions, `in`, `rule`, `scope`, `audit`, nested state machines, expressions
in action bodies, `private new` / `private delete` actions, calls in `new`
actions. Using them gives `E0900 not-yet-supported` (or a syntax
error). Do not work around it; leave the construct out. Commands will call
actions; they never set fields.
