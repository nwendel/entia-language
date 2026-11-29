---
name: entia-authoring
description: How to write Entia code. Read before writing or changing any .entia file. Covers the entities track (values, entities, state dimensions, transitions, invariants).
---

# Writing Entia (entities track, v0)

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

    transitions {
        lifecycle: Draft -> Placed,
        lifecycle: Draft | Placed -> Cancelled when payment is Unpaid,
        payment: Unpaid -> Captured when lifecycle is Placed,
    },

    invariant cancelledIsUnpaid {
        lifecycle is Cancelled implies payment is Unpaid,
    },
}
```

- The first state listed is where every entity starts.
- Independent concerns get separate dimensions (lifecycle, payment,
  fulfillment), not one dimension with combined states.
- A transition belongs to one dimension. Its `when` guard may only talk
  about the other dimensions.
- Write the business rule as an `invariant`. The compiler explores every
  reachable combination of states and rejects the program if the rule can
  break, showing the shortest sequence of transitions that breaks it. Fix
  that by adding a guard to one of the transitions on the path, not by
  weakening the invariant.
- Warnings for unreachable states and transitions that can never fire
  usually mean a missing transition or a contradictory guard.
- A dimension is written like a field: `lifecycle: state { ... }`. The old
  keyword-first form `state lifecycle { ... }` is a syntax error.
- Reading an `E0300`: `path` lists the steps from the initial state
  (`dimension: From -> To`), `found` the state that breaks the rule. Pick the
  step that should not have been allowed there and guard it with `when`.

## Not yet available

Commands, queries, functions, screens, permissions, `requires`/`where` on
transitions, `in`, `rule`, `scope`, `audit`, nested state machines. Using
them gives `E0900 not-yet-supported`. Do not work around it; leave the
construct out.

Coming in E3 (SPEC §7.12), not usable yet: the `transitions` block is
replaced by top-level `action` declarations, one per file. An action's file
is named after its dotted name and sits next to the entity's file, with no
per-entity folder: `sales/Order.entia`, `sales/Order.confirm.entia`,
`sales/Order.place.entia` (`E0213` if the file name and the declared name
differ, `E0219` if the file is not beside the entity). `action Order.confirm(by: User) { lifecycle: Placed -> Confirmed {
confirmedBy: by, }, }` changes an entity, `action Order.place(...) new {
... }` creates one and sets its start states, and `action Order.purge()
delete when lifecycle is Cancelled` deletes one. Commands will only call
actions, never set fields.
