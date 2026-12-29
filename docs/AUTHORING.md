---
name: entia-authoring
description: How to write Entia code. Read before writing or changing any .entia file. Covers the aggregates track (values, entities, aggregates, state dimensions, actions with requires / if / for each, invariants) and commands that run them.
---

# Writing Entia (aggregates track, v0, through W1)

SPEC.md is the authority; this is the working summary. Each section grows
with the milestone that implements it.

## Files

- One declaration per file, named `name.concept.entia`: `Order.aggregate.entia`
  holds `aggregate Order`, `Money.value.entia` holds `value Money`,
  `Order.confirm.action.entia` holds `action Order.confirm`. Functions and
  operators add their parameter types: `describe.function.Money.entia`,
  `plus.operator.Money.Money.entia` (SPEC.md §1.3.1). A wrong name is
  `E0213`, whose `expected` is the right one. Folders are free for now
  (groups arrive later).
- **Nothing is in scope by itself, not even the standard library**
  (SPEC.md §1.5). A file sees its own folder's declarations and what is
  imported: in the folder's `imports.entia` (for every file there), in an
  `imports.shared.entia` (for that folder and every folder below it; the
  root's is the place for the basics), or in `import` lines at the top of the
  file (for that file only). Each entry names one declaration as it is
  declared: its concept, its name, and for a function or an operator the
  types of its parameters (exactly its file name), with the folder
  written from the program's root:

  ```entia
  import standard {
      value Int
      value String
      function length(String)
      operator "+"(Int, Int)
      operator "="(Item, Item)
  }

  import inventory {
      aggregate StockItem
  }
  ```

  `operator "+"(Int, Int)` does not bring `+` for `Decimal`; `=` and `/=`
  are written once for every value (`operator "="(Item, Item)`). An
  aggregate brings its actions. Literals (`1`, `"a"`, `true`, `none`,
  `[...]`) and words such as `if` and `is` need nothing. A missing import
  is `E0262`; its message names the exact entry to add (`operator
  "+"(Int, Int)`) and its `expected` the block; put it in the folder's `imports.entia`, or the
  root's `imports.shared.entia` for something every folder uses. An unused
  import is `E0263` (its `fix` removes
  it); an unknown one `E0264`, a repeated one `E0265`. The root folder's
  declarations cannot be imported from other folders. A program keeps its
  libraries in `.entia/libraries/`: `entia new <folder>` starts a program
  with `standard`, `entia library add standard` adds it, `entia library
  update standard` replaces it; `entia check`, `run` and `build` also add
  or replace it themselves when it is missing or from another `entia`.
  Only what a file sees takes a name: without the import, `value NotFound`,
  `value Date` or `function trim(String)` may be your own. An import of what the
  folder declares too is `E0200`, at the import (SPEC.md §1.5.3.1).
- Run `entia check <dir> --format json` after every edit. Fix the first
  error first; later ones are often caused by it. Many diagnostics carry a
  `fix` with exact replacement edits (misspelled type, wrong name casing,
  a `,` left at the end of a line): apply it rather than guessing.
- Run `entia format <dir>` after editing; never hand-tune layout. It refuses
  files that have syntax errors, so check first. `entia format --check <dir>`
  lists files that are not in the canonical layout.

## Values, aggregates and entities

```
value Money {
    amount: Decimal
    currency: String
}

aggregate Customer {
    name: String
    email: String
}
```

- `value`: immutable, compared by content, embedded where it is used. No
  identity (`E0233`). A field whose type is a `state` holds a state as a
  value; only an aggregate or an entity has `transitions` that say how it may change.
- `aggregate`: the unit that is loaded, saved and checked as a whole. Has
  an identity (declare one field `identity`), its own actions and
  invariants. Its name as a type, `Order`, always means the whole order: a
  command holds it and a function reads it. A reference to it, a field
  or a parameter of an action, is written `Identity<Order>`
  (`customer: Identity<Customer>`); a bare `Customer` there is `E0298`,
  with that fix. (Until E5 this kind was written `entity`.)
- `entity`: a part with an `identity` field of an aggregate with its own states, such as an
  order line. It lives only inside its aggregate; see "Entities" below.
- Types: `Bool Int Decimal String Date Instant List<T> Option<T>`, plus your
  values, entities (only where they are allowed) and aggregates. There is
  no null: use `Option<T>`.
- There is no `unique` for now (it waits for a design discussion; writing
  it is a syntax error).
- A member ends at the end of its line: no `,` or `;` after fields, rules,
  statements or `}` (a syntax error, `E0100`, if there is one). Commas only separate items
  on one line: arguments `f(a, b)`, list items `[1, 2]`, names and values
  in `a, b := b, a + b`. A long expression may go on over a line break
  where it is not complete yet (after an operator or `,`, inside `( )`).
- Parameter and argument lists: `entia format` keeps a list on one line
  when the line fits in 100 characters, otherwise it writes one item per
  line with `)` on its own line. Run it rather than choosing by hand.
- Names: types and states `UpperCamel`, fields and dimensions `lowerCamel`,
  invariants `lowerCamel` too
  (`noShippingCancelled`). No hyphens, no underscores, no abbreviations.

## State dimensions

Model lifecycle as states, not as status fields plus booleans. Put data that
only exists in some states inside those states.

```
// sales/Order.aggregate.entia
aggregate Order {
    number: String

    lifecycle: OrderLifecycle
    payment: Payment

    invariants {
        cancelledIsUnpaid: lifecycle is Cancelled implies payment is Unpaid
    }
}

// sales/OrderLifecycle.state.entia
state OrderLifecycle {
    start Draft {}
    Placed { placement: Placement }
    Cancelled { placement: Placement, reason: String }

    transitions {
        Draft to Placed
        Draft or Placed to Cancelled
    }
}

// sales/Payment.state.entia
state Payment {
    start Unpaid {}
    Captured { capturedAt: Instant }

    transitions {
        Unpaid to Captured
    }
}
```

- Independent concerns get separate dimensions (lifecycle, payment,
  fulfillment), not one dimension with combined states.
- The states are their own declaration, `state OrderLifecycle { ... }`, in
  `OrderLifecycle.state.entia`; a dimension is a field typed by it:
  `lifecycle: OrderLifecycle`. Several aggregates and entities may use the
  same state declaration. Mark the states a dimension may start in with
  `start`. The inline form `lifecycle: state { ... }` is a syntax error.
- End every state declaration with its `transitions { Draft to Placed }`
  block; an action that sets a state in another way than listed there is an error. Write
  `transitions { }` when the states never change.
- An action sets a state like any field, `self.lifecycle := Placed { placement
  := placement }`, and writes every field of the new state. One the state
  before has is written too: `placement := self.placement` (`self.lifecycle.placement`
  where the aggregate or another dimension has a field of that name); for a required field from an optional one,
  `owner := self.owner else fallback`. The state before must be one with a transition to
  the new one: test it with `requires` or `if` where it can be another. A field of a
  state is read as `place.field` in every body, where a test or
  the `requires` of the body says which states it can be in (`order.by` in
  `if order.status is Held { ... }`; in a rule, `status is Held implies by > 0`); a
  field some of those states lack is an `Option`.
- Any expression that gives a state may be set too: `let before := self.lifecycle`
  and later `self.lifecycle := before`, a parameter, a function's result, also as
  the start state in a constructor. Test the value where only some of its states
  have a transition: `if to is Open or Paused { line.life := to }`.
- Write the business rule in the `invariants` block, one
  `name: expression` per rule (the old `invariant name { }` is an error
  that `entia format` rewrites). The compiler proves
  every rule for each constructor and action, knowing only the rules that are
  written, and rejects the program if one can break, with a sequence of
  actions that breaks it when it finds one.
- Sometimes a rule is true but does not follow from the others alone. The
  error (`E0311`) then names the missing one: `with the invariant "stage is Late
  implies flag is Up" among them this action is proved`. Add it when it says
  something true of the business; otherwise the action is what is wrong.
- Loading from a store checks the same rules, and that every entity has an
  identity of its own at every depth. An aggregate that breaks one does not
  load (`BrokenInvariant`, which `try` catches). So a state that should
  never be there needs a rule that says so, even when no action leads to it.

## Constructors, actions and deletions

A `constructor` creates, an `action` changes, a `deletion` says when one may
be removed. Each is one per file, named `Aggregate.name` (file
`Aggregate.name.constructor.entia`, `.action.entia`, `.deletion.entia`) and stored
next to the aggregate's file (no per-aggregate folder). A value is set
with `:=` (`self.number := number`, `{ placement := placement }`,
`self.lifecycle := Placed { ... }`, `let order := ...`); `:` gives a type
(`number: String`), and `=` is kept for comparisons:

```
// sales/Order.open.constructor.entia
constructor Order.open(number: String) {
    return Order {
        number := number
        lifecycle := Draft
        payment := Unpaid
    }
}

// sales/Order.place.action.entia
action Order.place(placement: Placement) {
    self.lifecycle := Placed {
        placement := placement
    }
}

// sales/Order.cancel.action.entia
action Order.cancel(reason: String) {
    requires {
        isPlaced: self.lifecycle is Placed
        isUnpaid: self.payment is Unpaid
    }

    self.lifecycle := Cancelled {
        reason := reason
        placement := self.placement
    }
}

// sales/Order.capture.action.entia
action Order.capture(at: Instant) {
    requires {
        isPlaced: self.lifecycle is Placed
    }

    self.payment := Captured {
        capturedAt := at
    }
}

// sales/Order.purge.deletion.entia
deletion Order.purge() {
    requires {
        isCancelled: self.lifecycle is Cancelled
    }
}
```

- The file name is the dotted name: `Order.cancel.action.entia` holds
  `action Order.cancel` (`E0213` otherwise), the aggregate must exist (`E0218`)
  and its file must be in the same folder (`E0219`).
- An action's rules come first in its body, in a `requires { name:
  condition }` block, like a function's. That they hold is proved at every
  call in a command (see "What a call needs" below); an action never refuses
  when it runs, and has no `fail`. Nothing goes between the parameters and
  `{` (`E0100`).
- A change action's body is read from top to bottom, like a function's, and
  every line sees what the lines above it changed. It holds states
  (`self.dimension := State { field := expression }`), field edits (`self.field := expression`,
  `self.list.append(x)`, `self.list.remove(x)`), `let`, `if`, `for each` and calls of
  other actions (`self.recount()`). A dimension may be set more than once, each time from where
  the line before left it. What is of the aggregate is always written
  with `self`: see "`self`" below. A parameter, a `let` and a loop's name may
  have the name of a field: `self.note := note`.
- Every field of a state that is set is written; nothing is taken along from the state before
  (`E0223` names the missing ones).
- A constructor's body is a function's (`requires`, `let`, `if`) that
  returns `Aggregate { ... }` (`E0267` otherwise) with every top-level
  field, Option fields too, and the start state of every dimension
  (`lifecycle: Placed { placement := p }`; `E0223` for a missing one). Without a
  constructor, an aggregate is taken to start in its `start` states. A constructor may call others (not
  itself, `E0248`): `return Order.create(key, 1)`. What several share goes in
  a constructor they call; it is a constructor like any other, which commands
  can call too.
- A deletion's body is a body like any other (rules, then lines) that
  changes only its own `var`s (`E0243`). Several per aggregate are
  fine; without one an aggregate cannot be deleted. Constructors, actions
  and deletions of one aggregate cannot share a name (`E0200`).
- **An action calls the other actions of its aggregate** with
  `self.name(...)`, anywhere a line may stand:

  ```
  action Order.addLine(line: OrderLine) {
      self.lines.append(line)
      self.recount()
  }
  ```

  Commands can call `recount` too: there is one kind of action. The
  invariants hold after **every** action, also a called one: before the
  call they may be broken (here `total` is wrong until `recount` ran), right
  after it they are proved (`E0310` or `E0311` at the call). So make a change
  whole before you call an action that does not repair it: `self.touch()` between
  the two lines above is an error. A loop that calls an action
  in every round needs no `invariants` block for it. What an action must not do is said in its
  `requires`, not by who may call it. An action does not call a deletion or a constructor
  on `self` (`E0243`), calls must not form a cycle
  (`E0231`), and a move that a called action wrote shows `via` in a
  counterexample.
- Reading an `E0300`: `path` lists the steps, each an `action` with its
  `moves` (`dimension`, `from`, `to`); the first step is the constructor
  when there is one (its moves have no `from`). `found` is the state
  that breaks the rule. Pick the step that should not have been allowed and
  add a `requires` rule to its action (or split the action), rather than weakening
  the invariant.
- Warnings for unreachable states (`W0301`) and actions that can never fire
  (`W0302`) usually mean a missing action or a guard on a state nothing gets to. Where
  that cannot be told, as it depends on too many state fields at once, it is an error (`E0304`): let
  fewer of them depend on each other.

- Rules that can never all be true are an error where they are written (`E0306`, SPEC.md §7.64), in `invariants` and in `requires`:
  it names the rules that contradict each other, those of the types they read too. Correct or remove one of them;
  a call or a `Name { ... }` that breaks them is not reported besides.
- A line of an action, a constructor or a deletion that never has what it needs is `E0310` there, also when nothing calls it (SPEC.md §7.64.6):
  `requires` an order without lines and then `self.lines[line].quantity := 1`, or `n > 5` and then a call that needs `n < 3`. Correct the rule, or put the line
  in an `if` that some run gets through.

### `self`: what an action is of

In an action and a deletion, their `requires` included, everything of the
aggregate is read and changed through `self` (SPEC.md §7.12.11). A name
without it is a parameter, a `let`, a `var`, or a loop's or a lambda's name,
so a parameter may have the name of a field:

```
action Order.addLine(line: OrderLine, note: String) {
    requires {
        isOpen: self.status is Open
        isNew: self.lines |> all(lambda old => old.lineId /= line.lineId)
    }

    self.lines.append(line)
    self.note := note
    self.recount()
}
```

- A field or a state by its name alone is `E0225`; the fix is `self.` in
  front of it. In a text it is `{self.total}`, in the braces of a state the names
  on the left stay bare (`{ note := self.note }`): they are of the state.
- In an entity's deletion `self` is that entity.
- `self` alone is the whole aggregate as it is at that line: `worth(self)`,
  `let before := self`. It is not compared, and it is not assigned.
- `aggregate`, `entity` and `value` declarations have no `self`: their
  invariants name the fields alone (`total >= 0`). Nor do constructors,
  functions and commands.

## Entities: the parts of an aggregate that have states

```
// sales/OrderLine.entity.entia
entity OrderLine {
    identity lineId: String
    quantity: Int

    status: LineStatus
}

// sales/LineStatus.state.entia
state LineStatus {
    start Open {}
    Picked {}
    Shipped {}

    transitions {
        Open to Picked
        Picked to Shipped
    }
}

// sales/Order.aggregate.entia
aggregate Order {
    lines: List<OrderLine>
    ...
    invariants {
        shippedMeansLinesDone: fulfillment is Shipped implies lines |> all(lambda line => line.status is Shipped)
    }
}

// sales/Order.pickLine.action.entia
action Order.pickLine(line: Identity<OrderLine>) {
    requires {
        isConfirmed: self.lifecycle is Confirmed
    }

    self.lines[line].status := Picked
}

// sales/Order.ship.action.entia
action Order.ship() {
    requires {
        isConfirmed: self.lifecycle is Confirmed
        allPicked: not (self.lines |> any(lambda line => line.status is Open))
    }

    for each line in self.lines {
        if line.status is Picked {
            line.status := Shipped
        }
    }
    self.fulfillment := Shipped
}
```

- An entity has exactly one `identity` field (`identity lineId: String`;
  `String`, `Int`, `Date`, a value of those, or a refinement of one, as `value OrderNo refines String`) and any number of state dimensions (`E0233`). Use it only as `List<Entity>` in a
  field declared directly in an aggregate (an owned list) or as an action
  parameter (`E0232` anywhere else). An entity may have any
  number of states.
- One entity by identity: the parameter is `line: Identity<OrderLine>` (a
  command passes the identity's value, `order.pickLine("L1")`), then
  `self.lines[line].dimension := State`, `self.lines[line].field := expression`, and on
  a list field of the entity `self.lines[line].field.append(expression)` /
  `.remove(expression)`. An action changes any entities of a list, in any
  order and as often as it likes; each line sees the changes above it.
  `self.lines[line].quantity` is also a value, in any body. That the entity is
  there is proved: in an action by the action itself or at the call, as for
  a change; in a function where it is written (`requires { known: order.lines |>
  any(lambda l => l.lineId = line) }`). Not inside a `lambda`: read it into
  a `let` first.
- `self.lines.append(entity)` adds one in the start states its constructor
  named. What is appended, or given to a constructor or an action that puts
  it in an aggregate, is **new**: one read out of an aggregate belongs to
  that one (`E0301`); make another with a constructor, also right there:
  `self.lines.append(OrderLine.create(sku, 2))`.
- `self.lines[line].drop()` removes one through the entity's
  deletion `deletion OrderLine.drop() { requires { ... } }` (a plain
  `self.lines.remove(line)` is `E0269`); its rules are proved at the call.
  Entities are made only by constructors
  (`constructor OrderLine.create(lineId: String, quantity: Int) { return
  OrderLine { ... } }`, naming every start state: `status := Open`), never by
  `OrderLine { ... }` literals (`E0268`).
- Every entity: `for each x in self.lines [where condition] { ... }`. Inside, of
  that list only `x` changes (`E0235`): `x.dimension := State` (under an `if`
  where some entities are in a state it may not be set from), `x.field := expression`,
  `x.field.append(expression)` / `.remove(expression)` and any other
  statement. A loop over identities, `for each key in keys {
  self.lines[key].quantity := 3 }`, says in its `invariants { }` what it keeps of
  the list.
- An entity may have invariants over its own dimensions (`invariants {
  name: status is Shipped implies payment is Paid }`). They hold for every entity
  of every list that owns it and are proved for the entity's constructors and
  the aggregate's actions; they cannot
  read the aggregate or other entities.
- Read entity states with `self.lines |> all(lambda line => line.d is S)`, `self.lines |> any(lambda line => line.d is S)`,
  `not (self.lines |> any(lambda line => line.d is S))`, in `requires` rules, `if` and invariants (there `lines`)
  (import `function all(List, function)`, `function any(List, function)`
  and the operators you use from `standard`). A rule may read states and data
  together. Inside `for each`, `x.d is S` reads the current entity.
- `if condition { ... } else if ... { ... } else { ... }`, `when`, `var`,
  loops and `return` work in an action as in a function. A condition reads
  the aggregate as the lines above left it.
- An action does not fail. What its lines need (that a state may be set from the one before, that
  `self.lines[line]` is there, that what is appended has a new identity) is
  proved: in the action itself when an `if` or a rule says so, or else at
  every call.
- An `E0300` shows a real run: its `calls` can be pasted into a command (but for a
  list of values that a call needs items in: that is its parameter's name). Tighten the
  `requires` of the last call, or write the rule that is missing.

## Commands: running the program

A command is what runs: it makes aggregates and entities, calls their
actions, computes with functions and, when it names effects, talks to the
outside (SPEC.md §7.16, §7.26). There is one kind of command; its `uses`
block is there only when it calls operations of an effect.

```
// sales/shipOrder.command.entia
command shipOrder(number: Identity<Order>, quantity: Int) {
    let line := OrderLine.create("L1", quantity)
    let order := Order.create(number, [line], ["web"], none)
    order.confirm("2026-11-30T10:00:00Z")
    order.pickLine("L1")
    if quantity > 10 {
        order.ship()
    }
}
```

- One command per file, named after it (`shipOrder.command.entia`), in any folder.
- Parameters are the command's arguments: `entia run sales shipOrder A-1 3`.
  What is one word can be typed: `Int`, `Decimal`, `String`, `Bool`, `Date`
  (`2026-12-25`), `Instant`, a refinement or an enumeration of one, or an `Identity<...>` that
  holds one. A command with a parameter of another type (a value with fields, a
  list, an option, ...) runs only when another command calls it. Arguments are checked before the command starts; a bad one fails the run with
  `BrokenInvariant`.
- The body is a function body (lets, typed lets, `var`, `for each`, `if`,
  calls of functions, state tests such as `if order.status is Placed`)
  plus the calls below, and `return`, which ends the command.
- `Aggregate.constructor(args)` makes an aggregate and
  `Entity.constructor(args)` an entity, in any expression of any body:
  `Order.create(number, [OrderLine.create("L1", 3)])`,
  `FileDb.insert(Order.create(...))`, `return Order.create(...)` in a function.
  A command holds an aggregate by any name, as every value: a `let`, a `var`,
  an item of a list, an `Option`, a loop's name, a parameter or what another
  command gives. `x.action(args)` calls an action on it, which changes what `x`
  holds: a stored aggregate keeps its change only by
  `FileDb.save(x)`, after the last action on it. Nothing reports a `save` that
  is missing. Loaded again in the same run, by `get` or `all` and in any command,
  it is as the last change left it, saved or not. `save` replaces the aggregate the store has with that identity
  and fails with `NotFound` when there is none; a new one is given to `insert`;
  `x.purge()` calls a deletion, after which `x` cannot be used (`E0244`);
  an aggregate a store holds is deleted through that store,
  `FileDb.delete(x.purge())` (`E0299` for either form in the wrong place), or
  `let gone := x.purge()` and later `FileDb.delete(gone)`, once on every run
  that goes on (`E0299`, `E0244`).
  After a change go on with the name it was made by: every other name that may
  hold the same aggregate is out of date (`E0303`), also one that was loaded on its own
  (`FileDb.get(id)` twice, `all()` and then `get`, one that a called command loads). Where two are meant to be
  different, test it before the change: `if fromId = toId { fail SameAccount }`. So change the items of a
  list in a loop over it, and read what you need of the list before or inside
  that loop. A command that changes what it is given gives it back:
  `let order := confirm(draft)`, and `FileDb.save(order)` where a store has it
  (or the command saves it itself, with the store in its `uses`).
  An aggregate is passed to an action by its identity: `order.assign(ann.key)`.
- Arguments are any expressions of the parameter's type. A `Date` is
  written `"2026-11-30"`, an `Instant` `"2026-11-30T10:00:00Z"`; a plain
  value is fine for an `Option` parameter.
- **What a call needs** is proved where the call is written (SPEC.md
  §7.15). Of a constructor, an action or a deletion that is: every rule of
  its `requires`; that a state is set from one with a transition to it; that an entity it
  looks up is in the list; that an identity it appends is new in the whole
  aggregate; that the entities a constructor is given each have an
  identity of their own (at
  every call of a constructor, wherever it is; one that an action or a
  constructor calls is asked at that one's own call, unless it is settled
  there). When a run could break it the error is `E0310`
  with the values that do, at the call ("needed here" points at the line
  in the action). Test it before the call, and end the command with a
  failure that says what was wrong:

  ```entia
  let order := FileDb.get(id)
  if not (order.lines |> any(lambda l => l.lineId = line and l.status is Open)) {
      fail NothingToPick
  }
  order.pickLine(line)
  FileDb.save(order)
  ```

  For a new identity: `if order.lines |> any(lambda l => l.lineId = line) {
  fail LineExists }` (and the same for every other list of that entity
  type). What a constructor or an earlier call made is known, so
  `Order.create(...)` then `order.confirm()` needs no test. In a loop that
  changes the aggregate, put the test inside the loop. `E0311` means it
  could not be shown either way: test it right before the call.
- A `fail` or a failure nobody caught ends the command, which is all or
  nothing.
- `entia run <command>` (in the program's folder, or `entia run <dir>
  <command> args...`) checks the program and runs the command. It prints
  a result as JSON when the command failed (`"result": "failed"`, the
  `failure`: its name and fields), when
  it ends holding aggregates no store was given (`"result": "ok"` and those
  aggregates), or with `--trace` (every `let` that holds a new aggregate,
  every action and deletion
  call, and what it gave). Exit code 0 for `ok`, 1 for `failed` or a
  rejected program.
- `entia run` without a command lists the commands; `entia build` writes
  the WebAssembly module itself, `<folder>.wasm` (or `-o file.wasm`).

### Effects: talking to a person

A command may do things outside the program by calling the
**operations** of the effects its `uses` block names (SPEC.md §7.26). The
effect for talking to a person is `Console`, imported with `effect Console`:

```
// guess/imports.entia
import standard {
    effect Console
    value Int
    function isInt(String)
    function remainder(Int, Int)
    function toInt(String)
    operator "<"(Int, Int)
    operator ">"(Int, Int)
    operator "not"(Bool)
    operator "or"(Bool, Bool)
}

// guess/play.command.entia
command play(seed: Int) {
    uses {
        Console
    }

    let secret := secretFrom(seed)
    Console.write("I'm thinking of a number between 1 and 100.")
    for each attempt in 1 to 10 {
        let text := Console.ask("Your guess?")
        if not isInt(text) {
            Console.write("Please type a number.")
        } else {
            let number := toInt(text)
            if number < 1 or number > 100 {
                Console.write("Between 1 and 100, please.")
            } else {
                let guess: Guess := number
                if guess < secret {
                    Console.write("Higher.")
                } else if guess > secret {
                    Console.write("Lower.")
                } else {
                    Console.write("Correct!")
                    return
                }
            }
        }
    }
    Console.write("Out of tries.")
}
```

- `uses { ... }` comes first, one effect per line, then a blank line. Name
  only the effects the body calls (`E0280` otherwise); a call of an effect
  that is not named is `E0276`.
- `Console.write(text)` writes a line. `Console.ask(question)` writes the
  question and reads one line. What a person types is text: the answer is
  a `String`, whatever it says (`let text := Console.ask("How many?")`;
  `let n: Int := Console.ask(...)` is `E0226`). Nothing is asked again for
  you.
- A call of an operation or of a command that gives a value stands wherever
  a value does: `Console.write(askName())`, `if confirm("Sure?") { ... }`,
  `return 2 * askNumber()`. Calls are done in the order they are read; on the
  right of `and`, `or` and `implies` only when the left does not settle it, on
  the right of `else` only when there was no value. In a `lambda`, an
  `invariants` block and `ensures` nothing is called (`E0277`): use a `for
  each`, or a `let` in a line before.
- What a command's `ensures` says is known after the call, also after a loop
  that calls it: after `for each k in 1 to 3 { let x := need(n) }` whatever
  `need` promises about `n`. Where the loop may have no rounds (`1 to m`), it
  is known only where one ran (`if m >= 1`).
- Making a number of the text is the program's logic, with its own
  messages (SPEC.md §7.27): check first, then convert. `isInt(text)` from
  `standard` says whether the text is a whole number (spaces around it are
  ignored); `toInt(text)` gives the number and requires `isInt(text)`. Call
  `toInt` only where the check is known to be true: inside `if isInt(text)
  { ... }`, in the `else` block of `if not isInt(text) { ... }`, or after
  `if not isInt(text) { ...; return }`. Anywhere else the prover refuses
  the call (`E0311`, the rule `isNumber` of `toInt`).
- To give the number to a refinement (`let guess: Guess := number`), test
  its rules yourself first (`if number < 1 or number > 100 { ... } else {
  ... }`); the prover then accepts the typed `let`. Without the test it is
  `E0311`.
- An option (`Option<Int>`) is tested with `number is none`. Wherever that
  is known to be false, `number` is the `Int` itself: nothing is unwrapped. So
  in the `else` block, after an `if` whose block returns, in `if number is not
  none { ... }`, in `number is none or number > 3`. It works for a name, a
  `var` and a field (`order.note`), until the place is changed (SPEC.md §7.61);
  and for any other expression that is written the same again (`last(order)`),
  until something it reads is changed. What a command or an operation gives is
  another value each time: name it with a `let` first.
- To put a value into a text, write an expression in braces (SPEC.md
  §7.30): `Console.write("Guess {attempt + 1} of {count(hints)}.")`. This
  works in every string. Any expression goes between the braces, of type
  `Int`, `String` or `Bool` or a refinement of one, also one with a text in
  it (`"{names |> join(", ")}"`); it all stays on one line, without
  comments. A real `{` is written `\{`; a `{` that no `}` closes on its line
  is `E0006`.
- `<`, `>`, `<=` and `>=` work on `String`, `Date` and `Instant` (import
  `operator "<"(Date, Date)` from `standard.time`): dates and instants by
  time, texts by the characters' code points, so capitals come before small
  letters (SPEC.md §7.17.7). `customers |> orderBy(lambda c => c.name)` works.
- Functions never call operations (`E0277`): compute in functions, talk in
  the command.
- `entia run examples/guess play 42` runs it with the argument 42.
- The run ends with exit code 0, or with a last line `{ "command": "play",
  "result": "failed", "failure": { "name": "EndOfInput" } }` and exit
  code 1 (`EndOfInput` when the input ended, `Overflow`, `TooDeep`).
- `remainder(a, b)` from `standard` is the remainder in `0 <= r < b`, also
  for a negative `a`; `b` must be proved above zero. Use it to bring a
  number into a range: `remainder(seed * 37 + 11, 100) + 1` is a number
  from 1 to 100, and the prover knows it.
- The stores `FileDb` and `MemoryDb` are effects too (SPEC.md §7.28): `insert`,
  `save`, `get`, `exists`, `all` and `delete`.

### Failures: `fail` and `try`

A command that cannot do what it was asked fails with a value you declare
(SPEC.md §7.60):

```entia
if quantity > 5 {
    fail OutOfStock {
        left := 5
    }
}
```

- Any `value` can be a failure (`fail Refused` for one without fields),
  one that refines a built-in type and an enumeration too (`fail
  PaymentProblem.declined`). Not an `Int`, a `String` or a list (`E0226`):
  they do not say what went wrong.
  Nothing more is declared: what a command can fail with is worked out,
  and `entia check` prints it (`openOrder can fail with OutOfStock`).
- `fail` ends the command, like `return`: nothing it stored is kept.
- Only commands fail (`E0277` elsewhere). A function says what went wrong
  in the value it gives, such as a choice, and the command fails with it
  (`fail reason`).
- A call of an operation or a command that fails ends the calling command
  too, with the same value. To go on instead, write `try` before the call
  and handle every way it can end:

```entia
let found := try FileDb.get(id)
when found {
    is Order {
        Console.write(found.number)
    }
    is NotFound {
        Console.write("there is no such order")
    }
    is BrokenInvariant {
        Console.write("the stored order breaks a rule")
    }
}
```

- `when try call { ... }` does it in one. A call that gives nothing gives
  `Done`. Every case is named once (`E0283`, `E0284`); the message lists
  the missing ones.
- Import the failures of the library from `standard.failures`
  (`EndOfInput`, `NotFound`, `AlreadyStored`, `BrokenInvariant`, `Done`).
- Every run that goes on must ask: a `when` in one branch only, or after
  a `return`, leaves a run that never saw the failure (`E0284` at the
  `try`).
- Where a choice with a case for all it can give is expected, `try` gives
  that choice and nothing has to ask at once: with `value Opened is Int or
  OutOfStock`, a command that gives an `Opened` may `return try
  openOrder(number, quantity)`; the same for an argument, a field, or a `let`
  or `var` with that type. Write the type of what is not found:
  `value Found is String or NotFound<Identity<Order>>`.
- Elsewhere what `try` gives is no value until a `when` says which it is
  (`E0226`), and `try` before what cannot fail is `E0302`: remove it.
- What the failed call stored or deferred is undone; what it wrote on the
  console stays.
- In a `repeat`, a round that goes on after `EndOfInput` would go round
  for ever (`E0312`): `return` or `fail` there.

## Functions: computing with values

A function computes a value from its parameters. One per file, named
`name.function.Types.entia` after it and its parameter types, anywhere in
the program (SPEC.md §7.17, §12.8).

```
// add.function.Money.Money.entia
function add(a: Money, b: Money): Money {
    return Money {
        amount := a.amount + b.amount
        currency := a.currency
    }
}

// demoMoney.function.entia
function demoMoney(): Money {
    let price := Money {
        amount := 100
        currency := "SEK"
    }
    let fee := price with {
        amount := 12.50
    }
    return add(price, fee)
}
```

- The body is statements: `let name := expression`, `if`, and
  `return expression`. Every block ends with a `return` (or an `if`
  that has a final `else`); a result without the word `return` is an
  error.
- `if condition { ... }` with a `return` inside is an early return: what
  follows it runs only when the condition is false. `else if` and `else`
  work as usual. A let lives until the end of its block.
- Several calls after each other are written as a chain: `a |> f(b)` is
  the call `f(a, b)`, so `name |> trim() |> length()` is
  `length(trim(name))`. The dot is for fields only (`order.lines`), never
  for a call. `|>` binds as tightly as `.field`: `lines |> count() > 0`
  compares the count, and `(a + b) |> f()` needs its parentheses. A long
  chain goes on over lines that each start with `|>`.
- Lists in a function: `count(items)`, `at(items, position)` (the first
  item is at 0, the last at `count(items) - 1`) and `append(items, item)`
  (gives a new list). Walk a list with `for each item in items { ... }`;
  when the position is needed, `for each position in 0 to count(items) -
  1 { let item := items |> at(position) ... }`, a loop that proves every
  `at`. Elsewhere `at`
  needs the position proved in the list, for example by `requires {
  notEmpty: count(items) > 0 }`. Start an empty list with its type:
  `var kept: List<Item> := []`.
- The list functions of `standard` (import each, as `function where(List,
  function)`): `where` (keep the items that match), `select` (change
  each item), `any`, `all`, `sum` (of anything with `+` and a `zero`: `Int`, `Decimal`, your
  own), `min`, `max` (the list must be shown not to be empty),
  `minOrNone`, `maxOrNone`, `orderBy`, `contains`, `count` with a test and
  `firstOrNone`, `first` (there must be such an item: test `any`
  with the same test first), and `take(items, 3)`, the first 3 (all where there are fewer). What each
  gives is in its `ensures`, and proofs know it: no item is above `max(items)`. For `min` and `max` a `<` of your own must be a real order (`a < b` and `b < c` give `a < c`, never `a < a`), else it is `E0310` at that `<`. `f(a) < f(b)` always is one. One that is not proved to be
  is `E0311`: compare lists by position (`for each i in 0 to count(a.parts) - 1`) and `return` as soon as you know. Written
  as a chain: `lines |> where(lambda line => line.quantity > 0) |>
  sum(lambda line => line.price)`. A program may have its own function of
  one of these names for other parameter types (`sum(a: Money, b:
  Money)` in `sum.function.Money.Money.entia`); a call means the one
  its arguments fit.
- A parameter can take a function: `keep: function(Item): Bool`. Call it
  in the body like any function, `keep(item)`. At the call give a
  lambda, `lines |> where(lambda line => line.quantity > 0)` (several
  names: `lambda total, line => total + line.price`; a type when needed:
  `lambda n: Int => n + 1`), or the name of a function, `where(isOpen)`, also a
  generic one or one of `standard` (`select(length)`).
  A lambda reads the parameters and lets around it, and its names must be new
  (`E0241`). What a function given by name `requires` must hold for every
  value of the types asked (`E0310`).
- A function is a value (SPEC.md §7.50): keep it in a `let` (`let next :=
  lambda n: Int => n + 1`, `let f: function(Int): Int := double`), a `var`, a
  list, an `Option` or a field, give it back (`function above(limit: Int):
  function(Int): Bool`), and call it where it stands: `next(3)`,
  `rule.score(3)`, `above(3)(5)`, `(steps |> at(1))(10)`, `10 |> next()`,
  `10 |> (above(3))()`. A function type can have rules: `value KeepsZero refines
  function(Int): Int` with `zero: value(0) = 0`. Nothing
  says the types of a lambda in a `let` but its names (`E0249`). Not in a field of
  an aggregate or an entity (`E0900`). A function must not be called again by the
  function it gives back (`E0248`).
- `var name := expression` is a name that can change; `name :=
  expression` gives it a new value (only a `var`: `E0252`). A `let`
  never changes. `a, b := b, a + b` gives several at once: all the
  right sides are computed first, so no helper `let` is needed to swap
  or shift values. `var a, b := 0, 1` and `let a, b := x, y` declare
  several names the same way.
- `let name: Type := expression` (or `var`) writes the type: the
  expression must fit it, as an argument fits a parameter. Use it for
  `[]` and `none` (`let empty: List<Int> := []`), to make a refinement
  where it is proved (`let p: PositiveInt := n`), and to view a
  refinement as its base (`let text: TrimmedNotEmptyString := id`). Two
  refinements of one base where neither refines the other (`UserName`,
  `ExternalId`) do not mix, not even in `=`; view one as the base first.
- `for each step in 1 to n { ... }` runs its block for 1, 2, ... n (not
  at all when n is below 1). Both ends are computed once. A `return`
  inside ends the function.
- `for each item in items { ... }` runs its block once per item of a
  list, in order (functions and commands alike); the list is read once,
  before the first round. Prefer it to positions: it needs no `at` and
  nothing to prove. Positions start at 0: `items |> at(0)` is the first
  item, `items |> at(count(items) - 1)` the last, and a position loop is
  `for each position in 0 to count(items) - 1` (import `-`). A loop's
  invariants cannot read the item (they are checked before the first
  round too).
- The proofs do not run a loop. What its rounds keep true they find by
  themselves where they can (sums, counts, the highest so far, a list in
  order), so write a loop without `invariants` first. Where that is not
  enough, `E0311` says at the loop what each round would have to leave;
  state then in the loop, first, what else every round keeps true:
  `invariants { tracks: left = stock.count - each * step }`. What is so
  of the items so far is said with `take`: `invariants { highest: marks
  |> take(i + 1) |> all(lambda mark => mark <= top) }` in `for each i in
  0 to count(marks) - 1`. It must hold
  before the first round (with `step` one below the first number) and
  after every round; after the loop it is known with `step` being the
  last number. See `examples/stock`.
  With positions from 0 the name is -1 before the first round, so a
  count of the rounds so far is `position + 1`:
  `for each position in 0 to count(items) - 1 { invariants { counted:
  seen = position + 1 } seen := seen + 1 }`.
- A function may call itself. The compiler must then prove that it ends
  (`E0312` otherwise): some `Int` parameter, or the difference of two,
  must be at least 0 and get smaller at every call to itself, so guard
  the call (`if n <= 0 { return ... }` first, not `if n = 0`). Calls
  nest at most 1000 deep at run time (failure `TooDeep`). What the
  result of such a function is, beyond being a valid value, is not known
  to the proofs of its callers. See `examples/fibonacci`.
- `Name { field := x }` makes a value; `x with { field := y }` is a copy
  with those fields changed; `x.field` reads a field; `[a, b]` is a list.
- Operators, loosest first: `implies`, `or`, `and`, `not`, then `=` `/=`
  `<` `<=` `>` `>=`, then `+` `-`, then `*`, then `-x`. Use parentheses
  when in doubt. Write `a - b` with spaces.
- `Int` and `Decimal` do not mix; a number literal becomes what the other
  side is (`amount + 1` works for a Decimal `amount`). Decimal arithmetic
  is exact: `1.50 + 1.5` is `3.00`.
- A number that gets too large ends the run with the failure `Overflow`,
  and calls that nest more than 1000 deep with `TooDeep`. Where that is
  certain on every run it is a build error, `E0305`, also through a call:
  `grow(9223372036854775807)` where `grow` adds 1 (SPEC.md §7.62). A sum
  that may fit builds.
- A function may take a whole entity or a whole aggregate, also inside
  `List` or `Option`, and read it (SPEC.md §7.55, §7.58): `function lineCount(order:
  Order): Int { return count(order.lines) }`. It never loads one: the
  command loads or makes the order and passes it in, `lineCount(order)`.
  The proofs know it keeps every invariant of its type. Inside the
  function it is a value: `let o := order`, `orders |> where(...)`.
  A function may give one back (`biggest(order: Order): OrderLine`) and
  take a function over one (`check: function(Order): Bool`). A whole one
  is not compared.
- `entia run demoMoney` runs a function without parameters and prints its
  value. To try a function with parameters, call it from one without.
- Not yet: calling functions from actions and commands, division, `<` on
  text and dates, `if` inside an expression, loops over a list, functions
  that call each other in a cycle.

## Rules that are proved: invariants and requires

A value can state what is always true of it, and a function what it needs
from its arguments. The compiler proves both for every possible input
(SPEC.md §7.19). Nothing is checked at run time.

```
value Money {
    amount: Decimal
    currency: String

    invariants {
        notNegative: amount >= 0
    }
}

function add(a: Money, b: Money): Money {
    requires {
        sameCurrency: a.currency = b.currency
    }

    return Money {
        amount := a.amount + b.amount
        currency := a.currency
    }
}
```

- Each rule is read on its own, in `requires`, `ensures` and every
  `invariants`, so their order never matters and none leans on another one.
  A rule about something that may not be there, or that only counts in some
  state, says so itself: `big: n is not none implies n > 3`, also beside
  `there: n is not none`; `count(sizes) > 0 implies at(sizes, 0) > 0`. The
  body knows what all the rules of its `requires` say together (SPEC.md
  §7.19.9).
- Where a value is built (`Money { ... }`) or copied (`m with { ... }`),
  its invariants must follow from what is known there. Where a function
  is called, every rule in its `requires` block must. The block is the
  first thing in the body, one `name: expression` per line; errors name
  the rule that fails.
- Known: every parameter is a valid value, the function's own `requires`,
  and the left side of `and` / `implies` (`a.currency = b.currency and
  add(a, b).amount > 0` is fine; without the first part it is not).
- `E0310` means it can be false and shows values that break it. Fix the
  code, or add a rule to `requires` so that callers must rule the case out.
- In `--format json` both errors carry `rule` (`kind`, `name`, `of`), and
  `E0310` carries `example`, the inputs that break the rule as `name` /
  `value` pairs.
- `E0311` means it could not be proved. State the missing fact in a
  `requires` or as an invariant of a value the code reads.
- For a release, check with `entia check --certify` (or `entia build
  --certify`): Lean then proves every proof of the solver again (SPEC.md
  §7.48; needs Lean 4.24.0 through elan or `ENTIA_LEAN`). `E0314` means
  Lean did not find a proof the solver found, usually arithmetic that
  multiplies unknowns; make the rule simpler or state the step as a
  `requires` / invariant, as for `E0311`. `--certify` is on hold since
  2026-12-27: it may refuse a correct program, so do not change a program
  only to please it.
- A function can promise something about its result in an `ensures {
  name: expression }` block, right after `requires` (SPEC.md §7.43);
  `result` is the result there. It is proved once against the body
  (`E0310` / `E0311` at the promise), and every caller may rely on it:
  `ensures { bigger: result > amount }`. A promise about a `var` that a
  loop changes needs an invariant in that loop. Nothing of it runs.
- A command cannot build a value that has invariants yet; use a function.

## Operators: `+` and the others for your own values

A program can say what an operator means for its values (SPEC.md §7.20).
An operator is written like a function, with the word `operator` and the
operator in quotes where the name would be:

```
// plus.operator.Money.Money.entia
operator "+"(a: Money, b: Money): Money {
    requires {
        sameCurrency: a.currency = b.currency
    }

    return Money {
        amount := a.amount + b.amount
        currency := a.currency
    }
}
```

Then `price + fee` works wherever both are `Money`, and `sameCurrency` is
proved at every `+`, as for a call.

- The file is named after the parameter types and the operator's word:
  `plus.operator.Money.Money.entia`, `times.operator.Money.Int.entia`, `negate.operator.Money.entia`
  (one operand). The words: `+` plus, `-` minus (negate with one operand),
  `*` times, `<` lessThan, `<=` atMost, `>` greaterThan, `>=` atLeast, and
  `not`, `and`, `or`, `implies` as they are.
- Only these operators can be declared. `=` and `/=` are the same for
  every value; write a function for another kind of equal. No new
  operators (`E0253`).
- An operator takes what a function takes: `List`s, `Option`s, type
  parameters, whole orders, a lambda. What a file imports of the
  standard library, like `+` between two `Int`s, cannot be
  declared in its folder too (`E0200` at the import); a folder that does not
  import it may have its own. The folder `standard` of the language lists
  it all, one file each, such as `standard/plus.operator.Int.Int.entia`; those
  files start with `intrinsic`, a word only they may use (`E0256` in a
  program).
- With type parameters one operator is for many types:
  `operator "+"<Item: Type>(all: List<Item>, item: Item): List<Item>` in
  `plus.operator.List.Item.entia`, and then `order.tags + "new"`.
- Several operators may share an operator when their parameter types
  differ (`times.operator.Money.Int`, `times.operator.Money.Decimal`, `times.operator.Int.Money`).
  The types of the two sides pick one, as for functions that share a name; none
  that fits is `E0255`.
- Declare `<` only: `>`, `<=` and `>=` come from it, for whatever operands it is for.
  `a > b` is `b < a`, `a <= b` is `not (b < a)`, `a >= b` is `not (a < b)`, so `card > Cash` works with
  a `<` for two `Payment`s, and what the `<` `requires` is proved where they are used. Between two
  types, `operator "<"(a: Weight, b: Int)` gives `weight >= 3` and `3 > weight`;
  `weight > 3` is `3 < weight` and needs an `operator "<"(a: Int, b: Weight)` as well (`E0255`).
- Your own `and`, `or` and `implies` always work out both sides. Only
  between two `Bool`s is the right side skipped.
- An operator may use itself in its body (it is then proved to end); two
  operators, or an operator and a function, must not use each other in a
  cycle (`E0248`).
- An operator is not called by name; write the function too if you want
  `add(a, b)`.
- See `examples/operators`.

## Generics: one function for many types

A function can leave a type open (SPEC.md §7.22). The type parameter is
declared between `<` and `>` after the name, always with its limit:

```entia
function pick<Item: Type>(first: Bool, a: Item, b: Item): Item {
    if first {
        return a
    }
    return b
}
```

`pick(true, price, fee)` gives a `Money`, `pick(false, 1, 2)` an `Int`:
the arguments say what `Item` stands for.

- The limit is `Type` (anything), `Value` (can be compared with `=` and
  `/=`: not an aggregate, an entity or a list of them), `Entity` (an entity or
  an aggregate), `Aggregate`, or a shape (next section). There is no bare `<Item>`;
  anything else is `E0257`.
- The limit is checked at the call: `` `Order` is not a `Value`, the limit of
  `Item` of `same` `` (`E0226`). Change the call or the limit, not the body.
- With `Entity` or `Aggregate` the function can take ids too:
  `function find<Item: Entity>(items: List<Item>, id: Identity<Item>, idOf:
  function(Item): Identity<Item>): Option<Item>`. An `Identity<Item>` is compared
  and given on; its `.value` is not known there. To read a field, take a function
  that reads it, as `idOf` here.
- Several: `<Left: Type, Right: Value>`. Each must be in the type of a
  parameter (`E0258`), and its name must not be a type that the file sees
  (`E0200`).
- In the body nothing is known of `Item`: no fields, no `Item { ... }`, no
  `with`, no `+` or `<`. You can pass it on, put it in a list, return it,
  and compare it when the limit is `Value`.
- Arguments of several types are read as the one that takes them all, in
  whatever order they stand: `pick(true, Cash, payment)` gives a `Payment`,
  `pick(true, 1, 2.5)` a `Decimal`. Where none does (`pick(true, 1, "x")`) it is
  `E0226`. `none`
  and `[]` do not say what `Item` is; give one argument with a known type, or
  the place one: `let pays: List<Payment> := [] |> append(Cash)`.
- `requires` works as always and is proved for every type, whether the
  function is used or not.
- Operators have type parameters too.
- See `examples/generics`.

## Shapes as limits: a function for anything with `<`

A shape can also ask for operators and functions (SPEC.md §7.24), and
then it is the limit of a type parameter:

```entia
shape Ordered<Item: Type> {
    operator "<"(a: Item, b: Item): Bool
}

function largest<Item: Ordered>(a: Item, b: Item): Item {
    if a >= b {
        return a
    }
    return b
}
```

- `Ordered` is in the standard library; do not declare it. `Int`,
  `Decimal`, `String`, `Date`, `Instant` and every value of yours with `operator "<"` fit it.
- What has `<` gets `>`, `<=` and `>=` for free, also where its `<` has a `requires` and
  so does not fit `Ordered`. Declare one of them yourself only for a reason such as speed: it is then
  proved to give the same (`E0310` when it does not).
- `<Item: Type>` after the name stands for the type that fits; write the
  limit, as for a function. Each operator or function in a shape takes
  at least one parameter with `Item` in its type, `Item` or `List<Item>` (`E0261`), and a shape that asks for something
  without it is `E0261` too.
- The shape's own limit counts: only values fit `shape Described<Item: Value>`,
  only entities and aggregates `shape Named<Item: Entity>`, anything
  `<Item: Type>`.
- `=` in a function limited to a shape needs that own limit to be `Value` (or a shape
  of fields only). `Ordered` is for any `Type`, so there only `<`, `>`, `<=` and `>=`
  work: `a = b` is `not (a < b) and not (b < a)`, or a shape of your own with
  `<Item: Value>` that asks for `<`.
- Such a shape is only a limit: `function f(x: Ordered)` is `E0250`.
- An operator that has `requires` does not fit a shape.
- A type that does not fit is `E0226` at the call, saying what it lacks.
- Several functions may share a name, one per parameter type, each in a
  file named after it: `describe.function.Money.entia`,
  `describe.function.Int.entia`. A
  shape `Described<Item: Type>` can then ask for `function describe(of: Item): String`.
- See `examples/ordered`.

## Constants: named values

- `constant Int.zero := 0` in `Int.zero.constant.entia`, used as
  `Int.zero` (SPEC.md §7.42), belongs to the type before the dot (any
  type the file sees, also `Int`); its own type may be another:
  `constant Order.maxLines := 50`.
- `constant workingDays := [1, 2, 3, 4, 5]` in
  `workingDays.constant.entia`, used as `workingDays`, stands on its own.
  Write it so unless the constant is one of a type or says something about
  it; never declare an empty value only to hold constants. A parameter,
  `let` or field in a rule of the same name is meant first. No function or
  command has its name.
- Its type is what the value says, as for a `let`; write `: Type` only
  where the value cannot tell it: `constant Decimal.zero: Decimal := 0`,
  `constant Order.note: Option<String> := none`, `constant Order.none:
  List<Int> := []`. A bare `none` or `[]` without it is `E0249`.
- The value is any expression without effects, other constants
  included; it is proved, and worked out once when the program is
  built, so the proofs know it: after
  `constant Order.steps := [5, 10, 20]` and
  `constant Order.maxDiscount := Order.steps |> sum(lambda step => step)`,
  `Order.maxDiscount` is 35 to the proofs.
- Import one of another folder or of `standard` by its own entry:
  `constant Int.zero`, `constant workingDays`.
- A shape may ask for one: `shape Addable<Item: Type> { operator "+"(a:
  Item, b: Item): Item` / `constant Item.zero: Item }` (in `standard`).
  In `function total<Item: Addable>(...)`, `Item.zero` is `Int.zero`
  for a list of `Int`s.

## Shapes: a function for anything with these fields

Types match by name. A shape is the exception: it lists fields, and a
function parameter of that shape takes any value that has them (SPEC.md
§7.18).

```
// Named.shape.entia
shape Named {
    name: String
}

// greeting.function.Named.entia
function greeting(who: Named): String {
    return who.name
}
```

- `greeting(customer)` works for every value with a `name: String` field.
  Nothing is written on the value.
- The field types must be exactly the same; a `String` field does not fit
  an `Option<String>` field of the shape.
- A shape is only the type of a function parameter: not a field type, not
  a result, not inside `List` or `Option` (`E0250`).
- Inside the function the shape is read-only: read its fields, pass it
  on. No `with`, no `=`, no `Named { }`.

## Choices: one of several values

A **choice** holds exactly one of its cases (SPEC.md §7.29). Each case is a
value of its own, in its own file; a value without fields has no braces:

```
// TooLow.value.entia
value TooLow
```

```
// Hint.value.entia
value Hint is TooLow or TooHigh or Correct
```

A case is given wherever its choice is asked for:

```
function hintFor(guess: Guess, secret: Guess): Hint {
    if guess < secret {
        return TooLow
    } else if guess > secret {
        return TooHigh
    }
    return Correct
}
```

Branch with `when`, naming every case once. There is no `else`: a missing
case is `E0284 missing-case`, so a new case shows every place to update.
Inside a block the place asked for has the type of that case. A block may be for
more than one (`is TooLow or TooHigh { ... }`).

```
when hint {
    is TooLow {
        Console.write("Higher.")
    }
    is TooHigh {
        Console.write("Lower.")
    }
    is Correct {
        Console.write("Correct!")
        return
    }
}
```

A case is any type of a value: a value with or without fields, a built-in
type, a refinement, an enumeration, a list, an `Option`, another choice, a
state, `Identity<Order>` or a value with its type arguments (`Box<Int>`). There
are at least two, each once, and no value may be of two of them (`Int` and a
refinement or an enumeration of it, `String` and `StructuredString`): `E0281`. An
aggregate is no value.

What is given where a choice is expected goes to the case of its own type, or
else to the only case that takes it: `let n: Amount := 3` with `value Amount is
Positive or String` is a `Positive`. Where two take it (`E0226`), put it in a `let`
with the type of the case first.

A list written on its own holds what all its items can be read as, in whatever
order they stand: `[1, 2.5]` is a `List<Decimal>`, `[Cash, payment]` a
`List<Payment>`. Where no item's type takes the others, write the type: `let xs:
List<Option<Int>> := [none, 1]`.

A type that holds a `Card` fits where the same type holding a `Payment` is expected, at any
depth (SPEC.md §7.63): give a `List<Card>` for a `List<Payment>`, an `Option<Card>` for an
`Option<Payment>`, a `Box<Card>` for a `Box<Payment>`; do not write `select` for it. A
function goes the other way for what it takes: a `function(Payment): Int` is a
`function(Card): Int`. Never the wider for the narrower. A choice fits a choice that takes each of
its cases, and a field `pay: Card` a shape that asks for `pay: Payment`.

What a type holds is proved like the value itself: `numbers |> where(lambda n => n > 0)` is a
`List<Positive>`, and so is a `List<Int>` after `requires { positive: numbers |> all(lambda n => n >
0) }`. Do not copy a list item by item to change its type.

A field that every case left has with the same type is read without asking
further; where one of them has none it is an option:
`if pay is Card or Cash { let digits := pay.digits else 0 }` (SPEC.md §7.61.3).

`is` asks for a case in an expression, and what it tells is known like what a
`when` tells: `if order.payment is Card and order.payment.digits > 3 { ... }`.

A state is a value too (SPEC.md §7.1.3). `let before := order.status` keeps it,
also after `order` moves; the state declaration is its type
(`function points(status: OrderStatus): Int`), and it is written like in a
constructor where its type is asked for: `let next: OrderStatus := Held { by := 4 }`
(`let next := Open` is `E0249`: nothing says whose state it is). It is asked and
compared like a choice: `before is Held`, `before = order.status`, `order.status =
Open`. A command can `fail` with one; `is OrderStatus` handles it.

`is` and `when` are the same for everything that is one of a few (SPEC.md
§7.61): a choice, an enumeration (`answer is AuditOption.never`), a state
dimension (`when order.status { is Draft { ... } is Placed or Shipped { ... } }`), an
option (`is none`, `is Int`), and what `try` gave.

What something is not is written `is not`: `order.status is not Open`, `found is not
none`. With several names it is none of them: `order.status is not Open or Picked` is true
when it is neither. `not (order.status is Open)` is `E0104`; `not` is for everything
else (`not (a and b)`, `not contains(xs, x)`). A `when` has no `is not`: it names every case.

A refinement can be asked for too, of anything whose type it refines: `text is OrderNo` is
true when `text` keeps the rules of `OrderNo`, and there `text` fits wherever an `OrderNo` is asked for:

```
function shown(text: String): String {
    if text is OrderNo {
        return label(text)
    }
    return "no order number"
}
```

- `texts |> where(lambda text => text is OrderNo)` is a `List<OrderNo>`. With `found: Option<Int>`,
  `found is PositiveInt` says that it holds one. An enumeration works too: `text is AuditOption`.
- `text` itself stays a `String`: for a `when` over the cases, or to compare it with another `OrderNo`,
  name it first: `let answer: AuditOption := text`.
- Do not write the rules out again (`if length(text) >= 5`), and do not convert: a `PositiveInt` refines
  `Int`, so of a `String` it is an error, and so it is of what is a `PositiveInt` already.
- Several are asked with `if ... else if`, not with `when`: more than one may hold.

## Enumerations: a closed list of named values

An **enumeration** is a refinement whose values are exactly its cases,
each a named constant with a literal (SPEC.md §7.53). One file,
`AuditOption.enumeration.entia`:

```
enumeration AuditOption refines DefinitionKey {
    never := "never"
    monthly := "monthly"
    daily := "daily"
}
```

- It always `refines` a base whose values are `Int` or `String`
  underneath; a case's value is a literal of it, each value once
  (`E0297`).
- A case is written `AuditOption.never` everywhere, also in `when`:

```
when answer {
    is AuditOption.never {
        return 0
    }
    is AuditOption.monthly {
        return 1
    }
    is AuditOption.daily {
        return 4
    }
}
```

  Every case once (`E0283`, `E0284`), no `else`.
- An `AuditOption` fits wherever a `DefinitionKey` does. A
  `DefinitionKey` where an `AuditOption` is asked for must be proved to be
  a case (rule `isCase`, `E0310`); from outside (a command's parameter)
  it is checked and fails with `BrokenInvariant`.
- `let options: List<AuditOption> := constantsOf()` gives the cases in the
  order written.
- Import it as `enumeration AuditOption`; its cases come with it.
- Use a choice (above) when the cases carry fields of their own; use an
  enumeration for a closed list of keys or codes.

## Not yet available

`load`, `requires` and results of commands, queries, `key` and `unique` on values, screens, permissions, `requires`/`where` on
actions, `in`, `rule`, `scope`, `audit`, nested state machines, expressions
in action bodies, replacing an owned list or an entity's key in a change
action. Using them gives `E0900 not-yet-supported` (or a syntax
error). Do not work around it; leave the construct out. Commands call
actions; they never set fields.
