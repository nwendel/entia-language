# Entia Language Specification — v0 (entities track)

Status: v0, milestone E4. Covers the **entities track** only: `value` and
`entity` declarations, fields and types, state dimensions with state-carried
fields, actions (the only way to create, change and delete an entity, with
tag moves guarded by other dimensions), and invariants over state tags. Every other kind is reserved and rejected with `E0900` (see §9).

This document is normative. Words "must", "must not", "may" are used in their
RFC 2119 sense. Each rule that a checker enforces names the diagnostic code it
produces. Every rule has at least one conformance case in `conformance/`.
Sections marked **[Lean]** have a theorem statement in `proofs/`.

Milestones referenced below: **E0** groundwork (this spec, lexer, harness,
Lean Core v0), **E1** parse + format + type-check values and entities, **E2**
state model checker with counterexample paths, **E3** actions replace
transitions, **E4** private actions (§7.13), **E5** owned lines,
action logic and failure (proposed, §7.14–§7.15).

---

## 1. Source files

1.1 Source files use the extension `.entia` and are UTF-8 encoded. A byte
sequence that is not valid UTF-8 is `E0004 invalid-encoding`.

1.2 A program is a directory tree of source files. `entia check <dir>` checks
every `.entia` file under `<dir>`.

1.3 One thing per file: a file must contain exactly one top-level declaration
(`E0212 one-declaration-per-file`). The declared name must equal the file name
without extension (`E0213 file-name-mismatch`, at the declared name); for an
action the declared name is its dotted name `Entity.name` (§7.12.9). Path is
identity. A second declaration is reported at its first token and the rest of
the file is ignored; a file with no declaration is reported at line 1,
column 1. Any other token after the declaration is `E0100`.

1.4 Line endings are `\n` or `\r\n`. Columns count Unicode scalar values,
starting at 1; lines start at 1.

## 2. Lexical structure

2.1 **Whitespace** is space, tab, `\r`, `\n`. It separates tokens and is
otherwise insignificant (layout belongs to the formatter, §8).

2.2 **Comments** start with `//` and run to end of line. There are no block
comments. Doc comments are `///` and attach to the following declaration or
member.

2.3 **Identifiers**
- `UpperName`: `[A-Z][A-Za-z0-9]*` — type names, state names.
- `lowerName`: `[a-z][A-Za-z0-9]*` — field names, dimension names,
  invariant names (later also permissions and other rule-like names).
- There is no hyphenated name class: `-` is never part of a name, so
  `always-true` is the name `always`, an `E0001` at `-`, and the name `true`.
  Words are joined in camelCase (`noShippingCancelled`).
- Underscores are not allowed in identifiers (`E0001 unexpected-character`).

2.4 **Keywords** (reserved, cannot be used as identifiers):
`value entity action state transitions invariant when is not and or implies
unique true false` and, reserved for later kinds and clauses:
`function query command job event screen component permission in rule scope
audit requires where match let return using may use`.

2.5 **Literals** (lexed in v0, used in later milestones):
- Integer: `0` or `[1-9][0-9]*`, with optional `_` digit separators between
  digits (`1_000`). Leading zeros are `E0003 malformed-number`.
- Decimal: integer part `.` one or more digits (`12.50`). A trailing `.`
  is `E0003`.
- String: `"` ... `"`, escapes `\\ \" \n \t \u{XXXX}`. A newline before the
  closing quote, or end of file, is `E0002 unterminated-string`. An unknown
  escape is `E0005 invalid-escape`.

2.6 **Punctuation**: `{ } ( ) < > , : . | -> == =`.

2.7 Any other character is `E0001 unexpected-character`. The lexer recovers by
skipping the character and continues, so one file can report several lexical
diagnostics.

## 3. Grammar (EBNF, entities track)

Trailing commas are mandatory: every member of a brace-delimited or
comma-separated multi-line list ends with `,` (`E0101 missing-trailing-comma`,
reported at the position right after the member).
A list written on one line also ends with `,` before the closing brace; the
formatter decides layout.

```ebnf
file          = declaration ;
declaration   = value_decl | entity_decl | action_decl ;

value_decl    = "value" UpperName "{" { value_member "," } "}" ;
value_member  = field | state_dim ;    (* state_dim in a value: line type, E5, §7.14.1 *)
entity_decl   = "entity" UpperName "{" { entity_member "," } "}" ;
entity_member = field | state_dim | invariant
              | transitions ;           (* removed in E3: always E0220, §7.12.6 *)

field         = lowerName ":" type [ "unique" | "key" ] ;   (* `key`: E5, §7.14.1 *)
type          = UpperName [ "<" type { "," type } ">" ] ;

state_dim     = lowerName ":" "state" "{" { state_case "," } "}" ;
state_case    = UpperName "{" { field "," } "}" ;
state_set     = UpperName { "|" UpperName } ;

invariant     = "invariant" lowerName "{" tag_expr "," "}" ;

action_decl   = [ "private" ] "action" UpperName "." lowerName params
                [ "fails" UpperName { "|" UpperName } ] action_body ;
                (* `fails`: E5, §7.15.3 *)
                (* `private`: E4, §7.13 *)
params        = "(" [ param { "," param } [ "," ] ] ")" ;
param         = lowerName ":" type ;
action_body   = [ "when" tag_expr ] "{" { change_member "," } "}"   (* change *)
              | "new" "{" { new_member "," } "}"                  (* creation *)
              | "delete" [ "when" tag_expr ] ;                    (* deletion *)
                (* `requires` / `where` after the parameters parse as E0900, §9 *)
change_member = move | assign | list_edit | call
              | line_member | for_each | if_member | fail ;   (* E5, §7.14–§7.15 *)
line_member   = lowerName "[" lowerName "]" "." line_change ;  (* lines[key]... *)
line_change   = lowerName ":" state_set "->" UpperName [ supplies ]
              | lowerName "=" lowerName ;
for_each      = "for" "each" lowerName "in" lowerName [ "where" tag_expr ]
                "{" { each_member "," } "}" ;
each_member   = lowerName "." line_change | each_if | fail ;
each_if       = "if" tag_expr "{" { each_member "," } "}"
                [ "else" ( each_if | "{" { each_member "," } "}" ) ] ;
if_member     = "if" tag_expr "{" { change_member "," } "}"
                [ "else" ( if_member | "{" { change_member "," } "}" ) ] ;
fail          = "fail" UpperName [ "{" { lowerName ":" value_ref "," } "}" ] ;
value_ref     = lowerName [ "." lowerName ] ;          (* param, or line.field *)
call          = lowerName "(" [ lowerName { "," lowerName } [ "," ] ] ")" ; (* E4, §7.13.2 *)
move          = lowerName ":" state_set "->" UpperName [ supplies ] ;
assign        = lowerName "=" lowerName ;                  (* field = param *)
list_edit     = lowerName "." lowerName "(" lowerName ")" ; (* field.append(param) *)
new_member    = lowerName ":" lowerName                    (* field: param *)
              | lowerName ":" UpperName [ supplies ] ;     (* dimension: State *)
supplies      = "{" { lowerName ":" lowerName "," } "}" ;  (* stateField: param *)

transitions   = "transitions" "{" { transition "," } "}" ;
transition    = lowerName ":" state_set "->" UpperName [ "when" tag_expr ] ;

tag_expr      = implies_expr ;
implies_expr  = or_expr [ "implies" implies_expr ] ;      (* right-assoc *)
or_expr       = and_expr { "or" and_expr } ;
and_expr      = unary { "and" unary } ;
unary         = "not" unary | atom ;
atom          = lowerName "is" state_set | "true" | "false"
              | ( "all" | "any" | "no" ) lowerName "." lowerName "is" state_set
              | lowerName "." lowerName "is" state_set  (* loop line, in for_each *)
              | "(" tag_expr ")" ;
```

`new` and `delete` are not keywords: they are lowerNames that act as markers
only in the position right after an action's parameter list. From E5,
`if`, `else`, `for` and `fail` are keywords at the start of a body member;
`each`, `in`, `where`, `key`, `fails`, `all`, `any` and `no` are markers
only in the positions the grammar gives them. A `new_member`
whose value is a lowerName sets a field; one whose value is an UpperName
chooses a dimension's start state.

3.0 A state dimension is written like a field whose type is a `state { ... }`
block (`lifecycle: state { Draft {}, Placed {}, }`): a dimension is a property
of the entity whose value is one of its states. A member that starts with
`name :` is a state dimension when the next token is `state`, otherwise a
field.

3.1 Members of an entity may appear in any order; the formatter writes them
in the order fields, state dimensions, (`transitions`,) invariants.

3.2 Retired in E3: `E0214 duplicate-transitions-block` is no longer
reported, since every `transitions` block is `E0220` (§7.12.6). The code is
never reused.

3.2.1 Parameters are written on one line; a trailing comma after the last
parameter is allowed and the formatter drops it. Every other list follows
the trailing-comma rule above.

3.3 A syntax error is `E0100 unexpected-token` with `expected` and `found`,
reported at the unexpected token (or at the end of the file). The parser is
error-tolerant: it recovers at the next `,` or `}` at the same nesting depth
and continues. One syntax error is reported per member; a member (field,
state dimension, state, transition, invariant, move, field edit, field or
start state of a `new` action, supplied field) that contains a syntax error
is dropped from all later checks; a `)` that belongs to the broken member
is skipped with it. An action header (everything before the
body's `{`, or the whole of a `delete` action) is one unit: a syntax error in
it drops the action from all later checks. Tokens that the lexer already reported (§2.7)
are skipped by the parser without further diagnostics (cascade collapsing,
§10.1).

3.4 Cascade rules for syntax errors:
- A syntax error is not reported when the member it occurs in (or, before the
  first `{`, the declaration header) contains a token the lexer reported, nor
  anywhere in a file that is not valid UTF-8. The lexical diagnostic is the
  root cause.
- A missing trailing comma is `E0101`, not `E0100`, when the next token is
  the closing `}` or starts on a later line; parsing then continues as if the
  comma were there.
- A name of the wrong lexical class (§6.2) is `E0100` with a `fix` that
  rewrites the name into the expected class (`money` -> `Money`,
  `AlwaysHolds` -> `alwaysHolds`). A declaration whose name is wrong is not
  declared, and uses of the file's name are not reported as unknown.

## 4. Kinds in the entities track

4.1 **value**: an immutable record with structural equality. Values are
embedded in the document that holds them.

4.2 **entity**: a record with identity, mutable over time, equality by id.
Entities are stored as document roots. An entity-typed field anywhere (in an
entity, a value, a state case, or inside `List`/`Option`) is a **reference**
(the referenced entity's id), never an embedding. There is no `ref` keyword:
the kind of the named type decides.

4.3 Every entity has an implicit `id` field. Declaring a field named `id` in
an entity (top level or inside a state) is `E0215 reserved-field-name`.
Values may have an `id` field.

## 5. Types

5.1 Built-in types: `Bool`, `Int` (64-bit signed, overflow is a checked
error at runtime — semantics contract in a later milestone), `Decimal`
(exact base-10), `String` (sequence of Unicode scalar values), `Date`,
`Instant`, `List<T>`, `Option<T>`. There is no null.

5.2 A type name must resolve to a built-in type or to a `value` or `entity`
declared in the program (`E0201 unknown-type`, at the name, with a `fix` to
the closest known name when one is close: optimal-string-alignment distance
at most one third of the name's length, and at least 1). `List` and `Option`
take exactly one type argument; other types take none (`E0209
wrong-type-arity`, at the type name). Built-in type names are predeclared:
declaring one is `E0200`.

5.3 Values must not contain themselves by embedding: a cycle of value types
through fields that does not pass through `List`, `Option`, or an entity
reference is `E0208 recursive-value` (it would have infinite size). Each
cycle is reported once, at the name of the value in the cycle whose file
comes first in path order (§10.1).

5.4 `unique` is allowed only on a field declared directly in an entity whose
type is `String`, `Int`, or `Date` (`E0211 invalid-unique`, at `unique`).

## 6. Names

6.1 Within a program, declaration names are unique (`E0200
duplicate-declaration`). Within an entity or value: field names are unique
(`E0202 duplicate-field`); within an entity, dimension names are unique and
distinct from field names (`E0204 duplicate-dimension`); within a dimension,
state names are unique (`E0203 duplicate-state`); invariant names are unique
(`E0216 duplicate-invariant`). A state case's fields are unique within that
case (`E0202`). Duplicates are reported at the second occurrence in source
order (for declarations: in file path order, §10.1), with the first one in
`related`. A field and a dimension with the same name are `E0204`, whichever
comes second.

6.2 Case conventions are enforced by the lexical classes in §2.3; using the
wrong class in a position is a syntax error (`E0100`) with a suggested fix
that rewrites the name.

6.3 No abbreviations in names (word-list check) is reserved for a later
milestone.

## 7. State dimensions, actions, invariants

7.1 An entity has zero or more **state dimensions**. Each dimension has one
or more **states** (`E0217 empty-dimension`). The **first listed state is the
default start state** of the dimension (§7.12.4).

7.2 Each state carries its own fields. A state's fields exist only while the
entity is in that state; reading them requires matching the state (enforced
when expressions arrive). How a move or a creation fills them is §7.12.3 and
§7.12.4.

7.3 An `is` atom in a guard or an invariant names a dimension of the entity
(`E0205 unknown-dimension`) and states of that dimension (`E0206
unknown-state`). `E0205` and `E0206` are reported at the unknown name, with a
`fix` to the closest name as in §5.2; the states of an unknown dimension are
not checked. The same holds for the dimension and the states of a move or a
start state (§7.12).

7.4 **Abstract state.** The abstract state of an entity is a tuple holding
one state tag per dimension. Field data is not part of it. **[Lean]**

7.5 **Step relation.** One step fires one enabled change action (§7.12.5);
`new` actions start an entity (§7.6) and `delete` actions end it (§7.12.7),
so neither is a step. **[Lean]**

7.6 **Reachability.** The **initial abstract states** are the start states of
the entity's `new` actions (§7.12.4), or, when it declares none, the one
state that maps every dimension to its first listed state. The reachable
states are the closure of the initial states under the step relation.
**[Lean]**

7.7 **Tag expressions** are evaluated over an abstract state: `d is S` holds
when σ(d) ∈ S; `not`, `and`, `or`, `implies` have their classical meaning.
**[Lean]**

7.8 **Invariants.** Every invariant must hold in every reachable abstract
state. If one does not, the program is rejected with `E0300
invariant-violated`, reported at the invariant's name, which carries a
**counterexample**: the `new` action the entity starts with (when it has
`new` actions), then a shortest sequence of change actions from that start
to a violating state, plus the violating state. **[Lean]** The
counterexample is deterministic: it is the first violating path found by
breadth-first search that starts from the initial states in the order of
their `new` actions (a start state equal to an earlier `new` action's
start state is not visited again) and tries the change actions in action order
(§7.12.8). "Shortest" counts change actions. Each violated invariant is
reported once, in declaration order (this determinism is differentially
tested against the Rust checker, not proved). Soundness theorem: the checker accepts
only when no reachable state violates any invariant; every reported
counterexample is a real path under §7.5 from an initial state.

7.8.1 The checks of §7.8 and §7.9 run only on a program for which the
earlier checks (§1–§7.3, §7.12) report no error. Warnings are reported
whether or not an invariant is violated. An `E0300` diagnostic has the
counterexample in `path`, the violating state in `found` (`dimension is
State`, joined by `, `; "the initial state" for an entity without
dimensions), and `expected` "holds in every reachable state". Each element
of `path` is a step `{ "action", "moves" }`: `action` is the dotted action
name (`Order.confirm`), `moves` lists `{ "dimension", "from", "to" }` for
each dimension the action moves, in the order the action writes them. The
first step is the creating `new` action when the entity has any; its moves
list every dimension with its start state, in dimension order, and have no
`from`. A path is empty when the entity has no `new` action and the default
start state violates the invariant.

7.9 Warnings (do not reject): a state that occurs in no reachable abstract
state (`W0301 unreachable-state`, at the state's name); a change or delete
action that is enabled in no reachable abstract state (`W0302 dead-action`,
at the action's name after the dot, in the action's file). `new` actions
have no `W0302`.

7.10 Data guards (`where`, preconditions) belong to actions and arrive in a
later milestone. They will be over-approximated as "may be true" in the
abstraction, which keeps §7.8 sound (a counterexample may then be spurious,
never a missed violation).

7.11 Nested sub-machines (dimensions inside states) are reserved
(`E0900`). Lines with their own dimensions inside an owned list are
specified in §7.14 (E5).

7.12 **Actions (decided 2026-11-29, E3).** Every mutation of an entity, its
construction and its deletion included, is an **action**: a top-level
declaration, one per file, in one of three forms:

```
action Entity.name(params) [when tag_expr] { member, }   // change
action Entity.name(params) new { member, }               // creation
action Entity.name(params) delete [when tag_expr]        // deletion
```

Commands (a later milestone) create, mutate and delete entities only by
calling actions; they never assign fields. Loading a stored entity is
runtime hydration: it writes the stored properties directly and is not an
action.

7.12.1 **Names and parameters.** An action's **dotted name** is
`Entity.name`. Its file sits next to its entity's file (§7.12.9), so an
action is always declared in its entity's group. Parameter names are unique
within an action (`E0221 duplicate-parameter`, at the second one, with the
first in `related`) and parameter types follow §5.2. Wherever an action body
uses a lowerName as a value, it names a parameter (`E0225
unknown-parameter`, with a `fix` to the closest parameter name as in §5.2).

7.12.2 **Field edits** (change actions). `f = p` sets the top-level field
`f` to parameter `p`; `f.append(p)` adds `p` to the list field `f`;
`f.remove(p)` removes it. The field must be a top-level field of the entity
(`E0224 unknown-field`, at the field name, with a closest-name `fix`; naming
a dimension is `E0224` too, since dimensions change only through moves). A
list edit names `append` or `remove` (`E0227 unknown-operation`, at the
operation) and needs a field of type `List<T>`. The parameter's type must be
the field's type, or, for a field `Option<T>`, `T`; for a list edit it must
be the element type `T` (`E0226 type-mismatch`, at the parameter, with the
required type in `expected` and the parameter's type in `found`). Types are
compared by name and arguments.

7.12.3 **Moves** (change actions). A move `d: A | B -> C [{ field: param, }]`
moves dimension `d` from one of the source states to the target state. An
action has at most one move per dimension and edits each field at most once
(`E0222 conflicting-change`, at the second one). The target state's fields
are filled in this order: a field supplied in the move's braces takes the
parameter; otherwise a field that has the same name and type in every source
state **carries** forward; any other target field is `E0223 missing-field`
(at the target state's name, listing the missing fields in `expected`). A
supplied name that is not a field of the target state is `E0224`; supplying a
field twice is `E0222`; the parameter's type must be the field's type
(`E0226`). The `when` guard must not mention a dimension that the action
moves (`E0207 guard-mentions-moved-dimension`, at the dimension name in the
`is` atom): the move's sources already constrain it.

7.12.4 **Creation.** A `new` action constructs an entity. Its body sets
every top-level field exactly once (`f: p`, typed as in §7.12.2; a missing
field is `E0223` at the action's name; a repeated one `E0222`) and may
choose the start state of each dimension at most once (`d: State { field:
param, }`, `E0222` when repeated). A start state's fields must all be
supplied, since nothing carries into a new entity (`E0223` at the state's
name); a dimension the body does not mention starts in its first listed
state, whose fields must then be empty (`E0223` at the action's name). A
`new` action has no `when` guard (there is no prior state). The **start
state** of a `new` action is the abstract state it creates. A dimension
name given a lowerName value, or a field given an UpperName, is `E0224`.

7.12.5 **Step relation** (refines §7.5). A change action is **enabled** in σ
when σ(d) is one of the move's sources for every dimension d it moves and
its `when` guard holds in σ (a missing `when` holds). Firing it sets every
moved dimension to its target at once. A change action without moves is
enabled where its guard holds and leaves σ unchanged. Field edits do not
affect the abstract state. **[Lean]**

7.12.6 **No `transitions` block.** From E3 an entity has no `transitions`
block. Each one is `E0220 transitions-removed`, at the `transitions`
keyword, and is not checked further. Its `fix` removes the block from the
entity file and creates one change action file per transition (`fix.files`,
§10.1): `d: S -> T when g` becomes `action Entity.name(...) when g { d: S ->
T, }`, with one parameter per target-state field that does not carry
(§7.12.3), named after the field and supplied in the move. The action is
named `to` + target (`toPlaced`); when several transitions of the entity
would get the same name, each of them gets `From` + its source states joined
by `Or` appended (`toCancelledFromDraftOrPlaced`), then the dimension name
prepended (`lifecycleToCancelled...`), then a number. `entia fix <dir>`
applies these fixes (§10.4). The migrated entity keeps its default start
states, and with actions tried in file order a counterexample may differ
from the E2 one in which shortest path it shows.

7.12.7 **Deletion.** A `delete` action removes the entity and has no body.
It is enabled in σ when its `when` guard holds (always, without one) and
has no successor state, so it cannot break a tag invariant; it is still
subject to §7.9 (`W0302`). Its guard is checked like any (§7.3). What
happens to references to a deleted entity is decided when references are
specified.

7.12.8 **Action order.** An entity's actions are ordered by the path of
their files (§10.1). Since they share a directory and the prefix `Entity.`,
this is the order of their names in byte order. The model checker tries
change actions in this order, and `new` actions define the initial states in
this order.

7.12.9 **Action files (decided 2026-11-29).** An action's file is named
after its dotted name and sits in the same directory as its entity's file.
There are no per-entity folders. The path mirrors the declaration:

```
sales/Order.entia            entity Order { ... }
sales/Order.place.entia      action Order.place(...) new { ... }
sales/Order.confirm.entia    action Order.confirm(...) { ... }
sales/Order.purge.entia      action Order.purge() delete when ...
```

The checks, in this order (a file that fails one is not checked further):

- The file name without `.entia` equals the declared `Entity.name`
  (`E0213 file-name-mismatch`, §1.3, at the declared name, with the file
  name in `found` and the required file name in `expected`). Names are
  compared exactly, including letter case. Because an entity, value or other
  declaration name has no dot, a dotted file name that holds anything but an
  action is `E0213` as well.
- `Entity` names an entity of the program (`E0218 unknown-entity`, at the
  entity name, with a `fix` to the closest entity name as in §5.2). A value
  is not an entity. An entity whose declaration has a syntax error in its
  name, or a reserved-kind declaration, is not reported (cascade, §3.4).
- The entity's file is in the same directory as the action's file
  (`E0219 action-not-beside-entity`, at the entity name, with the entity's
  file in `related` and the required path in `expected`). This rule implies
  the group rule of §7.12.1.

Since every action of an entity lives in one directory under a name made of
the entity name and the action name, action names are unique per entity by
construction; the language server lists an entity's actions as the files
`Entity.*.entia` beside it.

7.12.10 An action's body is checked against its entity's declaration
(§7.3, §7.12.1–§7.12.4) only when the checks of §7.12.9 pass. When the
entity had a member dropped for a syntax error, unknown-dimension and
unknown-field reports in its actions are skipped (cascade, §3.4).

7.13 **Private actions (decided 2026-11-30, E4).** A
**private action** is a helper: a change action that only other actions can
call, that is never a step of its own, and after which nothing is checked.
It uses the action syntax with the marker `private` in front:

```
// sales/Order.stopFulfillment.entia
private action Order.stopFulfillment(note: String) {
    fulfillment: Picking | Packed -> Stopped { note: note, },
}

// sales/Order.cancel.entia
action Order.cancel(reason: String) when lifecycle is Placed {
    lifecycle: Placed -> Cancelled { reason: reason, },
    stopFulfillment(reason),
}
```

An action without `private` is **public**. Only public actions are steps
(§7.5), only public actions can be called by commands (a later milestone),
and invariants (§7.8) and, later, data rules are checked only in the states
between public actions. The marker `private` is not a keyword: it is a
lowerName that acts as a marker only in front of `action` at the start of a
file, as `new` and `delete` do after a parameter list.

7.13.1 **Forms.** A private action is a change action (§7.12.2–§7.12.3):
it has an optional `when`, moves and field edits. `private` together with
`new` or `delete` is reserved (`E0900 not-yet-supported`, construct
`private new` / `private delete`, at the marker). Private actions follow
every rule of §7.12 for their own body, file name and place (§7.12.9).

7.13.2 **Calls.** A change action's body (public or private) may contain
**calls** `name(arg, ...)`, one body member each. A call names a private
action of the same entity, without the entity prefix (`E0228
unknown-action`, at the name, with a `fix` to the closest private action
name as in §5.2). Naming a public action is `E0229 calls-public-action`, at
the name: a public action is a step, and steps do not nest. Arguments are
the caller's parameters (§7.12.1, `E0225`) and match the callee's
parameters by position: the count must be equal (`E0230
argument-count`, at the call, with the callee's count in `expected`), and
each argument's type must be the parameter's type (`E0226`). A `new` body
cannot contain calls yet (`E0900`, construct `call in new action`).

7.13.3 **Expansion: a call is pasted in, not run in sequence.** The
**expansion** of a change action is its own moves and field edits plus the
expansions of the actions it calls, with each callee's parameters replaced
by the call's arguments, written in body order with each call replaced by
its callee's expansion. Its guard is the conjunction of its own `when` and
the guards of the expansions it calls. A public action's step (§7.12.5) is
its expansion: every guard and every move source reads the state **before**
the public action, and all moves of the expansion fire at once. There is no
state "after" a private action.

The rules that §7.12.3 states for one action apply to the whole expansion:
a dimension moves at most once and a field is edited at most once (`E0222`,
at the second one in expansion order; when it lies inside a callee, at the
call that brings it in, with the first one in `related`), and no `when` in
the expansion mentions a dimension that the expansion moves (`E0207`, at the
`is` atom when it is in the caller's own `when`, otherwise at the call that
brings it in). Because of these rules the order of moves and calls in a body
does not change the step. **[Lean]**

7.13.4 **No recursion.** The calls of an entity's actions must not form a
cycle (`E0231 recursive-action`). Each group of actions that call each other
in cycles is reported once: with a shortest cycle through the group's first
action in action order (calls tried in body order), at that action's call on
the cycle, with the other calls of the cycle in `related`. Without cycles
the expansion is finite. **[Lean]** An action on a cycle, and every action
that calls one, is not expanded and not checked further.

7.13.5 **Checking.** The model checker (§7.6–§7.9) sees only the public
change actions, each as its expansion, tried in action order (§7.12.8;
private actions are skipped). Private actions get no `W0302`. A private
action that no public action's expansion includes is `W0303
unused-private-action`, at the action's name after the dot. In an `E0300`
counterexample, a move that a callee wrote carries `"via"`: the dotted names
of the private actions from the public action down to the one that wrote the
move (`["Order.stopFulfillment"]`). Moves are listed in expansion order. A path
never contains a private action as a step.

7.13.6 **Errors in callees.** A call to a private action whose header or
body has an error (an expansion error of §7.13.3 included) is not checked
for `E0222` or `E0207`, and the caller is not model-checked; the root error
is reported in the callee's file. A call that names an action whose file
exists but did not parse, or a reserved `private new` / `private delete`
action, reports nothing.

7.14 **Owned lines and action logic (decided 2026-11-30, E5; not
implemented).** An entity can own a list of **lines** that have their own
state dimensions, and an action can change them: one line by its key, or
every line with `for each`. Bodies get `if` on state tags, and guards,
`if` conditions and invariants get the quantifiers `all`, `any` and `no`.
Every action is still one atomic step (§7.5) that always ends: there is no
`while`, no recursion (§7.13.4), and `for each` runs only over an owned
list.

```
// sales/OrderLine.entia
value OrderLine {
    lineId: String key,
    quantity: Int,
    status: state { Open {}, Picked {}, Shipped {}, Cancelled {}, },
}

// sales/Order.entia
entity Order {
    lines: List<OrderLine>,
    lifecycle: state { Draft {}, Confirmed {}, Closed {}, },
    fulfillment: state { Pending {}, Shipped {}, },
    invariant shippedMeansLinesDone {
        fulfillment is Shipped implies all lines.status is Shipped | Cancelled,
    },
}

// sales/Order.pickLine.entia
action Order.pickLine(lineId: String) when lifecycle is Confirmed {
    lines[lineId].status: Open -> Picked,
}

// sales/Order.ship.entia
action Order.ship() when lifecycle is Confirmed and no lines.status is Open {
    for each line in lines {
        line.status: Picked -> Shipped,
    },
    fulfillment: Pending -> Shipped,
}
```

7.14.1 **Line types.** A `value` that declares one or more state dimensions
is a **line type**. Its dimensions follow §6.1 and §7.1–§7.2 (`E0203`,
`E0204`, `E0217`); invariants inside a value are reserved (`E0900`,
construct `invariant in value`). A line type has exactly one field marked
`key`, of type `String`, `Int` or `Date`; keys are unique within one list
(§7.15.1). A missing key (at the value's name), a second key (at the second
`key`), a key of another type, or `key` on a field of an entity or of a
value without dimensions is `E0233 invalid-key`, at `key` unless stated.
A line type may only be the element type of a `List` field declared
directly in an entity, called an **owned list**, or the type of an action
parameter (§7.14.3). Any other use (a field of a value, `Option<T>`, a
`List` inside a value or a line, a state-carried field) is `E0232
misplaced-line-type`, at the type name. Lines embed in the entity's
document (CONTEXT "Persistence"): an owned list is part of its entity, not a
set of references. A line's **tag** is the tuple of its dimensions' states,
in dimension order. Lines that need their own lifecycle across entities are
entities, and nested sub-machines stay reserved (§7.11).

7.14.2 **Reading line tags.** A line's dimension is never read with a plain
`is` atom at the entity level (`E0205`). Lines are read through the
quantifiers of §7.14.5, and inside a `for each` through the loop name
(§7.14.4).

7.14.3 **One line, by key.** A change action's body may contain
**line members** that address one line of an owned list by a parameter of
the key's type (`E0226` otherwise):

- `lines[p].d: S -> T [supplies]` moves dimension `d` of that line, like a
  move (§7.12.3) on the line's dimensions and state fields (`E0205`,
  `E0206`, `E0222`, `E0223`, `E0224`).
- `lines[p].f = q` sets the line's top-level field `f` (§7.12.2 rules).

The list must be an owned list of the entity (`E0224`). All line members of
one list in one action use the same key parameter (`E0234
several-lines-addressed`, at the second key, with the first in `related`);
to change several lines, use `for each`. The action succeeds only if a line
with that key exists (otherwise it fails with `NotFound`, §7.15.1) and every
moved dimension of that line is in one of its move's sources (otherwise
`NotEnabled`).

`lines.append(p)` takes a parameter of the line type; the new line starts
in the first listed state of every line dimension, and if one of those
states carries fields, the append is `E0223` (supplying them at an append
is reserved, `E0900`, construct `append with states`). An existing key
makes the action fail with `DuplicateKey`. On an owned list,
`lines.remove(p)` takes a parameter of the key's type and removes the line
with that key in whatever state it is (`NotFound` when there is none).

In one action, an owned list gets at most one of: line members, one
`append`, one `remove`, one `for each` (`E0222`, at the second).

7.14.4 **`for each`.** The member `for each line in lines [where c] {
members }` changes every line of an owned list. `line` is a new lowerName
for the current line (`E0221` when it equals a parameter). Its members are:

- `line.d: S -> T [supplies]`: a move of the line's dimension. Inside
  `for each` a move is a filter, not a requirement: a line whose tag for
  `d` is not in `S` is left as it is. A dimension may have several moves
  when their source sets are disjoint (`E0222` when they overlap), so
  `line.status: Picked -> Shipped, line.status: Open -> Cancelled,` is one
  mapping.
- `line.f = p`: sets a field of the line.
- `if` (§7.14.6) and `fail` (§7.15.2).

Anything else inside `for each` (entity moves and edits, line members by
key, list edits, calls, a nested `for each`) is `E0235
not-allowed-in-for-each`, at the member. `where c` is short for wrapping
the members in `if c { ... }`. Conditions may read `line.d is S` and the
entity's tags. Every line is changed independently, from the state before
the step; an empty list changes nothing. **[Lean]**

7.14.5 **Quantifiers.** `all lines.d is S`, `any lines.d is S` and
`no lines.d is S` are atoms (§7.7) usable in `when`, `if` conditions and
invariants. `all` holds on an empty list, `any` does not, `no` is `not any`.
`lines` must be an owned list (`E0224`), `d` and `S` follow §7.3. `E0207`
does not apply to quantifiers: `when no lines.status is Open` together with
a `for each` that moves line statuses is the intended use.

7.14.6 **`if`.** The body member `if c { members } [else if c2 { ... }]
[else { members }]` is allowed in change actions (public and private) and
inside `for each`. Its conditions are tag expressions with quantifiers and
read the state before the step, so unlike `when` they may mention
dimensions the action moves (`E0207` does not apply): `if` chooses which
changes happen. The rules of §7.12.3 apply along each branch path: a
dimension moved in a branch and outside it, or in two nested branches, is
`E0222`. Calls inside `if` are reserved (`E0900`, construct `call in if`).
Conditions on data (`quantity > 0`) wait for expressions (`E0900`, construct
`expression`); the checker will then treat both branches as possible
(§7.10). An action with `if` behaves as a set of **variants**, one per
branch path, each with the guard `when ∧ path conditions`; exactly one
variant applies in any state. **[Lean]**

7.14.7 **Checking.** The abstract state (§7.4) gets, per owned list, a
**capped count** per line tag: none, one, or many (two or more). New
entities start with every owned list empty, except that a `new` action that
sets an owned list from a parameter starts it with its lines in the start
tag in any of the three counts. A line member by key moves one line of any
tag that its move sources allow (so many can become one or stay many);
`append` adds one line in the start tag; `remove` takes away one line of
any tag; a `for each` maps every count exactly. The quantifiers read the
counts exactly. This is a simulation of the real lists, so the checker stays
sound: it never accepts a program that a real run can violate. **[Lean]**
The counts make the abstract state finite (per list, 3 to the power of the
number of line tags), but a counterexample can be spurious: it may need a
history that no real run with that many lines has. An `E0300` whose path
touches an owned list carries `"approximate": true`; replaying it with real
lines is a later step. In `found`, each owned list shows its nonzero counts
(`lines: status is Picked ×1, status is Shipped ×2+`). In `path`, a move of
lines is `{ "list", "dimension", "from", "to", "lines": "one" | "each" }`.
`W0301` also reports line states that no reachable count reaches.

7.15 **Failure (decided 2026-11-30, E5; not implemented).** An action
either **succeeds**, making all its changes as one step, or **fails**,
making no change at all and returning one failure to its caller (a command,
a later milestone, gets it as a typed result). A failed action is not a
step.

7.15.1 **Built-in failures.** Every change and delete action can fail with
`NotEnabled` (its `when` is false, or a moved dimension is in none of its
move's sources), and an action with line members, `append` or `remove`
with `NotFound { key }` or `DuplicateKey { key }` (§7.14.3). Built-in
failures are never declared or raised by hand; declaring one is `E0239
reserved-failure-name`. A `when` guard is what a client can show before
trying (a disabled button with its reason); explicit failures are known
only by trying.

7.15.2 **`fail`.** The body member `fail Name [{ field: value, }]` makes the
action fail with the failure `Name` (an UpperName). It is meant inside `if`
and `for each`; a `fail` that every run of the action reaches makes the
action dead (`W0302`). Inside `for each`, the action fails if any line
reaches a `fail` (with the first such line in list order). A payload
value is a parameter, or inside `for each` a field of the line
(`line.lineId`). Every `fail` of the same name in one action, its callees
included, has the same payload field names and types (`E0237
failure-shape-mismatch`, at the second, with the first in `related`). A
`fail` in a private action makes the public action that calls it fail.
`fail` in a `new` action is reserved (`E0900`, construct `fail in new`).

7.15.3 **Declared failures.** An action lists the failures it can raise
after its parameters: `action Order.ship() fails LineNotReady | NoLines
when ... { ... }`. A `fail` whose name is not listed, its callees'
failures included, is `E0238 undeclared-failure` (at the `fail`, or at the
call that brings it in, with a `fix` that adds the name); a listed failure
that nothing raises is `W0304 unused-failure`. `fails` is a marker, not a
keyword, like `new` (§3). (Niklas, 2026-11-30: failures are listed in the
header rather than inferred from the body, so a new failure is a visible
change to the action's contract.)

7.15.4 **Checking.** A variant (§7.14.6) whose branch path reaches `fail`
is not a step. A `fail` inside `for each` under a condition `c` on the line
makes the action fail exactly when `any` line satisfies `c`, so the step
requires `no` line to satisfy it, which the counts read exactly (§7.14.5).
Counterexample paths contain only successful steps.

## 8. Formatting

8.1 `entia format <path>...` rewrites each `.entia` file (directories are
walked) into the single canonical layout; `--check` changes nothing and lists
the files that are not canonical. A file with lexical or syntax diagnostics
is not formatted: its diagnostics are printed instead. Exit code 0 when every
file is (now) canonical, 1 when `--check` found a file to change or a file
has errors, 2 on usage or I/O errors.

8.2 Layout rules:
- Four-space indentation per brace level; `\n` line endings; no trailing
  whitespace; the file ends with exactly one newline.
- Multi-line constructs: a declaration with a body (an action's header
  includes its parameters, marker and `when` guard), a state dimension, a
  `transitions` block, and an invariant open `{` at the end of their header
  line, put each member on its own line ending with `,`, and close with `}`
  on its own line (followed by `,` when the construct is itself a member).
  An empty body is written `{}`. A `delete` action has no body and is one
  line.
- One-line constructs: a field, a type, a parameter list, a state
  (`Placed { placement: Placement, }`, or `Draft {}` without fields), a
  transition (its `when` guard included), a move or start state with its
  supplied fields (`lifecycle: Placed -> Confirmed { confirmedBy: by, }`), a
  field edit, and a tag expression are written on one line.
- Spacing inside a line: one space between tokens, except none before `,`
  `:` `)` `<` `>` `.`, none after `(` `<` `.`, none before a `(` that follows
  a name (`Order.confirm(by: User)`, `lines.append(line)`; `not (a is B)`
  keeps its space), and none inside `{}` or `()`. The trailing comma of a
  parameter list is dropped (§3.2.1).
- Entity members are ordered fields, state dimensions, `transitions`,
  invariants (§3.1), keeping source order within each group, with one blank
  line between non-empty groups. There are no other blank lines.
- Parentheses in tag expressions are kept as written.

8.3 Comments are kept. A comment on its own line stays before the member that
follows it and moves with it; at the end of a body it stays at the end. A
comment after a member's `,`, or after a header's `{`, on the same line stays
there. A comment anywhere inside a one-line construct, or inside a header
before its `{`, is moved to its own line before that construct.

8.4 Formatting is idempotent, and the formatted file parses to the same
declaration, members (up to the reordering of §8.2), and comments. These are
tested properties (PLAN.md: parser and formatter are tested, not proved).

## 9. Not yet supported

Any declaration of a reserved kind (`function`, `query`, `command`, `job`,
`event`, `screen`, `component`, `permission`), and any entity clause `in`,
`rule`, `scope`, `audit`, or action clause `requires` / `where` (written
after the parameter list), is reported as `E0900 not-yet-supported` with the
construct's name, at its keyword. The parser skips the construct and
continues: a reserved-kind declaration up to its closing `}`; an entity
clause up to the next `,` or `}` at the same depth; an action clause up to
the next `{`, `when`, `requires`, or `where`, or a `new` or `delete` marker,
at the same depth (the action itself is still checked). `private` together
with `new` or `delete` (at that marker) and a call in a `new` body (at its
name) are `E0900` as well (§7.13.1, §7.13.2); such a call is not checked. Inside a
`transitions` block (E0220) the same clauses are skipped silently. Names
declared by reserved kinds are not reported as unknown when used.

## 10. Diagnostics

10.1 `entia check <dir> --format json` writes one JSON object to stdout:

```json
{
  "verdict": "accepted",
  "diagnostics": [
    {
      "code": "E0201",
      "name": "unknown-type",
      "severity": "error",
      "message": "unknown type `Custmer`",
      "file": "Order.entia",
      "span": { "start": { "line": 3, "column": 15 }, "end": { "line": 3, "column": 23 } },
      "expected": "a built-in type, value, or entity",
      "found": "Custmer",
      "fix": { "title": "replace with `Customer`", "edits": [ { "span": "...", "text": "Customer" } ] },
      "related": [],
      "path": []
    }
  ]
}
```

- `verdict` is `"rejected"` when any diagnostic has severity `"error"`,
  otherwise `"accepted"`.
- `file` is relative to `<dir>`, using `/` separators.
- `expected`, `found`, `fix`, `related`, `path` are optional. `path` is the
  counterexample for `E0300`: a list of steps `{ "action", "moves": [ {
  "dimension", "from", "to", "via" } ] }` (§7.8.1; `from` is absent in the
  moves of a creating `new` action; `via` is present only on a move a
  private action wrote, §7.13.5).
- `fix` is `{ "title", "edits": [ { "span", "text" } ], "files": [ {
  "file", "text" } ] }`: replacing each span (in the diagnostic's file) by
  its text and creating each file (its path relative to `<dir>`, `/`
  separated; it must not exist yet) with its text applies the fix. `files`
  is omitted when empty.
- `related` is a list of `{ "file", "span", "message" }`, for example the
  first occurrence of a duplicate name.
- Files are processed in path order: byte order of the relative,
  `/`-separated path.
- Diagnostics are ordered by file, then line, then column. Cascades are
  collapsed: a diagnostic caused only by an earlier one (for example, uses of
  a declaration that failed to parse) is not reported.

10.2 The process exits 0 when the verdict is accepted, 1 when rejected, 2 on
usage or I/O errors.

10.4 `entia fix <dir>` applies the fixes of the `E0220` diagnostics of the
program under `<dir>` (the migration of §7.12.6; other fixes are guesses
and stay manual). It writes nothing and exits 2 when a file it would create
already exists; otherwise it applies every such fix, prints each file it
changed or created, and exits 0. Running `entia check` afterwards may
report new diagnostics (for example `E0300` with a different path, §7.12.6).

10.3 Codes are stable: a code, once published, never changes meaning.

| Code | Name | Section | Milestone |
| --- | --- | --- | --- |
| E0001 | unexpected-character | 2.3, 2.7 | E0 |
| E0002 | unterminated-string | 2.5 | E0 |
| E0003 | malformed-number | 2.5 | E0 |
| E0004 | invalid-encoding | 1.1 | E0 |
| E0005 | invalid-escape | 2.5 | E0 |
| E0100 | unexpected-token | 3.3 | E1 |
| E0101 | missing-trailing-comma | 3 | E1 |
| E0200 | duplicate-declaration | 6.1 | E1 |
| E0201 | unknown-type | 5.2 | E1 |
| E0202 | duplicate-field | 6.1 | E1 |
| E0203 | duplicate-state | 6.1 | E1 |
| E0204 | duplicate-dimension | 6.1 | E1 |
| E0205 | unknown-dimension | 7.3 | E1 |
| E0206 | unknown-state | 7.3 | E1 |
| E0207 | guard-mentions-moved-dimension | 7.12.3 | E1 (renamed in E3) |
| E0208 | recursive-value | 5.3 | E1 |
| E0209 | wrong-type-arity | 5.2 | E1 |
| E0211 | invalid-unique | 5.4 | E1 |
| E0212 | one-declaration-per-file | 1.3 | E1 |
| E0213 | file-name-mismatch | 1.3 | E1 |
| E0214 | duplicate-transitions-block | 3.2 | retired in E3 |
| E0215 | reserved-field-name | 4.3 | E1 |
| E0216 | duplicate-invariant | 6.1 | E1 |
| E0217 | empty-dimension | 7.1 | E1 |
| E0218 | unknown-entity | 7.12.9 | E3 |
| E0219 | action-not-beside-entity | 7.12.9 | E3 |
| E0220 | transitions-removed | 7.12.6 | E3 |
| E0221 | duplicate-parameter | 7.12.1 | E3 |
| E0222 | conflicting-change | 7.12.3, 7.12.4 | E3 |
| E0223 | missing-field | 7.12.3, 7.12.4 | E3 |
| E0224 | unknown-field | 7.12.2–7.12.4 | E3 |
| E0225 | unknown-parameter | 7.12.1 | E3 |
| E0226 | type-mismatch | 7.12.2–7.12.4 | E3 |
| E0227 | unknown-operation | 7.12.2 | E3 |
| E0228 | unknown-action | 7.13.2 | E4 |
| E0229 | calls-public-action | 7.13.2 | E4 |
| E0230 | argument-count | 7.13.2 | E4 |
| E0231 | recursive-action | 7.13.4 | E4 |
| E0232 | misplaced-line-type | 7.14.1 | E5 (proposed) |
| E0233 | invalid-key | 7.14.1 | E5 (proposed) |
| E0234 | several-lines-addressed | 7.14.3 | E5 (proposed) |
| E0235 | not-allowed-in-for-each | 7.14.4 | E5 (proposed) |
| E0236 | reserved-failure-name | 7.15.1 | E5 (proposed) |
| E0237 | failure-shape-mismatch | 7.15.2 | E5 (proposed) |
| E0238 | undeclared-failure | 7.15.3 | E5 (proposed) |
| E0300 | invariant-violated | 7.8 | E2 |
| W0301 | unreachable-state | 7.9 | E2 |
| W0302 | dead-action | 7.9 | E2 (transitions until E3) |
| W0303 | unused-private-action | 7.13.5 | E4 |
| W0304 | unused-failure | 7.15.3 | E5 (proposed) |
| E0900 | not-yet-supported | 9 | E1 |
| E0999 | not-yet-implemented | — | retired in E1 |

`E0999` was a placeholder emitted by the E0 implementation after lexing
succeeded. It was retired in E1 and is never reused. `E0214` was retired in
E3 with the `transitions` block. `E0207` and `W0302` kept their meaning
(a guard may not constrain what the step moves; a step that can never fire)
and were renamed when actions replaced transitions.

## 11. Entia Core IR v2 (entities fragment)

The surface language elaborates into Core; proofs and the Lean reference
interpreter target Core, so they survive surface churn. Core contains only
what the entities track needs. It is defined identically in `proofs/Entia/Core/`
(Lean) and serialized as JSON by the Rust front end (E2). Core v1 (E3)
replaced v0's transitions with actions and added creations; Core v2 (E4)
added `private` and `calls` to actions.

```
Type      ::= Bool | Int | Decimal | String | Date | Instant
            | List Type | Option Type | ValueRef Name | EntityRef Name
Field     ::= (name : Name, type : Type)
ValueDecl ::= (name : Name, fields : [Field])
State     ::= (name : Name, fields : [Field])
Dimension ::= (name : Name, states : [State])          -- states nonempty; head is the default start
TagExpr   ::= Is DimIndex [StateIndex] | Not TagExpr | And TagExpr TagExpr
            | Or TagExpr TagExpr | Lit Bool
Move      ::= (dim : DimIndex, sources : [StateIndex], target : StateIndex)
Action    ::= (name : Name, delete : Bool, private : Bool, moves : [Move],
               guard : TagExpr, calls : [ActionIndex])    -- as written
Create    ::= (name : Name, start : [StateIndex])      -- one start state per dimension
EntityDecl::= (name : Name, fields : [Field], dims : [Dimension],
               creates : [Create], actions : [Action], invariants : [(Name, TagExpr)])
Program   ::= (values : [ValueDecl], entities : [EntityDecl])
```

Elaboration: `implies` becomes `Or (Not a) b`; a missing `when` becomes
`Lit true`; names in tag expressions, moves and start states are resolved to
indices; a `List<E>` of an entity type `E` becomes `List (EntityRef E)`.
`creates` holds the entity's `new` actions and `actions` its change and
delete actions (`delete` true), each in action order (§7.12.8), named
without the entity prefix. A `Create`'s `start` gives every dimension its
start state (§7.12.4). Moves keep source order. Field edits, supplied fields
and parameters are checked by the front end and are not part of Core v1;
they join Core with expressions. An `Action` is the action as written: its
own moves and guard, and in `calls` the private actions it calls, as indices
into the entity's `actions`, in body order (§7.13.2; delete actions have
none). The **flattened entity** has one action per public action, in order:
its expansion (§7.13.3), which is its own moves followed by the expansions
of its callees in call order, with the conjunction of all guards. The step
relation, reachability and the model checker (§7.5–§7.9) are defined on the
flattened entity (in Lean: `PAction`, `expandCalls`, `flatten`,
`EntityDecl.withPrivate` in `proofs/Entia/Core/Private.lean`; `Action` there
is a step of the flattened entity). The initial abstract states (§7.6) are the
`start`s of `creates`, or the all-zero state when `creates` is empty.

11.1 **JSON form.** `entia core <dir>` prints the Core program of an
accepted program (exit 0), or the diagnostics as text (exit 1). Objects use
the field names above (`Field.type` for its type); a `Type` is one of the
strings `"bool" "int" "decimal" "string" "date" "instant"` or an object
`{"list": T}`, `{"option": T}`, `{"valueRef": name}`, `{"entityRef": name}`;
a `TagExpr` is `{"is": [d, [s, ...]]}`, `{"not": e}`, `{"and": [a, b]}`,
`{"or": [a, b]}`, or `{"lit": b}`. An action is `{"name", "delete",
"private", "moves", "guard", "calls"}`. Indices are 0-based. Values and entities
appear in file path order.

An external model checker (`entia --model-checker "<command>" check ...`)
reads this JSON on stdin and prints a JSON array with one object per entity,
in order: `{"violations": [{"invariant": i, "start": c, "path": [k, ...]}],
"unreachable": [[d, s], ...], "dead": [k, ...]}`, where `c` indexes the
initial states (the `creates`, or 0 for the all-zero state) and `k` are
indices into `actions` as written; paths and `dead` name public actions
only. `entia` validates the result (indices in range, no private action,
each path a run of enabled expansions of public change actions from the
named initial state ending in a violating state) and renders the diagnostics of §7.8–§7.9 from it, so both
implementations produce identical reports. `proofs/Main.lean` (`entia-ref`)
is the Lean reference implementation of this interface.

Private actions (§7.13), proved in `proofs/Entia/Core/Private.lean`:
- `fire_perm`, `moves_all_perm`: without a dimension moved twice, the order
  of moves (and so of calls) does not change the step.
- `expand_stable`, `expand_total`: without call cycles, expansion is finite.
- `step_iff`: every step of the flattened entity is the expansion of a
  public change action, so `check_sound`, `check_complete` and
  `counterexample_valid` apply to entities with private actions unchanged.

Theorem statements (all proved; see `proofs/Entia/Core/StateGraph.lean` and
`proofs/Entia/Core/Check.lean`):
- `step_preserves_wf`: a step from a well-formed abstract state yields a
  well-formed abstract state; `initial_wf`: so is every initial state.
- `check_complete`: an invariant the checker does not report holds in every
  reachable abstract state.
- `check_sound`: if the checker accepts an entity, every invariant holds in
  every reachable abstract state.
- `counterexample_valid`: every counterexample the checker returns starts in
  an initial state and is a path of enabled change actions ending in a state
  that violates the named invariant, and no path of declared change actions
  from any initial state reaches a violating state in fewer steps.
