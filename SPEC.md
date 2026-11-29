# Entia Language Specification — v0 (entities track)

Status: v0, milestone E2. Covers the **entities track** only: `value` and
`entity` declarations, fields and types, state dimensions with state-carried
fields, transitions with cross-dimension guards, and invariants over state
tags. Every other kind is reserved and rejected with `E0900` (see §9).

This document is normative. Words "must", "must not", "may" are used in their
RFC 2119 sense. Each rule that a checker enforces names the diagnostic code it
produces. Every rule has at least one conformance case in `conformance/`.
Sections marked **[Lean]** have a theorem statement in `proofs/`.

Milestones referenced below: **E0** groundwork (this spec, lexer, harness,
Lean Core v0), **E1** parse + format + type-check values and entities, **E2**
state model checker with counterexample paths.

---

## 1. Source files

1.1 Source files use the extension `.entia` and are UTF-8 encoded. A byte
sequence that is not valid UTF-8 is `E0004 invalid-encoding`.

1.2 A program is a directory tree of source files. `entia check <dir>` checks
every `.entia` file under `<dir>`.

1.3 One thing per file: a file must contain exactly one top-level declaration
(`E0212 one-declaration-per-file`). The declared name must equal the file name
without extension (`E0213 file-name-mismatch`, at the declared name); for an
action the declared name is its dotted name `Entity.name` (§7.12.7). Path is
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
`value entity state transitions invariant when is not and or implies unique
true false` and, reserved for later kinds and clauses:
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

2.6 **Punctuation**: `{ } ( ) < > , : . | -> ==`.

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
declaration   = value_decl | entity_decl ;

value_decl    = "value" UpperName "{" { field "," } "}" ;
entity_decl   = "entity" UpperName "{" { entity_member "," } "}" ;
entity_member = field | state_dim | transitions | invariant ;

field         = lowerName ":" type [ "unique" ] ;
type          = UpperName [ "<" type { "," type } ">" ] ;

state_dim     = lowerName ":" "state" "{" { state_case "," } "}" ;
state_case    = UpperName "{" { field "," } "}" ;

transitions   = "transitions" "{" { transition "," } "}" ;
transition    = lowerName ":" state_set "->" UpperName [ "when" tag_expr ] ;
                (* `requires` / `where` clauses parse as E0900, §9 *)
state_set     = UpperName { "|" UpperName } ;

invariant     = "invariant" lowerName "{" tag_expr "," "}" ;

tag_expr      = implies_expr ;
implies_expr  = or_expr [ "implies" implies_expr ] ;      (* right-assoc *)
or_expr       = and_expr { "or" and_expr } ;
and_expr      = unary { "and" unary } ;
unary         = "not" unary | atom ;
atom          = lowerName "is" state_set | "true" | "false"
              | "(" tag_expr ")" ;
```

3.0 A state dimension is written like a field whose type is a `state { ... }`
block (`lifecycle: state { Draft {}, Placed {}, }`): a dimension is a property
of the entity whose value is one of its states. A member that starts with
`name :` is a state dimension when the next token is `state`, otherwise a
field.

3.1 Members of an entity may appear in any order; the formatter writes them
in the order fields, state dimensions, transitions, invariants.

3.2 An entity has at most one `transitions` block (`E0214
duplicate-transitions-block`).

3.3 A syntax error is `E0100 unexpected-token` with `expected` and `found`,
reported at the unexpected token (or at the end of the file). The parser is
error-tolerant: it recovers at the next `,` or `}` at the same nesting depth
and continues. One syntax error is reported per member; a member (field,
state dimension, state, transition, invariant) that contains a syntax error is
dropped from all later checks. Tokens that the lexer already reported (§2.7)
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

## 7. State dimensions, transitions, invariants

7.1 An entity has zero or more **state dimensions**. Each dimension has one
or more **states** (`E0217 empty-dimension`). The **first listed state is the
initial state** of the dimension.

7.2 Each state carries its own fields. A state's fields exist only while the
entity is in that state; reading them requires matching the state (enforced
when expressions arrive). Fields with the same name and type in the source
and target state of a transition carry forward automatically; the others are
supplied by whatever performs the transition (commands, a later milestone).

7.3 A **transition** `d: A | B -> C when g` belongs to dimension `d`
(`E0205 unknown-dimension`). Every state in the source set and the target
must be a state of `d` (`E0206 unknown-state`). A transition from a state to
itself is allowed. The guard `g` must not mention `d` itself (`E0207
guard-mentions-own-dimension`, at the dimension name in the `is` atom): the
source set already constrains `d`. An `is` atom in a guard or an invariant
names a dimension of the entity (`E0205`) and states of that dimension
(`E0206`). `E0205` and `E0206` are reported at the unknown name, with a `fix`
to the closest name as in §5.2; the states of an unknown dimension are not
checked.

7.4 **Abstract state.** The abstract state of an entity is a tuple holding
one state tag per dimension. Field data is not part of it. **[Lean]**

7.5 **Step relation.** A transition `d: S -> t when g` is **enabled** in
abstract state σ when σ(d) ∈ S and g holds in σ. Firing it yields σ with
σ(d) := t. Exactly one transition fires per step. **[Lean]**

7.6 **Reachability.** The initial abstract state maps every dimension to its
initial state. The reachable states are the closure of the initial state
under the step relation. **[Lean]**

7.7 **Tag expressions** are evaluated over an abstract state: `d is S` holds
when σ(d) ∈ S; `not`, `and`, `or`, `implies` have their classical meaning.
**[Lean]**

7.8 **Invariants.** Every invariant must hold in every reachable abstract
state. If one does not, the program is rejected with `E0300
invariant-violated`, reported at the invariant's name, which carries a
**counterexample**: a shortest sequence of transitions from the initial state
to a violating state, each step listed as `dimension: From -> To`, plus the
violating state. **[Lean]** The counterexample is deterministic: it is the
first violating path found by breadth-first search from the initial state that
tries transitions in declaration order. Each violated invariant is reported
once, in declaration order. Soundness
theorem: the checker accepts only when no reachable state violates any
invariant; every reported counterexample is a real path under §7.5.

7.8.1 The checks of §7.8 and §7.9 run only on a program for which the
earlier checks (§1–§7.3) report no error. Warnings are reported whether or not
an invariant is violated. An `E0300` diagnostic has the counterexample in
`path` (empty when the initial state violates the invariant), the violating
state in `found` (`dimension is State`, joined by `, `), and `expected` "holds
in every reachable state".

7.9 Warnings (do not reject): a state that occurs in no reachable abstract
state (`W0301 unreachable-state`, at the state's name); a transition that is
enabled in no reachable abstract state (`W0302 dead-transition`, at the
transition's dimension name).

7.10 Data guards (`where`, preconditions) arrive with actions (§7.12). They will be
over-approximated as "may be true" in the abstraction, which keeps §7.8 sound
(a counterexample may then be spurious, never a missed violation).

7.11 Nested sub-machines (dimensions inside states) are reserved
(`E0900`).

7.12 **Actions (decided 2026-11-29; replaces the `transitions` block in
E3).** Until E3, §3 and §7.3–§7.9 apply as written. From E3:

7.12.1 Every mutation of an entity, its construction and its deletion
included, is an **action**: a top-level declaration, one per file, in one of
three forms:

```
action Entity.name(params) [when tag_expr] { member, }   // change
action Entity.name(params) new { member, }               // creation
action Entity.name(params) delete [when tag_expr]        // deletion
```

An action's file sits next to its entity's file (§7.12.7), so an action is
always declared in its entity's group (group = top-level folder, CONTEXT
"Groups"). Action names are unique per entity
across all three forms. Commands create, mutate and delete entities only by
calling actions; they never assign fields. `action` is a reserved keyword
from E3; `new` and `delete` are keywords only in the marker position after
the parameter list.

7.12.2 Members of a change action's body are **tag moves** `d: A | B -> C
[{ field: param, }]` and **field edits** (assignment, list append/remove,
setting an Option; expressions arrive with functions). An action has at most
one move per dimension. Fields of the target state that have the same name
and type in every source state carry forward; the others must be supplied in
the move. The `when` guard must not mention a dimension the action moves.

7.12.3 Step relation: a change action is enabled in σ when σ(d) ∈ S_d for
every dimension d it moves and its `when` holds in σ; firing sets every
moved dimension to its target at once. A change action with no moves leaves
σ unchanged. §7.6–§7.9 then apply with "action" for "transition"; a
counterexample step names the action and its moves. `where` data
preconditions belong to actions and are over-approximated as in §7.10.

7.12.4 A `new` action constructs an entity. Its body sets every top-level
field and may choose the start state of each dimension (`d: State { field:
param, }`); a dimension it does not mention starts in its first listed
state. It has no `when` guard (there is no prior state). Commands never
construct entities otherwise. The initial abstract states of §7.6 are the
start states of the entity's `new` actions (with none declared, the first
listed states). Loading a stored entity is runtime hydration: it writes the
stored properties directly and is not an action.

7.12.5 A `delete` action removes the entity and has no body. It is enabled
in σ when its `when` holds (always, without one) and has no successor
state, so it cannot break a tag invariant; it is still subject to §7.9
(`W0302` when it is enabled in no reachable state). What happens to
references to a deleted entity is decided when references are specified.

7.12.6 The `transitions` block is removed in E3 (a diagnostic with a fix
rewrites it into change actions).

7.12.7 **Action files (decided 2026-11-29).** An action's file is named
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
  entity name, with a `fix` to the closest entity name as in §5.2).
- The entity's file is in the same directory as the action's file
  (`E0219 action-not-beside-entity`, at the entity name, with the entity's
  file in `related` and the required path in `expected`). This rule implies
  the group rule of §7.12.1.

Since every action of an entity lives in one directory under a name made of
the entity name and the action name, action names are unique per entity by
construction; the language server lists an entity's actions as the files
`Entity.*.entia` beside it.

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
- Multi-line constructs: a declaration, a state dimension, a `transitions`
  block, and an invariant open `{` at the end of their header line, put each
  member on its own line ending with `,`, and close with `}` on its own line
  (followed by `,` when the construct is itself a member). An empty body is
  written `{}`.
- One-line constructs: a field, a type, a state (`Placed { placement:
  Placement, }`, or `Draft {}` without fields), a transition (its `when`
  guard included), and a tag expression are written on one line.
- Spacing inside a line: one space between tokens, except none before `,`
  `:` `)` `<` `>`, none after `(` `<`, and none inside `{}`.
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
`rule`, `scope`, `audit`, or transition clause `requires` / `where`, is
reported as `E0900 not-yet-supported` with the construct's name, at its
keyword. The parser skips the construct and continues: a reserved-kind
declaration up to its closing `}`; an entity clause up to the next `,` or `}`
at the same depth; a transition clause up to the next `,`, `}`, `when`,
`requires`, or `where` at the same depth (the transition itself is still
checked). Names declared by reserved kinds are not reported as unknown when
used.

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
  counterexample for `E0300`: a list of `{ "dimension", "from", "to" }`.
- `fix` is `{ "title", "edits": [ { "span", "text" } ] }`: replacing each
  span (in the diagnostic's file) by its text applies the fix.
- `related` is a list of `{ "file", "span", "message" }`, for example the
  first occurrence of a duplicate name.
- Files are processed in path order: byte order of the relative,
  `/`-separated path.
- Diagnostics are ordered by file, then line, then column. Cascades are
  collapsed: a diagnostic caused only by an earlier one (for example, uses of
  a declaration that failed to parse) is not reported.

10.2 The process exits 0 when the verdict is accepted, 1 when rejected, 2 on
usage or I/O errors.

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
| E0207 | guard-mentions-own-dimension | 7.3 | E1 |
| E0208 | recursive-value | 5.3 | E1 |
| E0209 | wrong-type-arity | 5.2 | E1 |
| E0211 | invalid-unique | 5.4 | E1 |
| E0212 | one-declaration-per-file | 1.3 | E1 |
| E0213 | file-name-mismatch | 1.3 | E1 |
| E0214 | duplicate-transitions-block | 3.2 | E1 |
| E0215 | reserved-field-name | 4.3 | E1 |
| E0216 | duplicate-invariant | 6.1 | E1 |
| E0217 | empty-dimension | 7.1 | E1 |
| E0218 | unknown-entity | 7.12.7 | E3 |
| E0219 | action-not-beside-entity | 7.12.7 | E3 |
| E0300 | invariant-violated | 7.8 | E2 |
| W0301 | unreachable-state | 7.9 | E2 |
| W0302 | dead-transition | 7.9 | E2 |
| E0900 | not-yet-supported | 9 | E1 |
| E0999 | not-yet-implemented | — | retired in E1 |

`E0999` was a placeholder emitted by the E0 implementation after lexing
succeeded. It was retired in E1 and is never reused.

## 11. Entia Core IR v0 (entities fragment)

The surface language elaborates into Core; proofs and the Lean reference
interpreter target Core, so they survive surface churn. Core v0 contains only
what the entities track needs. It is defined identically in `proofs/Entia/Core/`
(Lean) and serialized as JSON by the Rust front end (E2).

```
Type      ::= Bool | Int | Decimal | String | Date | Instant
            | List Type | Option Type | ValueRef Name | EntityRef Name
Field     ::= (name : Name, type : Type)
ValueDecl ::= (name : Name, fields : [Field])
State     ::= (name : Name, fields : [Field])
Dimension ::= (name : Name, states : [State])          -- states nonempty; head is initial
TagExpr   ::= Is DimIndex [StateIndex] | Not TagExpr | And TagExpr TagExpr
            | Or TagExpr TagExpr | Lit Bool
Transition::= (dim : DimIndex, sources : [StateIndex], target : StateIndex, guard : TagExpr)
EntityDecl::= (name : Name, fields : [Field], dims : [Dimension],
               transitions : [Transition], invariants : [(Name, TagExpr)])
Program   ::= (values : [ValueDecl], entities : [EntityDecl])
```

Elaboration: `implies` becomes `Or (Not a) b`; a missing `when` becomes
`Lit true`; names in tag expressions and transitions are resolved to indices;
a `List<E>` of an entity type `E` becomes `List (EntityRef E)`.

11.1 **JSON form.** `entia core <dir>` prints the Core program of an
accepted program (exit 0), or the diagnostics as text (exit 1). Objects use
the field names above (`Field.type` for its type); a `Type` is one of the
strings `"bool" "int" "decimal" "string" "date" "instant"` or an object
`{"list": T}`, `{"option": T}`, `{"valueRef": name}`, `{"entityRef": name}`;
a `TagExpr` is `{"is": [d, [s, ...]]}`, `{"not": e}`, `{"and": [a, b]}`,
`{"or": [a, b]}`, or `{"lit": b}`. Indices are 0-based. Values and entities
appear in file path order.

An external model checker (`entia --model-checker "<command>" check ...`)
reads this JSON on stdin and prints a JSON array with one object per entity,
in order: `{"violations": [{"invariant": i, "path": [k, ...]}],
"unreachable": [[d, s], ...], "dead": [k, ...]}`, where `k` are transition
indices. `entia` validates the result (indices in range, each path a run of
enabled transitions ending in a violating state) and renders the diagnostics
of §7.8–§7.9 from it, so both implementations produce identical reports.
`proofs/Main.lean` (`entia-ref`) is the Lean reference implementation of this
interface.

Theorem statements (all proved; see `proofs/Entia/Core/StateGraph.lean` and
`proofs/Entia/Core/Check.lean`):
- `step_preserves_wf`: a step from a well-formed abstract state yields a
  well-formed abstract state.
- `check_complete`: an invariant the checker does not report holds in every
  reachable abstract state.
- `check_sound`: if the checker accepts an entity, every invariant holds in
  every reachable abstract state.
- `counterexample_valid`: every counterexample the checker returns is a path
  of enabled steps from the initial state ending in a state that violates the
  named invariant, and no path of declared transitions reaches a violating
  state in fewer steps.
