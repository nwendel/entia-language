# Entia Language Specification — v0 (entities track)

Status: v0, milestone E0. Covers the **entities track** only: `value` and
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
without extension (`E0213 file-name-mismatch`). Path is identity.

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
- `lowerName`: `[a-z][A-Za-z0-9]*` — field names, dimension names.
- `kebab-name`: `[a-z][a-z0-9]*(-[a-z][a-z0-9]*)+` — rule-like names
  (invariants; later: permissions). A `-` belongs to a kebab name only when it
  is immediately preceded by a lowercase letter or digit and immediately
  followed by a lowercase letter, with no whitespace. Every segment of a kebab
  name is lowercase (`E0001` otherwise). (Consequence, recorded for later phases: binary minus must be
  surrounded by whitespace; the formatter always writes it that way.)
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

state_dim     = "state" lowerName "{" { state_case "," } "}" ;
state_case    = UpperName "{" { field "," } "}" ;

transitions   = "transitions" "{" { transition "," } "}" ;
transition    = lowerName ":" state_set "->" UpperName [ "when" tag_expr ] ;
state_set     = UpperName { "|" UpperName } ;

invariant     = "invariant" kebab-name "{" tag_expr "," "}" ;

tag_expr      = implies_expr ;
implies_expr  = or_expr [ "implies" implies_expr ] ;      (* right-assoc *)
or_expr       = and_expr { "or" and_expr } ;
and_expr      = unary { "and" unary } ;
unary         = "not" unary | atom ;
atom          = lowerName "is" state_set | "true" | "false"
              | "(" tag_expr ")" ;
```

3.1 Members of an entity may appear in any order; the formatter writes them
in the order fields, state dimensions, transitions, invariants.

3.2 An entity has at most one `transitions` block (`E0214
duplicate-transitions-block`).

3.3 A syntax error is `E0100 unexpected-token` with `expected` and `found`.
The parser is error-tolerant: it recovers at the next `,` or `}` at the same
nesting depth and continues. Tokens that the lexer already reported (§2.7) are skipped
by the parser without further diagnostics (cascade collapsing, §10.1).

## 4. Kinds in the entities track

4.1 **value**: an immutable record with structural equality. Values are
embedded in the document that holds them.

4.2 **entity**: a record with identity, mutable over time, equality by id.
Entities are stored as document roots. An entity-typed field anywhere (in an
entity, a value, a state case, or inside `List`/`Option`) is a **reference**
(the referenced entity's id), never an embedding. There is no `ref` keyword:
the kind of the named type decides.

4.3 Every entity has an implicit `id` field. Declaring a field named `id` is
`E0215 reserved-field-name`.

## 5. Types

5.1 Built-in types: `Bool`, `Int` (64-bit signed, overflow is a checked
error at runtime — semantics contract in a later milestone), `Decimal`
(exact base-10), `String` (sequence of Unicode scalar values), `Date`,
`Instant`, `List<T>`, `Option<T>`. There is no null.

5.2 A type name must resolve to a built-in type or to a `value` or `entity`
declared in the program (`E0201 unknown-type`). `List` and `Option` take
exactly one type argument; other types take none (`E0209
wrong-type-arity`).

5.3 Values must not contain themselves by embedding: a cycle of value types
through fields that does not pass through `List`, `Option`, or an entity
reference is `E0208 recursive-value` (it would have infinite size).

5.4 `unique` is allowed only on a field declared directly in an entity whose
type is `String`, `Int`, or `Date` (`E0211 invalid-unique`).

## 6. Names

6.1 Within a program, declaration names are unique (`E0200
duplicate-declaration`). Within an entity or value: field names are unique
(`E0202 duplicate-field`); within an entity, dimension names are unique and
distinct from field names (`E0204 duplicate-dimension`); within a dimension,
state names are unique (`E0203 duplicate-state`); invariant names are unique
(`E0216 duplicate-invariant`). A state case's fields are unique within that
case (`E0202`).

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
guard-mentions-own-dimension`): the source set already constrains `d`. A
state named in any `is` atom must belong to the named dimension (`E0206`).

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

7.9 Warnings (do not reject): a state that occurs in no reachable abstract
state (`W0301 unreachable-state`, at the state's name); a transition that is
enabled in no reachable abstract state (`W0302 dead-transition`, at the
transition's dimension name). Duplicate-name positions (§6.1) are at the
second occurrence.

7.10 Data guards (`where`, preconditions) arrive with commands. They will be
over-approximated as "may be true" in the abstraction, which keeps §7.8 sound
(a counterexample may then be spurious, never a missed violation).

7.11 Nested sub-machines (dimensions inside states) are reserved
(`E0900`).

## 8. Formatting

8.1 `entia format` produces the single canonical layout: four-space indent,
one member per line, mandatory trailing commas, one space around `->`, `:`
followed by one space, no blank lines inside a declaration except between
member groups (fields / dimensions / transitions / invariants). Formatting is
idempotent and preserves the syntax tree (comments included). Exact rules
land with E1.

## 9. Not yet supported

Any declaration of a reserved kind (`function`, `query`, `command`, `job`,
`event`, `screen`, `component`, `permission`), and any entity clause `in`,
`rule`, `scope`, `audit`, or transition clause `requires` / `where`, is
reported as `E0900 not-yet-supported` with the construct's name. The parser
skips the construct and continues.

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
| E0300 | invariant-violated | 7.8 | E2 |
| W0301 | unreachable-state | 7.9 | E2 |
| W0302 | dead-transition | 7.9 | E2 |
| E0900 | not-yet-supported | 9 | E1 |
| E0999 | not-yet-implemented | — | E0 only |

`E0999` is a placeholder emitted by the E0 implementation after lexing
succeeds, because parsing does not exist yet. It disappears in E1.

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

Theorem statements (see `proofs/Entia/Core/StateGraph.lean`):
- `step_preserves_wf`: a step from a well-formed abstract state yields a
  well-formed abstract state.
- `check_sound`: if the checker accepts an entity, every invariant holds in
  every reachable abstract state.
- `counterexample_valid`: every counterexample the checker returns is a path
  of enabled steps from the initial state ending in a state that violates the
  named invariant.
