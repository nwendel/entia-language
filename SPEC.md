# Entia Language Specification — v0 (aggregates track)

Status: v0, milestone X3. Covers the **aggregates track** only: `value`,
`entity` and `aggregate` declarations, fields and types, state dimensions with
state-carried fields, actions (the only way to create, change and delete an
aggregate, with tag moves guarded by other dimensions, `if`, `for each` and
failure), invariants over state tags, and the first subset of `command`,
which can be compiled to WebAssembly and run (§7.16, §12), and functions
with an expression language over values (§7.17, §12.8). Every other concept
is reserved and rejected with `E0900` (see §9).

This document is normative. Words "must", "must not", "may" are used in their
RFC 2119 sense. Each rule that a checker enforces names the diagnostic code it
produces. Every rule has at least one conformance case in `conformance/`.
Sections marked **[Lean]** have a theorem statement in `proofs/`.

Milestones referenced below: **E0** groundwork (this spec, lexer, harness,
Lean Core v0), **E1** parse + format + type-check values and aggregates, **E2**
state model checker with counterexample paths, **E3** actions replace
transitions, **E4** private actions (§7.13), **E5** entities owned by an
aggregate, action logic and failure (§7.14–§7.15), **W1** running code: the
first subset of commands, compiled to WebAssembly (§7.16, §12), **E6**
entities work like aggregates: list edits on an entity's fields and
invariants inside an entity (§7.14.3, §7.14.4, §7.14.8), **X1** functions
and expressions over values, and running a function (§7.17, §12.8), **X2**
shapes (§7.18), **X3** invariants in values and `requires` on functions,
proved when the program is checked (§7.19), **X4** `if` with early
`return` in functions, and functions that call themselves, proved to end
(§7.17.2, §7.19.6), **X5** `var`, assignment and `for each` loops over a
range of integers in functions, with loop invariants (§7.17.2, §7.19.7),
**X6** operators of the program: `operator "+"(a: Money, b: Money)`
(§7.20), **X7** the standard library: the built-in types and operators
written in Entia with `intrinsic` (§7.21), **X8** type parameters on
functions: `function pick<Item: Type>(...)` (§7.22), **X11** the
compiler reads its types, operators and functions from `standard`
(§7.21.4), **X12** shapes that ask for operators and functions, shapes as
limits of type parameters, `Ordered`, and functions that share a name
(§7.24), **X19** values with type parameters: `value Counted<Key:
Value>` (§7.49), **L5** `countBy` and the standard value `Counted` (§7.41.5), **L6** `allPaired`: two lists tested item by item (§7.41.6), **B1** deployables: what `entia build` produces and where it
starts (§13), **Y1** `ensures`: what a function promises of its result,
with loops that search and the items of lists read exactly by the proofs
(§7.43), **V3** sums and counts read exactly by the proofs (§7.46).

Naming (Niklas, 2026-11-30): an **aggregate** is the unit that is loaded,
saved and checked as a whole; it has its own file, its actions and its
invariants. An **entity** is a keyed part of an aggregate with its own
states; it lives only inside its aggregate. A **value** is immutable and has
neither states nor a key. Before E5 the aggregate was called `entity`.

---

## 1. Source files

1.1 Source files use the extension `.entia` and are UTF-8 encoded. A byte
sequence that is not valid UTF-8 is `E0004 invalid-encoding`.

1.2 A program is a directory tree of source files. `entia check <dir>` checks
every `.entia` file under `<dir>`. In every command of the tool, `<dir>` may
be left out and is then the current folder.

1.3 One declaration per file: a file must contain exactly one top-level declaration
(`E0212 one-declaration-per-file`). Path is identity. A second declaration is
reported at its first token and the rest of the file is ignored; a file with
no declaration is reported at line 1, column 1. Any other token after the
declaration is `E0100`.

1.3.1 **File names (decided 2026-12-09).** Every file is named
`name.concept.entia`, and a function or an operator adds the types of its
parameters, in order: `name.concept.Type1.Type2.entia`. `name` is the
declared name (for an action or a constant its dotted name `Aggregate.name`, §7.12.9, §7.42.1;
for an operator the word of §7.20.2), `concept` is the word that starts the
declaration (`value`, `shape`, `aggregate`, `entity`, `action`, `command`,
`function`, `operator`, `state`, `deployable`, `constant`, `enumeration`; `type` for an `intrinsic type`, §7.21.1), and a
type is written by its name alone (`List` for `List<Money>`):

```
Money.value.entia                  value Money { ... }
PositiveInt.value.entia            value PositiveInt refines Int { ... }
Ordered.shape.entia                shape Ordered { ... }
Order.aggregate.entia              aggregate Order { ... }
OrderLine.entity.entia             entity OrderLine { ... }
OrderLifecycle.state.entia         state OrderLifecycle { ... }
Order.confirm.action.entia         action Order.confirm() { ... }
Int.zero.constant.entia            constant Int.zero := 0
AuditOption.enumeration.entia      enumeration AuditOption refines String { ... }
shipOrder.command.entia            command shipOrder() { ... }
total.function.entia               function total(): Int { ... }
describe.function.Money.entia      function describe(of: Money): String { ... }
plus.operator.Money.Money.entia    operator "+"(a: Money, b: Money): Money { ... }
negate.operator.Money.entia        operator "-"(a: Money): Money { ... }
guessTheNumber.deployable.entia    deployable guessTheNumber { ... }
```

A folder's `imports.entia` and `imports.shared.entia` (§1.5.2) are the two
files not named this way.

A file whose name is not the one its declaration asks for is `E0213
file-name-mismatch`, at the declared name (the quoted operator for an
operator), with the file name in `found` and the required file name in
`expected`. Names are compared exactly, including letter case. A function
and an operator, or a function and a value, with one name never share a
file name. A reserved concept (§9) is not checked; a file with no
declaration keeps any name.

1.4 Line endings are `\n` or `\r\n`. Columns count Unicode scalar values,
starting at 1; lines start at 1.

1.5 **Imports (decided 2026-12-09, X13; entries name one declaration
since X14).** Nothing is in scope by itself: a file sees the declarations
of its own folder and the declarations it imports, and nothing else, not
even the standard library (§7.21).

1.5.1 **`import`.** An import names a folder and one declaration in it. The
folder is written from the program's root folder, its names joined by
`.`, then a block of entries, one per line: `import sales.pricing { value
Discount }` imports the value `Discount` from the folder `sales/pricing`.
The first name of a folder is a top folder of the program or the name of
a library (§1.5.5); there is no relative form. An `import` is always a block,
also for one entry (decided 2026-12-10), so there is one way to write it
and a second entry is one more line:

```entia
import standard {
    value Int
    value String
    operator "+"(Int, Int)
    operator "<="(Int, Int)
}

import standard.collections {
    type List
}

import standard.text {
    function length(String)
}

import inventory {
    aggregate StockItem
}
```

An entry is written as the declaration starts: its concept (`value`,
`shape`, `entity`, `aggregate`, `enumeration`, `type` for an `intrinsic type`,
`function`, `operator`) and its name (an operator in quotes), and for a
function or an operator the types of its parameters in parentheses, each
by its name alone (`List` for `List<Money>`, a stand-in by its name:
`operator ">"(Item, Item)`), `()` for none. So an entry names exactly one
declaration, the one whose file is `name.concept.Type1.Type2.entia`
(§1.3.1): `operator "+"(Int, Int)` is `plus.operator.Int.Int.entia`. The
types of an entry pick the declaration; they are not imports themselves.
An aggregate's actions come with it (`Order.confirm(...)` in a command
needs `aggregate Order`), and an enumeration's cases with it
(`AuditOption.never` needs `enumeration AuditOption`, §7.53.6). A command is not imported. The folders of a path
are `lowerName`s: a folder with any other name, and the root folder
itself, cannot be imported from.

1.5.2 **Where.** `import` lines go in three places:
- a folder's `imports.entia`: they count for every file of that folder;
- a folder's `imports.shared.entia`: they count for every file of that
  folder and of every folder below it, at any depth (typically the root
  folder's holds the basics: `value Int`, `operator "+"(Int, Int)`);
- the top of a file, before its declaration: they count for that file.

A file sees its folder's declarations, its own `import` lines, its folder's
`imports.entia`, and the `imports.shared.entia` of its folder and of every
folder above it. A subfolder is a folder of its own: it does not see its
parent's declarations or `imports.entia`. `imports.entia` and
`imports.shared.entia` hold nothing but `import` lines: a declaration in them
is `E0212`. They are the two files not named after a declaration
(§1.3.1).

1.5.3 **What an entry brings.** An entry brings the one declaration it
names. A use of an operator or a function needs the entry of the very
declaration the use picks by its types (§7.20.4, §7.24.5): `a + b` on
`Int`s needs `operator "+"(Int, Int)`, on `Decimal`s `operator
"+"(Decimal, Decimal)`. A use picks among all declarations of the program
and of its libraries, imported or not, and then needs the import of the
one it picked; one of the standard library that is written once for a
shape (`operator ">"(Item, Item)`, §7.24.4) is the one picked where a
type has no operator of its own. An operator that a type parameter's
limit asks for needs no import (§7.24.3); the limit itself does, also
`Type`, `Value`, `Entity` and `Aggregate` (`shape Type`, §7.21.6). Literals (`1`, `2.50`, `"text"`,
`true`, `none`, `[...]`, and `-` before a number) and the words of the
language (`if`, `for each`, `is`, the limits `Type` and `Value`)
need no import. There is no renaming.

1.5.4 **Checks.**
- A use of a declaration of another folder or of a library that its file
  does not import is `E0262 not-imported`, at the name (at the operator
  for an operator), once per declaration and file. Its message names the
  exact entry to add (`operator "+"(Int, Int)`), its `expected` is the
  block that imports it as the formatter writes it (`import standard {`,
  `    operator "+"(Int, Int)`, `}`), and its `fix` adds that block at the
  top of the file (the formatter merges blocks of one folder).
- An import that nothing in its scope uses is `E0263 unused-import`, at
  the entry; the `fix` removes it. For an `imports.shared.entia` its scope is
  its folder and every folder below it. Checked only in a program with no
  other error.
- An `import` of a folder that does not exist, or an entry its folder does
  not declare (no such name, another concept, other parameter types), is
  `E0264 unknown-import`, at the folder or the entry. The `fix` replaces
  the entry with the declaration of that name when the folder has exactly
  one, else with the closest name of the same concept as in §5.2; when
  the folder has several of that name, `expected` lists them.
- One declaration imported twice where one file sees both (in one place,
  or in a file and its folder's `imports.entia`, or in either and an
  `imports.shared.entia` above, or in two `imports.shared.entia` one above the
  other) is `E0265 duplicate-import`, at the second.

1.5.5 **Libraries.** A program's libraries are the folders of
`.entia/libraries/` in its root folder; each library's folder name is the
first name of its imports (`import standard { value Int }`, `import
standard.text { function trim(String) }` for its folder `text`, §7.21.0). Files under
`.entia/` are not files of the program. A library name and a top folder
of the program never meet, since a program's folder names cannot start
with `.`. Today the one library is `standard` (§7.21): the `entia` tool
carries the copy that fits its compiler and writes it with `entia new`
and `entia library add standard`, and `entia library update standard`
replaces it. Like `dotnet build` restoring packages, `entia check`,
`entia run` and `entia build` first add `.entia/libraries/standard` when
the program has none and replace it when it is not the one of the tool
(its files differ from the tool's copy, line endings aside: `\r\n` and
`\n` are the same, on either side), and say so on stderr (stdout may be
a JSON report); a folder they cannot write is a warning, since the
compiler reads the copy it carries. So `.entia/` need not be kept with a
program's sources (a repository ignores it), and `standard` never stands
in the way of a check. The copy is written with `\n` line endings. Any
other library (not yet supported) is `E0266 library-problem`, once, at
`.entia/libraries/<name>`.

1.5.6 **Not yet.** Declarations keep one name across the whole program
(§6.1): two folders cannot declare the same name yet, except functions
and operators of different parameter types. Loops between folders (`a`
uses `b`, `b` uses `a`) are allowed.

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
- There is no hyphenated name class: `-` is never part of a name. A `-`
  directly between a letter or digit and a letter is `E0001`, so
  `always-true` is the name `always`, an `E0001` at `-`, and the name `true`;
  words are joined in camelCase (`noShippingCancelled`). Any other `-` is
  the minus sign (§2.6), so a subtraction of two names is written with
  spaces: `a - b`.
- Underscores are not allowed in identifiers (`E0001 unexpected-character`).

2.4 **Keywords** (reserved, cannot be used as identifiers):
`entity aggregate action function command state invariants
when is not and or implies let true false import deployable ensures` and, reserved for later
concepts and clauses: `query job event screen component permission in rule
scope requires match return using may`. `where` is not reserved
(L2): it is a word only after the list of a `for each` in an action
(§7.14), and otherwise a name, as that of the function `where` of the
standard library (§7.41). `audit` is not reserved either (N2): it is a
name everywhere (a field, a function, a constant such as
`Questionnaire.audit`, a `let`), and a word only as the future audit
clause of §9, a member of a value, entity, aggregate or shape that starts
with `audit` and is not a field (`audit full`). `value` is not reserved
either (N5, decided 2026-12-14): it is a word only where a declaration
starts (`value QuestionOption {`, `intrinsic value Int`, also `value R
refines B` and `value H is A or B`) and as the concept of an import entry
(`value Int`, §1.5.1). Everywhere else it is a name: a field, a parameter,
a `let`, a `var`, a lambda's name. In the rules of a refinement `value` is
the refined value itself (§7.23.2), so a field `value` of its base is read
`value.value` there. `repeat` is not reserved either (M1): it is a word
only at the start of a statement, before `{` (§7.51). `enumeration` is not
reserved either (N8): it is a word only at the start of a file and as the
concept of an import entry (§7.53.1).

2.5 **Literals** (lexed in v0, used in later milestones):
- Integer: `0` or `[1-9][0-9]*`, with optional `_` digit separators between
  digits (`1_000`). Leading zeros are `E0003 malformed-number`.
- Decimal: integer part `.` one or more digits (`12.50`). A trailing `.`
  is `E0003`.
- String: `"` ... `"`, escapes `\\ \" \{ \n \t \u{XXXX}`. A newline before
  the closing quote, or end of file, is `E0002 unterminated-string`. An
  unknown escape is `E0005 invalid-escape`. A `{` that is not escaped
  starts a name inside the text, `{name}` (§7.30.1); any other `{` is
  `E0006 invalid-name-in-text`.

2.6 **Punctuation**: `{ } ( ) [ ] < > , : := . | |> => -> == = /= <= >= + - *`.
`:=` is one token (§3.5), and so are `|>` (§7.38), `=>` (§7.39.2), `->`, `==`, `/=`, `<=` and `>=`: the
longest one that fits is taken. `=`, `/=`, `<`, `<=`, `>`, `>=`, `+`, `-`
and `*` are the operators of expressions (§7.17.3); `==` is not used by
the grammar and gets a `fix` to `=` there.

2.7 Any other character is `E0001 unexpected-character`. The lexer recovers by
skipping the character and continues, so one file can report several lexical
diagnostics.

## 3. Grammar (EBNF, aggregates track)

**A member ends at the end of its line** (decided 2026-12-09). The members
of a `{ }` (fields, states, rules, statements, moves, supplied fields, the
fields of a `Name { }` literal) are not followed by any separator: each starts
on a new line, and the last one is followed by `}`. Two members written on one
line are separated by `,` (`Shipped { a: Int, b: Int }`); the formatter writes
each member on its own line anyway (§8.2). A `,` at the end of a line or
before `}` is an ordinary syntax error, `E0100`, and so are two members on
one line without a `,` between them. Below, `NL` stands for this end of a member:
a line break, or `,` before another member on the same line.

Only the line break after a complete member matters. A member goes on over
a line break wherever it is not complete yet, for example after an operator
or a `,` of a list, inside `( )` and `[ ]`, and before `else` or a binary
operator (`a +` / `b` and `a` / `+ b` are both one expression). Indentation and
spaces never matter.

```ebnf
file          = { import_line } declaration
              | { import_line } ;       (* imports.entia, imports.shared.entia, X13, §1.5 *)
import_line   = "import" folder "{" { import_entry NL } "}" ;        (* always a block, 2026-12-10 *)
folder        = lowerName { "." lowerName } ;
import_entry  = ( "value" | "shape" | "state" | "entity" | "aggregate" | "type" ) UpperName
              | "function" lowerName "(" [ UpperName { "," UpperName } ] ")"
              | "operator" String "(" [ UpperName { "," UpperName } ] ")"   (* X14, §1.5.1 *)
              | "effect" UpperName                              (* U1, §7.26.2 *)
              | "constant" UpperName "." lowerName              (* N1, §7.42.4 *)
              | "enumeration" UpperName ;                       (* N8, §7.53.6 *)
declaration   = value_decl | entity_decl | aggregate_decl | action_decl
              | command_decl                                    (* W1, §7.16 *)
              | function_decl                                   (* X1, §7.17 *)
              | shape_decl                                      (* X2, §7.18 *)
              | operator_decl                                   (* X6, §7.20 *)
              | state_decl                                      (* A2, §7.1 *)
              | deployable_decl                                 (* B1, §13 *)
              | constant_decl                                   (* N1, §7.42 *)
              | enumeration_decl ;                              (* N8, §7.53 *)
constant_decl = "constant" UpperName "." lowerName [ ":" type ] ":=" expression ;  (* §7.42.1 *)
enumeration_decl = "enumeration" UpperName "refines" type
                "{" { lowerName ":=" literal NL } "}" ;          (* §7.53.1 *)
deployable_decl = "deployable" lowerName "{" { lowerName ":=" lowerName NL } "}" ;  (* §13.1 *)
(* X7, §7.21: in the standard library a value_decl, an operator_decl or a
   function_decl may begin with "intrinsic"; an intrinsic operator_decl
   or function_decl has an empty block. X8: there also
   "intrinsic" "type" UpperName type_parameters "{" "}". U1, §7.26.1: there also
   "intrinsic" "effect" UpperName "{" "supports" "{" { lowerName NL } "}" NL "}" and
   "intrinsic" "operation" UpperName "." lowerName [ type_parameters ] params
   [ ":" type ] "{" "}". *)

value_decl    = "value" UpperName [ type_parameters ]               (* type_parameters: X19, §7.49.1 *)
                [ "refines" type { "and" type } ]  (* refines: X10, §7.23; and: §7.31 *)
                "{" { value_member NL } "}" ;
value_member  = field
              | "invariants" "{" value_rule NL { value_rule NL } "}" ;  (* X3, §7.19.1 *)
value_rule    = lowerName ":" expression ;
shape_decl    = "shape" UpperName [ type_parameters ]   (* type_parameters: §7.24.1 *)
                "{" { shape_member NL } "}" ;
shape_member  = field
              | "operator" String params ":" type                (* X12, §7.24.1 *)
              | "function" lowerName params ":" type            (* X12, §7.24.1 *)
              | "constant" UpperName "." lowerName ":" type ;   (* N1, §7.42.5 *)
entity_decl   = "entity" UpperName "{" { entity_member NL } "}" ;   (* E5, §7.14.1 *)
entity_member = field | invariants ;     (* a field typed by a state is a dimension, §7.1; invariants: E6, §7.14.8 *)
aggregate_decl   = "aggregate" UpperName "{" { aggregate_member NL } "}" ;
aggregate_member = field | invariants ;

field         = [ "identity" ] lowerName ":" type ;  (* A1: marker in front; `identity`: §7.14.1 *)
type          = UpperName [ "<" type { "," type } ">" ]
              | "function" "(" [ type { "," type } ] ")" ":" type ;   (* L1, §7.39.1: of a function's parameter; L7, §7.50: of a value's field *)
lambda_name   = lowerName [ ":" type ] ;

state_decl    = "state" UpperName "{" { state_case NL } transitions NL "}" ;   (* own file: A2, §7.1 *)
transitions   = "transitions" "{" { state_set "to" UpperName NL } "}" ;      (* A2, §7.1.1 *)
state_case    = [ "start" ] UpperName "{" { field NL } "}" ;   (* `start`: A2, §7.1 *)
state_set     = UpperName { "or" UpperName } ;               (* `or`: A1 *)

invariants    = "invariants" "{" tag_rule NL { tag_rule NL } "}" ;
tag_rule      = lowerName ":" expression ;   (* a rule over states: S1, §7.7 *)

action_decl   = [ "private" ] "action" UpperName "." lowerName params action_body ;
                (* `private`: E4, §7.13 *)
params        = "(" [ param { "," param } [ "," ] ] ")" ;
param         = lowerName ":" type ;
action_body   = "{" [ "requires" "{" { action_rule NL } "}" NL ]  (* A1, §7.12.1 *)
                { change_member NL } "}" ;
action_rule   = lowerName ":" expression ;    (* on states or on data: S1, §7.7 *)
constructor_decl = [ "private" ] "constructor" UpperName "." lowerName params
                "{" "return" UpperName "{" { new_member NL } "}" NL "}" ;  (* D1, §7.25.1 *)
deletion_decl = [ "private" ] "deletion" UpperName "." lowerName params
                "{" [ "requires" "{" { tag_rule NL } "}" NL ] "}" ;          (* D1, §7.25.2 *)
                (* `private` on both: E0900; any other statement in a constructor: E0900 *)
                (* `requires` / `where` after the parameters parse as E0900, §9 *)
change_member = move | assign | list_edit | call
              | line_member | for_each | if_member          (* E5, §7.14 *)
              | let_member ;                                (* A2, §7.12.11 *)
let_member    = "let" lowerName [ ":" type ] ":=" expr ;
line_member   = lowerName "[" lowerName "]" "." line_change   (* list[identity]... *)
              | lowerName "[" lowerName "]" "." lowerName "()" ; (* deletion, A1, §7.14.3 *)
line_change   = lowerName ":" state_set "to" UpperName [ supplies ]
              | lowerName ":=" lowerName
              | list_edit ;                 (* E6: a list field of the entity *)
for_each      = "for" "each" lowerName "in" lowerName [ "where" expression ]
                "{" { each_member NL } "}" ;
each_member   = lowerName "." line_change | each_if ;
each_if       = "if" expression "{" { each_member NL } "}"
                [ "else" ( each_if | "{" { each_member NL } "}" ) ] ;
if_member     = "if" expression "{" { change_member NL } "}"  (* S1, §7.7 *)
                [ "else" ( if_member | "{" { change_member NL } "}" ) ] ;
call          = lowerName "(" [ lowerName { "," lowerName } [ "," ] ] ")" ; (* E4, §7.13.2 *)
move          = lowerName ":" state_set "to" UpperName [ supplies ] ;   (* `to`: A2, 2026-12-12, §7.1.1 *)
assign        = lowerName ":=" expr ;                      (* field := param; any expression: A2 *)
list_edit     = lowerName "." lowerName "(" lowerName ")" ;  (* field.append(param) *)
new_member    = lowerName ":=" lowerName                   (* field := param *)
              | lowerName ":" UpperName [ supplies ] ;     (* dimension: State *)
supplies      = "{" { lowerName ":=" expr NL } "}" ;      (* stateField := param; any expression
                                                              in an action: A2, §7.12.11 *)

command_decl  = "command" lowerName "(" ")" "{" { command_member NL } "}"
              | "command" lowerName params "{" uses NL block "}" ;     (* U1, §7.26.3 *)
uses          = "uses" "{" UpperName NL { UpperName NL } "}" ;
command_member = "let" lowerName ":=" UpperName "." lowerName args  (* create *)
              | lowerName "." lowerName args ;                      (* call *)
args          = "(" [ literal { "," literal } [ "," ] ] ")" ;
literal       = Integer | Decimal | String | "true" | "false"
              | lowerName                         (* a let name, or `none` *)
              | "[" [ literal { "," literal } [ "," ] ] "]"
              | UpperName "{" { lowerName ":=" literal NL } "}"   (* a value *)
              | UpperName "." lowerName args ;    (* an entity's constructor, D1 *)

function_decl = "function" lowerName [ type_parameters ] params ":" type
                "{" [ requires NL ] [ ensures NL ] block "}" ;
type_parameters = "<" type_parameter { "," type_parameter } ">" ;         (* X8, §7.22.1 *)
type_parameter  = UpperName ":" UpperName ;
operator_decl = "operator" String params ":" type            (* X6, §7.20.2 *)
                "{" [ requires NL ] [ ensures NL ] block "}" ;
block         = { statement NL } ;                          (* X4, §7.17.2 *)
statement     = let | "return" expression | if
              | "var" lowerName { "," lowerName } ":=" expression { "," expression }   (* X5 *)
              | ( "let" | "var" ) lowerName ":" type ":=" expression                 (* X17 *)
              | lowerName { "," lowerName } ":=" expression { "," expression }
              | "for" "each" lowerName "in" expression "to" expression
                "{" [ "invariants" "{" value_rule NL { value_rule NL } "}" NL ] block "}"
              | operation_call                  (* U1, §7.26.4: a statement of its own *)
              | "return" ;                     (* U1, §7.26.4: in a command *)
if            = "if" expression "{" block "}"
                [ "else" ( if | "{" block "}" ) ] ;
requires      = "requires" "{" rule NL { rule NL } "}" ;   (* X3, §7.19.2 *)
ensures       = "ensures" "{" rule NL { rule NL } "}" ;    (* Y1, §7.43.1 *)
rule          = lowerName ":" expression ;
let           = "let" lowerName ":=" expression ;
(* in a function also: "let" lowerName { "," lowerName } ":=" expression { "," expression } *)
expression    = or_expr [ "implies" expression ] ;
or_expr       = and_expr { "or" and_expr } ;
and_expr      = not_expr { "and" not_expr } ;
not_expr      = "not" not_expr | comparison ;
comparison    = sum [ ( "=" | "/=" | "<" | "<=" | ">" | ">=" ) sum ]
              | sum "is" "none"                   (* U2, §7.27.3: sum is a name *)
              | sum "is" state_set ;              (* S1, §7.7: a test of states *)
sum           = product { ( "+" | "-" ) product } ;
product       = negation { "*" negation } ;
negation      = "-" negation | postfix ;
postfix       = primary { "." lowerName [ "(" [ expression { "," expression } [ "," ] ] ")" ]  (* call: L7, §7.50.3 *)
                        | "with" "{" { lowerName ":=" expression NL } "}"
                        | "|>" lowerName "(" [ expression { "," expression } [ "," ] ] ")" } ; (* P1, §7.38 *)
primary       = Integer | Decimal | String | "true" | "false"
              | "lambda" [ lambda_name { "," lambda_name } ] "=>" expression  (* L1, §7.39.2 *)
              | lowerName [ "(" [ expression { "," expression } [ "," ] ] ")" ]
              | UpperName "{" { lowerName ":=" expression NL } "}"
              | operation_call                                  (* U1, §7.26.4 *)
              | UpperName "." lowerName                         (* a constant, N1, §7.42.3 *)
              | "[" [ expression { "," expression } [ "," ] ] "]"
              | "(" expression ")" ;
operation_call = UpperName "." lowerName "(" [ expression { "," expression } [ "," ] ] ")" ;
```

`constructor` and `deletion` are not keywords: they are lowerNames that act
as markers only at the start of a declaration, before `Type.name`. From E5,
`if` and `for` (before `each`) start a body member
of that kind unless the member is a change of a field or dimension with
that name (the next token is `:`, `:=`, `=`, `.`, `(` or `[`); `else`, `each`,
`identity` (before a field name) and `where` (in `for each`) are markers only in
the positions the grammar gives them. None of them is a keyword, so existing names stay
valid. `shape` (X2) is a word with its meaning only as the first word of a
file, before an UpperName. `effect`, `operation`, `supports` and `uses`
(U1, §7.26) are words with their meaning only in the positions the grammar
gives them: `effect` as the first word of a file (after `intrinsic`) or of
an import entry, `operation` after `intrinsic`, `supports` in an effect's
body, `uses` as the first member of a command's body. `read`, `immediate`
and `atomic` (K1, §7.32) are words only between `intrinsic` and
`operation`, `commit` only as a member of an effect's body, and `defer`
only at the start of a statement of a command's body, before
`Effect.name`. A `new_member`
written with `:=` sets a field; one written with `:` and an UpperName
chooses a dimension's start state.

3.0 A state dimension is written as a field whose type is a state
declaration (`lifecycle: OrderLifecycle`, with `state OrderLifecycle { start
Draft {}, Placed {} }` in its own file, §7.1): a dimension is a property of
the aggregate whose value is one of its states. Whether a field is a
dimension depends on its type, not on how it is written.

3.1 Members of an aggregate may appear in any order; the formatter writes them
in the order fields, state dimensions, invariants.

3.2 Retired in E3: `E0214 duplicate-transitions-block`. The code is never
reused (§10.3).

3.2.1 Parameters may be written on one line or spread over several lines
(a line break after `(` or `,`, or before `)`, does not end the member);
the formatter decides which by width (§8.2). A trailing comma after the last
parameter is allowed and the formatter drops it. So is one after the last
argument of a call and the last item of a `[ ]` list; these lists keep their
`,` between items, and a `[ ]` list may be spread over lines the same way
(after `[` or `,`, before `]`).

3.3 A syntax error is `E0100 unexpected-token` with `expected` and `found`,
reported at the unexpected token (or at the end of the file). The parser is
error-tolerant: it recovers at the next line (or `,`) or `}` at the same
nesting depth and continues. A token that is missing at the end of a line is
reported there (`found` is "the end of the line"), not at the start of the
next line. One syntax error is reported per member; a member (field,
state dimension, state, transition, invariant, move, field edit, field or
start state of a constructor, supplied field, command member, field of a
`Name { }` literal) that contains a syntax error
is dropped from all later checks; a `)` or `]` that belongs to the broken member
is skipped with it. A command member with a broken literal field is dropped
as a whole. An action header (everything before the
body's `{`) is one unit: a syntax error in
it drops the action from all later checks. Tokens that the lexer already reported (§2.7)
are skipped by the parser without further diagnostics (cascade collapsing,
§10.1).

3.4 Cascade rules for syntax errors:
- A syntax error is not reported when the member it occurs in (or, before the
  first `{`, the declaration header) contains a token the lexer reported, nor
  anywhere in a file that is not valid UTF-8. The lexical diagnostic is the
  root cause.
- A `,` after a member at the end of a line or before `}` is `E0100`;
  parsing then continues as if it were not there. The syntax of earlier
  versions is not recognized: an old form is an ordinary syntax error like
  any other (decided by Niklas, 2026-12-09: no migrations while the language
  changes this fast).
- A name of the wrong lexical class (§6.2) is `E0100` with a `fix` that
  rewrites the name into the expected class (`money` -> `Money`,
  `AlwaysHolds` -> `alwaysHolds`). A declaration whose name is wrong is not
  declared, and uses of the file's name are not reported as unknown.

3.5 **Setting a value.** `:=` sets a value; `:` gives a type or names a
dimension. Every place that sets a value uses `:=`: a field set by a
constructor (`number := number`), a field edit (`note := note`, also
`lines[key].field := param` and `line.field := param`), a field supplied
to a state (`Placed { placedOn := placedOn }`), a `let` in a command
(`let order := Order.create(...)`), and a field of a `Name { }` literal
(`OrderLine { lineId := "L1" }`). Declarations keep `:` (`placedOn:
Date`, `lifecycle: OrderLifecycle`, parameters), and so do a move
(`lifecycle: Draft to Placed`) and a start state in a constructor
(`lifecycle: Draft`): they name a dimension and its states, they do not
set a field. `=` is left free for comparison. Where only a value can be
set, a `:` or `=` in place of `:=` is `E0100` with a `fix` that replaces
it with `:=`.

## 4. Concepts in the aggregates track

4.1 **value**: an immutable record with structural equality. Values are
embedded in the document that holds them.

4.2 **aggregate**: a record with identity, mutable over time, equality by id.
Aggregates are stored as document roots. The name of an aggregate as a
type, `Order`, always means the whole aggregate (§7.58). A **reference**
to one is written `Identity<Order>` (§7.33.2), wherever a reference can
be written: a field of an aggregate, an entity, a value or a state case,
inside `List` or `Option`, a parameter. An aggregate is never embedded in
another. (Until 2026-12-23 a field or parameter of type `Order` was a
reference; that form is gone, §7.58.)

4.3 An aggregate has no field it does not declare; its identity is a field
it marks `identity` (§7.33, §7.36). `id` is a name like any other. (Until
I8 every aggregate had an implicit `id`, and a field named `id` was `E0215
reserved-field-name`; retired.)
Values may have an `id` field.

4.4 **entity** (E5): a keyed part of an aggregate with its own state
dimensions (§7.14.1). Entities are embedded in their aggregate's document,
in an owned list; they are never referenced from elsewhere and never stored
on their own. A value has no states and no key: what needs either is an
entity.

4.5 **shape** (X2): a list of fields that a function may ask for instead
of one named type (§7.18). A shape is not data: nothing is stored as a
shape.

## 5. Types

5.1 Built-in types: `Bool`, `Int` (64-bit signed, overflow is a checked
error at runtime — semantics contract in a later milestone), `Decimal`
(exact base-10), `String` (sequence of Unicode scalar values), `Date`,
`Instant`, `List<T>`, `Option<T>`. There is no null.

5.2 A type name must resolve to a built-in type or to a `value`, `entity`
(where §7.14.1 allows one) or `aggregate` declared in the program (`E0201 unknown-type`, at the name, with a `fix` to
the closest known name when one is close: optimal-string-alignment distance
at most one third of the name's length, and at least 1). `List` and `Option`
take exactly one type argument; other types take none (`E0209
wrong-type-arity`, at the type name). Built-in type names are predeclared:
declaring one is `E0200`.

5.3 Values must not contain themselves by embedding: a cycle of value types
through fields that does not pass through `List`, `Option`, or an aggregate
reference is `E0208 recursive-value` (it would have infinite size). Each
cycle is reported once, at the name of the value in the cycle whose file
comes first in path order (§10.1).

5.4 **No `unique` for now (2026-12-11).** `unique` was a field marker
(E1, written in front since A1) checked only for where it stood (`E0211`).
Niklas dropped it on 2026-12-11: what is unique can be more than one value
(several fields together, within what scope), so it waits for a design
discussion. `unique` is no longer a keyword; `unique number: String` is
`E0100`.

## 6. Names

6.1 Within a program, declaration names are unique (`E0200
duplicate-declaration`). Within an aggregate or value: field names are unique
(`E0202 duplicate-field`); within an aggregate, dimension names are unique and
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

7.1 An aggregate has zero or more **state dimensions**. The states of a
dimension are a declaration of their own, `state Name { }`, in its own file
`Name.state.entia` (decided 2026-12-11, A2, Niklas). A dimension is a field
of an aggregate or an entity whose type is a state declaration; it is
named by the field and holds one of the declared states. Several
aggregates and entities may use the same state declaration, each as its own
dimension; another folder imports it as `state Name` (§1.5). The form
`lifecycle: state { ... }` inside an aggregate or an entity is `E0100`. A
state declaration is a type only for a dimension: as the type of a
parameter, a result, a `let` or a field of a value or shape it is `E0292
misplaced-state`, at the type's name (a value field gives `E0239`, since a
value has no states).

A state declaration has one or more **states** (`E0217 empty-dimension`). A
state marked `start` is one the dimension may **start** in (decided
2026-12-11, A2, Niklas): a constructor names only `start` states (§7.12.4).
Every state declaration marks at least one (`E0290 no-start-state`, at the
declaration's name); nothing is implied by the order of the states.

```
// OrderLifecycle.state.entia
state OrderLifecycle {
    start Draft {
    }
    start Imported {
        source: String
    }
    Confirmed {
    }

    transitions {
        Draft or Imported to Confirmed
    }
}

// Order.aggregate.entia
aggregate Order {
    identity key: String

    lifecycle: OrderLifecycle
}
```

A dimension of an entity marks its start states the same way (since
2026-12-12, A2; before, only the first state could be `start`): the
entity's constructor names one of them per dimension (§7.25.3), and the
model checker takes an appended entity, or one in a list a constructor is
given, to be in any combination of start states (§7.14.3, §7.14.7).
Diagnostics about the states
themselves (`E0217`, `E0290`, `W0301`, a duplicate state) point into the
state file. Dimensions inside states (nesting) are not supported yet
(§7.11).

7.1.1 **Transitions (decided 2026-12-11, A2, Niklas).** Every state
declaration ends with a `transitions` block that lists the moves its
dimensions may make, one per line: `Draft or Imported to Confirmed` allows
a move from each state on the left to the state on the right. A state
declaration without one is `E0293 missing-transitions` (at its name); a
declaration whose states never change writes `transitions { }`. A name in a
transition that is not one of the declaration's states is `E0206`. The
block is a contract, not a mechanism: actions still make the moves
(§7.12.3), and every source of a move in an action, a private action, an
entity change or a `for each` must have a transition to the move's target
in the dimension's state declaration, or the move is `E0294
transition-not-allowed`, at that source state (`found` "Draft to Draft",
`expected` the transitions from that source, or "no transition from
`Draft`"). The check runs only when every state of the move is known. A
listed transition that no action makes is allowed. `transitions` is a word
with this meaning only here, before `{`, and so is `to` between the states.
A move in an action is written the same way, `lifecycle: Draft to
Confirmed { at := at else now }` (decided 2026-12-12, Niklas, "for now to
see how it feels"); `->` is no longer a form (`E0100`). The formatter writes the block after the states, after a
blank line.

7.2 Each state carries its own fields. A state's fields exist only while the
aggregate is in that state; reading them requires matching the state (enforced
when expressions arrive). How a move or a creation fills them is §7.12.3 and
§7.12.4.

7.3 An `is` atom in a guard or an invariant names a dimension of the aggregate
(`E0205 unknown-dimension`) and states of that dimension (`E0206
unknown-state`). `E0205` and `E0206` are reported at the unknown name, with a
`fix` to the closest name as in §5.2; the states of an unknown dimension are
not checked. The same holds for the dimension and the states of a move or a
start state (§7.12).

7.4 **Abstract state.** The abstract state of an aggregate is a tuple holding
one state tag per dimension. Field data is not part of it. **[Lean]**

7.5 **Step relation.** One step fires one enabled change action (§7.12.5);
constructors start an aggregate (§7.6) and deletions end it (§7.12.7),
so neither is a step. **[Lean]**

7.6 **Reachability.** The **initial abstract states** are the start states of
the aggregate's constructors (§7.12.4), or, when it declares none, the one
state that maps every dimension to its first `start` state (§7.1). The reachable
states are the closure of the initial states under the step relation.
**[Lean]**

7.7 **One kind of condition (decided 2026-12-22, Niklas; replaces the
Q1/Q2 limits).** A rule or a condition is one `Bool` expression of
§7.17.3, wherever it is written: an invariant of a value, an aggregate or
an entity, a `requires` rule of an action, a deletion or a constructor, an
`if` condition, a `for each ... where`, and any other `Bool` value (a
`let`, an argument, the body of a lambda, an operand of `and`). There is
no separate language of conditions on states. `for each line in lines
where c { body }` is `for each line in lines { if c { body } }`.

A **test of states** `x is S1 or S2` is an ordinary `Bool` expression: a
comparison (§3, `comparison`) whose names after `is` joined by `or` are
the set, so `lifecycle is Draft or Placed and paid` reads as `(lifecycle
is Draft or Placed) and paid`. It may stand wherever an expression may,
alone or mixed with data at any depth, when `x` is

- a dimension of the aggregate, by its name, in the aggregate's actions,
  deletions and invariants; or
- `e.d`, where `e` is an expression whose type is an entity (the loop's
  entity, a lambda's name over an owned list, ...) or an aggregate a
  command holds (`order.status is Placed`), and `d` one of its
  dimensions.

`d` and the states follow §7.3 (`E0205`, `E0206`); `x is S` on anything
else, such as a field, a parameter or an option, is `E0226` (only a
dimension has states). A constructor has no states before
it, so a dimension there is unknown (`E0205`).

```
invariants {
    pickedOrPaid: lines |> all(lambda line => line.status is Picked) or total > 0
}

action Order.confirm() {
    requires {
        readyLines: lines |> all(lambda line => line.status is Picked and line.quantity > 0)
    }

    let draft := lifecycle is Draft
    ...
}

action Order.pickAll() {
    for each line in lines where line.quantity > 0 {
        line.status: Open to Picked
    }
}

deletion Order.purge() {
    requires {
        bigDraft: lifecycle is Draft and total > 4
    }
}
```

**What runs.** A condition is worked out like any expression, on the
aggregate before the step (§12.3). A test of a dimension of the aggregate
is worked out on the aggregate's tag before the step and given to the
action's data function as a `Bool` parameter (one per dimension and
state tested, as many as the action tests); a test of `e.d` reads the
state of the entity `e` (§7.45.9), and `order.status is Placed` in a
command (§7.16) the state of the aggregate it holds.
**[Lean]**

**What the state checker reads (one reading).** The model checker (§7.6,
§11.2) reads every condition the same way, as a **tag expression**: `d is
S`, `line.d is S` for the loop's entity, `all` / `any` over an owned list
whose lambda makes one test of the entity's states (§7.14.5), and `not`,
`and`, `or`, `implies`, `true`, `false` of those. Every other part is
**data**, which for the model checker may be true or false (§7.7.1). A
rule with no test of states is a rule on data (§7.12.11).

Tag expressions are evaluated over an abstract state: `d is S` holds
when σ(d) ∈ S; `not`, `and`, `or`, `implies` have their classical meaning.
**[Lean]**

A `let` whose value tests states is read where its name is used as its
own value: `let picked := lines |> all(lambda line => line.status is
Picked)` then `if picked and total > 3 { ... }` is read as `if lines |>
all(...) and total > 3`, alone, under `not` or mixed, in an `if`
or another `let` (a `let` naming an earlier one is read through it). The
`let` and the condition read the state before the step, so the reading is
exact. A test of states inside the lambda of `all` / `any` that is not
of the item (of the aggregate, a `let` holding one, or an outer loop's
entity) is the same for every item, so the list test is read on both ways
of it: `lines |> all(lambda line => line.status is Picked or lifecycle is
Done)` as `lifecycle is Done and lines |> all(lambda line => true) or not
(lifecycle is Done) and lines |> all(lambda line => line.status is
Picked)`, the lambda worked out where a side of `and`, `or`, `implies` or
`not` is now `true` or `false`; `all` of `true` holds, `any` of `false`
does not. Repeated, every such test is out of the lambda. A rule of an **entity's** deletion that reads the entity's data or
tests its own lists is worked out where an action drops the entity
(§7.25.2). A command tests states like any expression (§7.16).

**Flagged (compiler knowledge).** The model checker cannot run `all` and
`any` from their Entia bodies over lists of any length, so it knows that
`all` / `any` with a one-test lambda mean the quantifiers of §7.14.5;
every other `all` / `any` is a call of `standard`'s function like any
other. They are imported like any function of `standard` (`function
all(List, function)`, `E0262` otherwise; a program cannot declare its own
`all`, §7.41), and the operators `not`, `and`, `or`, `implies` like any
operator; the model checker recognizes the call by name and shape and does
not type-check it as a call. This reading is **proved** in Lean
(`Entia/Core/Quantifiers.lean`, Q2): the run form the compiler makes from
`standard`'s `all` / `any` (an instance calling the lambda with each item,
then its captured values) gives `List.all` / `List.any` of the lambda over
the items (`all_body`, `any_body`), and, when the lambda tests one
dimension of an entity, exactly the quantifier's value (`all_body_evalT`,
`any_body_evalT`). With `--audit` the Lean executor checks that every
instance of `all` / `any` in the run form (marked `"standard"` with its
file) has that body (`audited_all`, `audited_any`); a program's copy of
`standard` that differs from the tool's is replaced before the check
(§1.5.5), so the bodies audited are the tool's. **[Lean]**

7.7.1 **Conditions with data in the model checker.** A condition with
data is read as the **weakest** state condition it allows: each data part
replaced by "may be true or false", so it may hold in a state when some
choice of the data parts makes it true.

- A `requires` rule with data (of an action or an aggregate's deletion)
  allows the step in a state when it may hold there; at run time it is
  worked out, and when it is false the step fails `NotEnabled` naming it
  (§7.15.1). Nothing is promised beyond that.
- An `if` or a `where` with data takes `then` where it may hold and
  `else` where it may be false (its negation read the same way), for the
  aggregate or, inside `for each`, for each entity on its own (§7.56);
  where both may, either. At run time its value picks the branch. So
  `if lines |> all(lambda line => line.status is Picked) and total > 3 {
  lifecycle: Draft to Confirmed }` confirms only where every line is
  picked, as the same `requires` would.
  The run form has one kind of `if` and one kind of rule: a condition
  whose part on data is a value worked out before the step, with the
  tests of states the value reads in it. A rule that reads data is that
  value (`Value k`, the `Bool` of one of the action's `rules`), so the
  executor and the prover read it exactly. An `if` with data keeps the
  reading above beside its value: `holds and (not fails or value)`, with
  `holds` and `fails` the two readings above and `value` its part on data
  (`Value`, a let slot, outside any loop; `Data` inside `for each`, one
  per entity), which is the value itself, so the Lean reference checks
  the same tests of states the model checker read. A checker takes
  `then` where the condition holds with the value read as `true` and
  `else` where its negation holds with the value read as `false`
  (`TagExpr::bound`, Lean `LExpr.bound`). The prover reads the condition
  with its value exact and each test over an owned list (`all`, `any`,
  `each`) as that test of the list before the step, the same in a rule, in
  an `if` and in a loop (Lean `Ctx.quantAt`), so nothing it knows is lost
  (§11.3). **[Lean]**
- An invariant with data (of an aggregate, §7.44, or of an entity, §7.45)
  is proved for every constructor and action instead of model-checked.

A condition with data may test a dimension the action moves: it is read
before the step, so `E0207` does not apply.

```
action Account.withdraw(amount: Int) {
    requires {
        positive: amount > 0
        canPay: status is Open and balance >= amount
    }

    balance := balance - amount
}

action Account.review() {
    if status is Open and balance > 1000 {
        status: Open to Frozen
    } else {
        reviews := reviews + 1
    }
}
```

7.8 **Invariants.** Every invariant must hold in every reachable abstract
state. If one does not, the program is rejected with `E0300
invariant-violated`, reported at the invariant's name, which carries a
**counterexample**: the constructor the aggregate starts with (when it has
constructors), then a shortest sequence of change actions from that start
to a violating state, plus the violating state. **[Lean]** The
counterexample is deterministic: it is the first violating path found by
breadth-first search that starts from the initial states in the order of
their constructors (a start state equal to an earlier constructor's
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
State`, joined by `, `; "the initial state" for an aggregate without
dimensions), and `expected` "holds in every reachable state". Each element
of `path` is a step `{ "action", "moves" }`: `action` is the dotted action
name (`Order.confirm`), `moves` lists `{ "dimension", "from", "to" }` for
each dimension the action moves, in the order the action writes them. The
first step is the constructor when the aggregate has any; its moves
list every dimension with its start state, in dimension order, and have no
`from`. A path is empty when the aggregate has no constructor and the default
start state violates the invariant.

7.9 Warnings (do not reject): a state that occurs in no reachable abstract
state (`W0301 unreachable-state`, at the state's name); a change or delete
action that is enabled in no reachable abstract state (`W0302 dead-action`,
at the action's name after the dot, in the action's file). constructors
have no `W0302`.

7.10 Rules on data (§7.12.11) are over-approximated as "may be true" in the
abstraction, which keeps §7.8 sound (a counterexample may then be spurious,
never a missed violation).

7.11 Nested sub-machines (dimensions inside states) are reserved
(`E0900`). Lines with their own dimensions inside an owned list are
specified in §7.14 (E5).

7.12 **Actions (decided 2026-11-29, E3; reshaped 2026-12-09, D1; aligned
with values and functions 2026-12-11, A1).** An
**action** changes an existing aggregate. Creating and deleting are not
actions: they are their own concepts, **constructors** and **deletions**
(§7.12.4, §7.12.7, §7.25). Each is a top-level declaration, one per file:

```
action Aggregate.name(params) { [requires { rule }] member } // change
constructor Aggregate.name(params) { return Aggregate { } }  // creation
deletion Aggregate.name() { requires { rule } }              // deletion
```

The `new` and `delete` action forms of E3 are gone (2026-12-09): writing
them is a plain syntax error (`E0100`).

Commands create aggregates only through constructors, change them only
through actions, and delete them only through deletions; they never assign
fields. Loading a stored aggregate is runtime hydration: it writes the
stored properties directly and is not an action.

7.12.1 **Names, parameters and rules.** An action's **dotted name** is
`Aggregate.name`. Its file sits next to its aggregate's file (§7.12.9), so an
action is always declared in its aggregate's group. Parameter names are unique
within an action (`E0221 duplicate-parameter`, at the second one, with the
first in `related`) and parameter types follow §5.2. A parameter of a change
action may not have the name of a top-level field or a state dimension of its
aggregate (`E0285 parameter-names-a-field`, at the parameter, with the field
or dimension in `related`): the body reads and changes those by their bare
names, so `note := note` would be unclear; write `note := newNote`. Wherever
an action body uses a lowerName as a value, it names a parameter, a `let`
written before it, or a top-level field of the aggregate (A2, §7.12.11;
`E0225 unknown-parameter`, with a `fix` to the closest parameter or let
name as in §5.2).

Nothing comes between the parameters and the body's `{` (`requires`,
`when`, `where` or `fails` there is `E0100`). An action's **rules** are an
optional `requires` block, the first member of its body, as in a function
(§7.19.2) and a deletion (§7.25.2):

```
action Order.ship() {
    requires {
        isConfirmed: lifecycle is Confirmed
        allPicked: not (lines |> any(lambda line => line.status is Open))
    }

    for each line in lines {
        line.status: Picked to Shipped
    }
    fulfillment: Pending to Shipped
}
```

Each rule is `name: tag_expr` (§3, `tag_rule`) or, since A2, a rule on
data, `name: expr` of type `Bool` (§7.12.11), with names unique within
the block; the conjunction of the rules is the action's **guard** (§7.3).
A `requires` block after a change is `E0100`. When a command calls an
action whose rules do not hold, the action fails with `NotEnabled` (§7.15.1).
There is no `fail` and no `fails` list (A1, 2026-12-11, tentative): rules
are the only way an action refuses, as functions never fail.
Failures with a payload may come back once real programs need them.

7.12.2 **Field edits** (change actions). `f := p` sets the top-level field
`f` to parameter `p` (since A2 any expression, §7.12.11); `f.append(p)` adds `p` to the list field `f`;
`f.remove(p)` removes it. The field must be a top-level field of the aggregate
(`E0224 unknown-field`, at the field name, with a closest-name `fix`; naming
a dimension is `E0224` too, since dimensions change only through moves). A
list edit names `append` or `remove` (`E0227 unknown-operation`, at the
operation) and needs a field of type `List<T>`. The parameter's type must be
the field's type, or, for a field `Option<T>`, `T`; for a list edit it must
be the element type `T` (`E0226 type-mismatch`, at the parameter, with the
required type in `expected` and the parameter's type in `found`). Types are
compared by name and arguments.

7.12.3 **Moves** (change actions). A move `d: A or B to C [{ field := param }]`
moves dimension `d` from one of the source states to the target state. An
action has at most one move per dimension and edits each field at most once
(`E0222 conflicting-change`, at the second one). The target state's fields
are filled in this order: a field supplied in the move's braces takes the
parameter; otherwise a field that has the same name and type in every source
state **carries** forward; otherwise a field of type `Option<T>` **carries
as an option** (§7.12.3.1); any other target field is `E0223 missing-field`
(at the target state's name, listing the missing fields in `expected`). A
supplied name that is not a field of the target state is `E0224`; supplying a
field twice is `E0222`; the parameter's type must be the field's type
(`E0226`). A `requires` rule must not mention a dimension that the action
moves (`E0207 guard-mentions-moved-dimension`, at the dimension name in the
`is` atom): the move's sources already constrain it. Several source states
are joined with `or`, the word choices use (§7.29); `|` is `E0100`.

7.12.3.1 **Carrying as an option.** A target field `f: Option<T>` that is
not supplied and does not carry carries as an option when at least one
source state has a field `f`, and every source state that has a field `f`
has it with type `T` or `Option<T>`. Its value comes from the source state
the dimension is in: a `T` becomes an option holding it, an `Option<T>` is
kept as it is, and a state without `f` gives an empty option. So `Cancelled
{ confirmedAt: Option<Instant> }` reached by `Draft or Confirmed ->
Cancelled` keeps the `confirmedAt` of a confirmed order and has none for a
draft. When no source has `f`, or one has it with another type, the field is
`E0223` as before: an option is never left empty only because nothing was
said. An `Option<T>` never carries into a `T` by itself: write `else`
(§7.12.3.2).

7.12.3.2 **`field := field else fallback`** (decided 2026-12-12, A2,
Niklas). In a move's braces, `f := f else e` where `f` is the supplied
field itself, names no parameter, `let` or field of the aggregate, and is a
field of at least one source state, reads `f` of the state the dimension is
in before the step: when that state's `f` holds something, the target gets
it (what it holds for a `T` target, the option itself for an `Option<T>`
target, a `T` wrapped for an `Option<T>` target); when it holds nothing, or
that state has no `f`, the target gets `e`. `e` has the target field's
type, and is worked out with the action's other values before any change
(§7.12.11), whether or not it is used. Each source state's `f` must be the
target's type `T` or `Option<T>` (`E0226`, at `f`). So `Draft { owner:
Option<String> }` moved by `lifecycle: Draft to Open { owner := owner else
fallback }` into `Open { owner: String }` keeps the draft's owner and takes
`fallback` when it has none. The old state's fields are also read by name
anywhere in the action's values (§7.12.12). The run form fills such a
field with `carryElse` (the let slot of `e`, §11.3).

7.12.4 **Creation** (D1, 2026-12-09). A constructor (§7.25.1) constructs
an aggregate. Its `return Aggregate { ... }` sets every top-level field
exactly once (`f := p`, typed as in §7.12.2; a missing field is `E0223` at
the constructor's name, so an `Option` field is set too, with no default;
a repeated one `E0222`) and names the start state of every dimension
exactly once (`d: State { field := param }`; `E0222` when repeated, and a
dimension left out is `E0223` at the constructor's name, A1 2026-12-11:
nothing is filled in, not even the first state). Each named state must be a
`start` state of its dimension (`E0291 not-a-start-state`, at the state's
name, with the start states in `expected`; A2, §7.1). A start state's fields
must all be supplied, since nothing carries into a new aggregate (`E0223`
at the state's name). A constructor's rules read its parameters only
(there is no prior state, §7.25.1). The **start state** of a constructor is the
abstract state it creates. A dimension name given a lowerName value, or a
field given an UpperName, is `E0224`.

7.12.5 **Step relation** (refines §7.5). A change action is **enabled** in σ
when σ(d) is one of the move's sources for every dimension d it moves and
its guard holds in σ (no `requires` block holds). Firing it sets every
moved dimension to its target at once. A change action without moves is
enabled where its guard holds and leaves σ unchanged. Field edits do not
affect the abstract state. **[Lean]**

7.12.6 Retired: the `transitions` block of E2 (§10.3).

7.12.7 **Deletion** (D1, 2026-12-09). A deletion (§7.25.2) removes the
aggregate. Its body holds only a `requires` block of named tag rules; their
conjunction is its guard (§7.3), and without a block it is enabled in every
state. It has no successor state, so it cannot break a tag invariant; it is
still subject to §7.9 (`W0302`). An aggregate without a deletion cannot be
deleted. What happens to references to a deleted aggregate is decided when
references are specified.

7.12.8 **Action order.** An aggregate's actions are ordered by the path of
their files (§10.1). Since they share a directory and the prefix `Aggregate.`,
this is the order of their names in byte order. The model checker tries
change actions and deletions in this order, and constructors define the
initial states in this order. Actions, constructors and deletions of one
aggregate share one name space (`E0200 duplicate-declaration`, at the
second, with the first in `related`): `Order.create.constructor.entia` and
`Order.create.action.entia` cannot both exist.

7.12.9 **Action files (decided 2026-11-29).** An action's file is named
after its dotted name and sits in the same directory as its aggregate's file.
There are no per-aggregate folders. The path mirrors the declaration:

```
sales/Order.aggregate.entia            aggregate Order { ... }
sales/Order.place.constructor.entia constructor Order.place(...) { ... }
sales/Order.confirm.action.entia    action Order.confirm(...) { ... }
sales/Order.purge.deletion.entia    deletion Order.purge() { ... }
```

The checks, in this order (a file that fails one is not checked further):

- The file is named `Aggregate.name.action.entia` (for a constructor
  `.constructor.entia`, for a deletion `.deletion.entia`; `E0213
  file-name-mismatch`, §1.3.1, at the declared name, with the file name in
  `found` and the required file name in `expected`). Names are compared
  exactly, including letter case. A file named like an action that holds
  anything but an action is `E0213` as well.
- `Aggregate` names an aggregate of the program (`E0218 unknown-aggregate`, at the
  aggregate name, with a `fix` to the closest aggregate name as in §5.2). A value
  is not an aggregate. An aggregate whose declaration has a syntax error in its
  name, or a reserved-concept declaration, is not reported (cascade, §3.4).
- The aggregate's file is in the same directory as the action's file
  (`E0219 action-not-beside-aggregate`, at the aggregate name, with the aggregate's
  file in `related` and the required path in `expected`). This rule implies
  the group rule of §7.12.1.

Since every action of an aggregate lives in one directory under a name made of
the aggregate name and the action name, action names are unique per aggregate by
construction; the language server lists an aggregate's actions as the files
`Aggregate.*.entia` beside it.

7.12.10 An action's body is checked against its aggregate's declaration
(§7.3, §7.12.1–§7.12.4) only when the checks of §7.12.9 pass. When the
aggregate had a member dropped for a syntax error, unknown-dimension and
unknown-field reports in its actions are skipped (cascade, §3.4).

7.12.11 **Working out values (decided 2026-12-11, A2).** A change action
may work values out with the statements and expressions of functions
(§7.17): a rule on data in `requires`, `let`, any expression after `:=`
(a field edit or a field of a move's target state), and `if` on data.

```
action Account.deposit(amount: Int) {
    requires {
        isOpen: status is Open
        positive: amount > 0
    }

    let total := balance + amount
    balance := total
    if amount > 100 {
        largeDeposits := largeDeposits + 1
    }
}

action Account.close() {
    status: Open to Closed {
        finalBalance := balance
    }
}
```

- **Names.** An expression reads the action's parameters, the `let`s
  written before it, and the aggregate's top-level fields by their bare
  names, all as they are **before the step**: in `balance := balance +
  amount` the right side is the old balance, and after `balance := total`
  a later `balance` is still the old one. A `let` follows §7.17.2 (a typed
  `let x: T := e` too); its name may not be a parameter's, a field's or an
  earlier `let`'s (`E0241`, "already a parameter, a field or a let of this
  action"). A name that is none of them is `E0225`. Dimensions are not
  values: an expression reads them with `is` only in rules and conditions
  on states.
- **Types and proofs.** Every expression is typed as in a function
  (§7.17.5); `f := e` and a supplied state field need `e` of the field's
  type (`E0226`, or the coercions of §7.17.5, so a refinement such as
  `Positive` is proved: `E0310` when the prover finds an example where it
  does not hold, §7.19). Rules on data are assumed while the body is
  proved, like a function's `requires`, so `requires { enough: balance >
  amount }` makes `balance := balance - amount` fit a `Positive` field.
  The fields of the aggregate before the step are assumed to keep their
  types' invariants.
- **Rules on data.** A rule is on data when it tests no states (§7.7) or
  mixes tests of states with data (§7.7.1), so
  `amount > 0` and `isBig(amount)` are on data. A rule on data
  has type `Bool` (`E0226`). It is part of the guard: when it does not hold
  the action fails `NotEnabled`, naming it among the broken rules
  (§7.15.1). The model checker does not see data: it takes a rule on data
  as one that may hold, so the action may run wherever its rules on states
  hold.
- **`if` on data.** `if amount > 100 { } else { }` picks a branch by a
  `Bool` expression (`E0226` for another type). Like `if` on states
  (§7.14.6) it may mention moved dimensions only with `is`, which an
  expression cannot, and the rules of branch paths apply. The model checker
  explores both branches: the action is, for the checker, one variant per
  way through its conditions on data, all with its name, and it is dead
  (`W0302`) only when every variant is.
- **When values are worked out** (§12.3). First every rule, on states
  and on data, is read on the aggregate before the step. When they hold,
  every value along the way the conditions choose is worked out, in the
  order written, still on the aggregate before the step. Only then are the
  changes made. So an `Overflow` (§12.8) in a value comes before a
  `NotFound`, `DuplicateKey` or a move's `NotEnabled` (except a move
  checked first because its state's fields are read, §7.12.12), and a value in a
  branch not taken is never worked out.
- **The old state's fields** are read by name too (§7.12.12).
- **Not yet** (`E0900`, with these construct names): in a change of an
  entity, what §7.12.13 lists (a constructor of an entity works values
  out since X1b, §7.54);
  and any of these statements in a private action (`data in
  private action`, at the action's name; §7.13). A field of an entity
  given an expression, `lines[k].f := e` and `line.f := e` inside `for
  each`, is §7.12.13. Loops, `var` and `return`
  are not action statements (`E0100`).

7.12.12 **Reading the old state's fields (2026-12-12, A2).** An action's
values (§7.12.11) read the fields of the state a dimension of the aggregate
is in before the step by their names alone, where the action says which
states that can be: a rule at the top of `requires` of the form `dimension
is A or B` (also as one side of an `and`), and a move of the dimension at
the top of the body (not inside an `if`), whose sources it must be in. The
dimension can be in the states that every such rule and move allow.

```
action Ticket.finish(day: Int) {
    status: Assigned to Closed {
        summary := "{title} done by {owner}"
        took := day - since
    }
}

action Ticket.close(day: Int) {
    let started := since else day
    status: Open or Assigned to Closed {
        took := day - started
    }
}
```

- **Type.** When every state the dimension can be in has the field with
  type `T`, the name is a `T`. When one of them lacks it or has it as an
  `Option<T>`, the name is an `Option<T>`: none for a state without it, so
  `since` above is an option in `close` (`Open` has no `since`) and a `T`
  in `finish`. States that disagree on `T` leave the name unread.
- **Names.** A field of a state is read this way only when its name is no
  parameter, field or dimension of the aggregate, and it is a field of the
  known states of one dimension only; otherwise the name means what it
  meant (`E0225` when nothing). A `let` may not take such a name
  (`E0241`). A rule in `requires` does not read them: the rules are read
  first (`E0225`). `field := field else fallback` in a move keeps its
  meaning (§7.12.3.2).
- **When.** After the rules hold, every top-level move of a dimension whose
  fields are read is checked, in the order written: when the dimension is
  not in its sources, the action fails `NotEnabled` with that move
  (§7.15.1) before any value is worked out. So `finish` on an open ticket
  fails with `status: Assigned to Closed`, not with a value. The fields
  are read as they are before the step and are assumed to keep their
  types' invariants while the values are proved.
- **Run form** (§11.3). The action carries `reads` and `checks` (the
  moves above); the reads are parameters of the action's data after its
  own, in the order of `reads`.

7.12.13 **Changing an entity from its own data (2026-12-14, E8).** Inside
a `for each`, a field of the loop's entity may be given any expression,
and the expression may read that entity's fields by `line.field`, with
everything else §7.12.11 lets a value read (parameters, `let`s, the
aggregate's fields, the old state's fields of §7.12.12). Outside a loop,
a change by identity takes an expression too, `lines[line].price :=
price * 2`; there no entity is named, so it reads what any value reads.

```entia
action Order.raisePrices(factor: Int) {
    requires {
        isDraft: status is Draft
        atLeastOne: factor >= 1
    }

    for each line in lines {
        line.price := line.price * factor
    }
    total := total * factor
}
```

- **Before the step.** `line.price` is the entity's field as it is before
  the step, like every name of §7.12.11: in `line.price := line.price *
  factor` the right side is the old price.
- **When it is worked out** (§12.3). A value inside `for each` is worked
  out for every entity of the list as it is before the step that reaches
  it: that the loop's `where` and the tests of the entity's states in the
  `if`s around it let through (states are known before the step). This
  happens in list order, at the place of the loop among the action's
  values, before any change is made. So an `Overflow` in the price of the
  third line comes before any `NotFound` of the action, and a line the
  change does not reach can never make it fail. A loop inside an `if` that
  does not run works nothing out. A condition around such a value (an
  `if`, or the loop's `where`) is an expression like any (§7.7), worked
  out for the entity: a test of the aggregate's own states in it (`if
  phase is Open`) is read on the aggregate before the step, a test of the
  entity's (`line.status is Open`, `line.parcels |> all(...)`) on the
  entity, and both may stand in one condition (2026-12-22).
- **Types and proofs.** The expression has the field's type (`E0226`); a
  refinement of the field is proved for every entity the loop can be at
  that reaches the value (under its tests of states), which keeps its
  type's invariants (§7.45), with the rules on data assumed (§7.12.11). An invariant of the aggregate that reads the list
  (`total = lines |> sum(lambda line => line.price * line.quantity)`) is
  proved with the changed entities (§7.45.9, §7.46): `raisePrices` above
  is proved with no hint, since the common factor comes out of the sum.
  An invariant of the entity itself that reads a field changed this way
  is proved with the value's expression on the entity before the step,
  with that entity's invariants assumed (§7.45.5): `line.weight :=
  line.weight + n` with `n >= 0` keeps `weight > 0`. This holds for a
  loop at any depth, also when the value reads an outer loop's entity
  (`parcel.weight := parcel.weight + line.quantity`), and an invariant of
  the outer entity or of the aggregate that reads the inner entities'
  data (`parcels |> all(lambda parcel => parcel.weight > 0)` on
  `OrderLine`) is proved with the changed entities too (2026-12-23, PLAN
  step 4).
- **Names.** The loop's name is read only inside its loop, and only its
  fields (`line.price`); it may not be a parameter's name (`E0221`, as
  for every loop, §7.14.4) nor a field's or a `let`'s name (`E0241`). A dimension of the entity is read with `is` in
  `if` on states only (§7.14.6).
- **Nested loops** (2026-12-22, X1b; any depth 2026-12-22). In a `for
  each` nested in another at any depth (`for each parcel in line.parcels`
  inside `for each line in lines`, §7.14.10, and `for each item in
  parcel.items` inside that), a field of the innermost loop's entity takes
  an expression too, which reads that entity, the entities of every loop
  around it and what a value of the outermost loop reads: `item.count :=
  item.count + n * parcel.weight * line.quantity`. One rule holds at every
  depth: it is a value of the outermost loop, worked out at that loop's
  place, for every entity of its list in list order and, for each, every
  entity of the next loop's list in list order, and so on down to the
  loop it is in, on the entities before the step. Tests of each loop's
  entity's states around it, and each loop's `where`, are read as for the
  outermost loop; conditions on data inside nested loops are §7.56. Moves
  into a state with fields work the same way (below).

  ```entia
  action Order.addWeight(n: Int) {
      requires {
          some: n >= 0
      }

      for each line in lines {
          for each parcel in line.parcels {
              parcel.weight := parcel.weight + n
          }
      }
  }
  ```

- **Moves** (2026-12-22, X1b). A field of the state a move takes an entity
  to is given an expression wherever the entity's own fields are, through
  the same values: by identity, `lines[line].status: Open to Held { reason
  := n * 2 }`, which reads what any value reads; inside `for each`, `line.status:
  Open to Held { reason := line.price + n }`, which reads the loop's entity
  too; inside a nested loop at any depth, reading the entities of the
  loops around it as well; by identity in an entity's list
  (`lines[line].parcels[parcel].status: Open to Closed { note := n + 1 }`),
  as by identity in the aggregate's list; and under `if` on states or on
  data. `field := field else
  fallback` (§7.12.3.2) carries the field of the state the entity is in,
  as for the aggregate. Inside a loop the value is worked out only for an
  entity in one of the move's sources (and that the `if`s and `where`
  around it let through), at the loop's place, in list order, before any
  change; for another entity nothing is worked out, so it can never make
  the action fail. A refinement of the state's field is proved under the
  same tests, the move's sources included, with the entity's invariants
  assumed: with `openPriced: status is Open implies price >= 1` on the
  entity, `line.status: Open to Held { reason := line.price }` fits a
  `Positive` field. A move by identity is checked like the aggregate's
  (`NotFound`, `NotEnabled` when the entity is in no source) after its
  values are worked out (§12.3).

  ```entia
  action Order.hold(n: Int) {
      requires {
          atLeastOne: n >= 1
      }

      for each line in lines {
          line.status: Open to Held {
              reason := line.price + n
              note := none
          }
      }
  }
  ```

- **By identity at any depth** (2026-12-22). A change by identity of an
  entity in an entity's list takes an expression as one in the
  aggregate's list does, at any depth: `lines[line].parcels[parcel].weight
  := weight * 2`. It reads what any value reads (no entity is named) and
  is one more value of the action, worked out where it is written; the
  identities are checked after the values (`NotFound`, §12.3).
- **Run form** (§11.3). A loop's values are its `ForEach`'s `values`,
  each a let slot and an expression in which `Param 0` is the entity before
  the step and `Param k+1` is the action data's parameter `k`. A value
  under tests of states is `Choose (test, value, field)`: the test reads
  the entity's states with `EntityState (Param 0, dim)`, and an entity the
  test does not let through gets its field as it is (never read). Inside
  the loop the field is `Set (field, Each slot)`: the value worked out for
  that entity. A proof step (§7.44) first states each slot as the list of
  the values worked out for the list's entities before the step
  (`ListMap`), then reads the entity's value from it.

  A field of a move's target state is a value of an `Option` of the
  field's type: `Choose (test, Some value, None)`, where the test includes
  that the entity is in one of the move's sources, so an entity the move
  does not reach holds none. The move fills the field with `Each slot`,
  what the entity's value holds (`CarryElseEach slot` for `field := field
  else fallback`, with the fallback so); Lean `Fill.each` and
  `Fill.carryElseEach` read it with `RAggregate.loopValue`. By identity the
  move fills it with `Let slot` (`CarryElse slot`), as a move of the
  aggregate does. Proof steps follow the move, not what it puts in
  the fields (§7.44.5).

  A value of a loop nested `d` deep (one rule for every `d >= 1`) is one
  of the outermost loop's `values`: `ListMap (EntityField (Param 0, f1),
  ListMap (EntityField (Param 0, f2), ... ListMap (EntityField (Param 0,
  fd), item)))`, where `f1` is the field of the outermost loop's entity
  that holds the next loop's list, and so on: for each entity of the
  outermost list the list, per entity of its own list, of ... the values
  of the entities of the innermost list. In `item` `Param 0` is the
  innermost loop's entity, `Param 1` the one around it, up to `Param d`
  the outermost loop's, and `Param k+d+1` the action data's parameter `k`.
  Every `ForEach` carries its number `loop`, one numbering at every
  depth: the aggregate's owned lists are loops 0 to n-1, then, per owned list of the aggregate in order, every
  path of owned lists below its entity, a list before the lists of its
  entity (`[o, i]`, `[o, i, j]`, ..., `[o, i']`; Lean `loopPaths`).
  Inside it `Set (field, Each slot)` and `Data (loop, slot)` read the
  value of its entity, found among the values of all the entities at the
  loop's path, flattened `d` times, by the entity as it is before the step
  (Lean `loopValue`). The step of the action reads it inside the maps of
  the loops around, where it may read the entity of any of them (Lean
  `Entia.Verify.eachAt`).

7.13 **Private actions (decided 2026-11-30, E4).** A
**private action** is a helper: a change action that only other actions can
call, that is never a step of its own, and after which nothing is checked.
It uses the action syntax with the marker `private` in front:

```
// sales/Order.stopFulfillment.action.entia
private action Order.stopFulfillment(note: String) {
    fulfillment: Picking or Packed to Stopped {
        note := note
    }
}

// sales/Order.cancel.action.entia
action Order.cancel(reason: String) {
    requires {
        isPlaced: lifecycle is Placed
    }

    lifecycle: Placed to Cancelled {
        reason := reason
    }
    stopFulfillment(reason)
}
```

An action without `private` is **public**. Only public actions are steps
(§7.5), only public actions can be called by commands (a later milestone),
and invariants (§7.8) and, later, data rules are checked only in the states
between public actions. The marker `private` is not a keyword: it is a
lowerName that acts as a marker only in front of `action` at the start of a
file, as `constructor` and `deletion` do before a dotted name.

7.13.1 **Forms.** A private action is a change action (§7.12.2–§7.12.3):
it has an optional `requires` block, moves and field edits. `private` in front of
`constructor` or `deletion` is reserved (`E0900 not-yet-supported`,
construct `private constructor` / `private deletion`, at the marker). Private actions follow
every rule of §7.12 for their own body, file name and place (§7.12.9).

7.13.2 **Calls.** A change action's body (public or private) may contain
**calls** `name(arg, ...)`, one body member each. A call names a private
action of the same aggregate, without the aggregate prefix (`E0228
unknown-action`, at the name, with a `fix` to the closest private action
name as in §5.2). Naming a public action is `E0229 calls-public-action`, at
the name: a public action is a step, and steps do not nest. Arguments are
the caller's parameters (§7.12.1, `E0225`) and match the callee's
parameters by position: the count must be equal (`E0230
argument-count`, at the call, with the callee's count in `expected`), and
each argument's type must be the parameter's type (`E0226`). A constructor
cannot contain calls yet (`E0900`, construct `call in constructor`).

7.13.3 **Expansion: a call is pasted in, not run in sequence.** The
**expansion** of a change action is its own moves and field edits plus the
expansions of the actions it calls, with each callee's parameters replaced
by the call's arguments, written in body order with each call replaced by
its callee's expansion. Its guard is the conjunction of its own `requires` rules and
the guards of the expansions it calls. A public action's step (§7.12.5) is
its expansion: every guard and every move source reads the state **before**
the public action, and all moves of the expansion fire at once. There is no
state "after" a private action.

The rules that §7.12.3 states for one action apply to the whole expansion:
a dimension moves at most once and a field is edited at most once (`E0222`,
at the second one in expansion order; when it lies inside a callee, at the
call that brings it in, with the first one in `related`), and no `requires` rule in
the expansion mentions a dimension that the expansion moves (`E0207`, at the
`is` atom when it is in the caller's own `requires` block, otherwise at the call that
brings it in). Because of these rules the order of moves and calls in a body
does not change the step. **[Lean]**

7.13.4 **No recursion.** The calls of an aggregate's actions must not form a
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

7.14 **Entities and action logic (decided 2026-11-30, E5).** An aggregate
can own a list of **entities**: keyed parts with their own state
dimensions, such as the lines of an order. An action can change them: one
entity by its key, or every entity with `for each`. Bodies get `if` on state
tags, and guards, `if` conditions and invariants get the quantifiers `all`,
`any` and `no`. Every action is still one atomic step (§7.5) that always
ends: there is no `while`, no recursion (§7.13.4), and `for each` runs only
over an owned list.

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
    Cancelled {}

    transitions {
        Open to Picked
        Picked to Shipped
        Open or Picked to Cancelled
    }
}

// sales/Order.aggregate.entia
aggregate Order {
    lines: List<OrderLine>

    lifecycle: OrderLifecycle   // state OrderLifecycle { start Draft {}, Confirmed {} }
    fulfillment: Fulfillment    // state Fulfillment { start Pending {}, Shipped {} }

    invariants {
        shippedMeansLinesDone: fulfillment is Shipped implies lines |> all(lambda line => line.status is Shipped or Cancelled)
    }
}

// sales/Order.pickLine.action.entia
action Order.pickLine(line: Identity<OrderLine>) {
    requires {
        isConfirmed: lifecycle is Confirmed
    }

    lines[line].status: Open to Picked
}

// sales/Order.ship.action.entia
action Order.ship() {
    requires {
        isConfirmed: lifecycle is Confirmed
        allPicked: not (lines |> any(lambda line => line.status is Open))
    }

    for each line in lines {
        line.status: Picked to Shipped
    }
    fulfillment: Pending to Shipped
}
```

7.14.1 **Entities.** `entity Name { members }` declares an entity: fields
and zero or more state dimensions. Its dimensions follow §6.1 and §7.1–§7.2
(`E0203`, `E0204`, `E0217`), and it may have invariants over them
(§7.14.8). An entity has
exactly one field marked `identity`, written in front of the field
(`identity lineId: String`), of type `String`, `Int` or `Date`, or a value
of those (§7.35). An identity is **unique in its aggregate for each entity
type** (decided 2026-12-12; before, only within one list): no two entities
of one type have the same identity, whichever owned lists of the aggregate
hold them, so `lines` and `backorders`, both `List<OrderLine>`, never
share an identity. Entities of different types may. This also covers
entities owned by entities, once those exist (PLAN.md E7). An action that
would break this fails with `DuplicateKey` (§7.14.3, §12.3), and so does a
constructor a command calls (§7.54.4); a call that does so on every run
is a build error (`E0246`, §7.16.4). An entity always has its identity: the
program sets it (a counter field of the aggregate numbers entities, in
plain Entia), and `Unidentified<T>` (§7.34) is for aggregates only. How a
store keys entities (a compound key with the aggregate's identity, or a
hidden key of its own) is the store's business, not the language's. A missing identity (at the entity's
name), a second one (at the second `identity`, with the first in
`related`), an identity of another type, and `identity` on a field of a
value or of a state are `E0233 invalid-key`, at `identity`
unless stated. An aggregate may mark one field `identity` too (§7.33, I4). (Before A1 the marker was `key`, written after the type.) A value is immutable: a
state dimension in a `value` is `E0239 state-in-value`, at the dimension's
name. An entity lives only inside its aggregate. Its type may only be the
element type of a `List` field declared directly in an aggregate, called an
**owned list**, or the type of an action parameter (§7.14.3), as itself or
as the element of a `List` (§7.12.4). Any other use (a plain or `Option`
field, a field of a value or of another entity, a nested `List`, a
state-carried field) is `E0232 misplaced-entity`, at the type name.
Entities embed in the aggregate's document (CONTEXT "Persistence"): an owned
list is part of its aggregate, not a set of references. An entity's **tag**
is the tuple of its dimensions' states, in dimension order; an entity
without dimensions has the one empty tag. Something that needs its own
lifecycle across aggregates is an aggregate, and nested sub-machines stay
reserved (§7.11).

7.14.2 **Reading entity tags.** An entity's dimension is never read with a
plain `is` test at the aggregate level (`E0205`). Entities are read through
the quantifiers of §7.14.5, and inside a `for each` through the loop name
(§7.14.4).

7.14.3 **One entity, by identity.** A change action's body may contain
members that address one entity of an owned list by a parameter of type
`Identity<Entity>` (`line: Identity<OrderLine>`; `E0225`, `E0226` for a
parameter of another type). A command passes the identity field's value as
a literal (`order.pickLine("L1")`):

- `lines[p].d: S to T [supplies]` moves dimension `d` of that entity, like
  a move (§7.12.3) on the entity's dimensions and state fields (`E0205`,
  `E0206`, `E0222`, `E0223`, `E0224`).
- `lines[p].f := q` sets the entity's top-level field `f` (§7.12.2 rules;
  `E0224` for an unknown field). Setting the identity is reserved (`E0900`,
  construct `assign key`).
- `lines[p].f.append(q)` and `lines[p].f.remove(q)` edit the list field `f`
  of the entity, exactly as `f.append(q)` and `f.remove(q)` edit a list
  field of the aggregate (§7.12.2: `E0227`, `E0226`; `E0224` for an unknown
  field). Like `:=`, an edit needs the entity to exist, and a field of one
  entity is changed once along a branch path (`E0222`, at the second).

The list must be an owned list of the aggregate (`E0224`). All such members
of one list along one branch path (§7.14.6) use the same identity parameter (`E0234
several-entities-addressed`, at the second key, with the first in
`related`); to change several entities, use `for each`. The action succeeds
only if an entity with that identity exists (otherwise it fails with `NotFound`,
§7.15.1) and every moved dimension of that entity is in one of its move's
sources (otherwise `NotEnabled`).

`lines.append(p)` takes a parameter of the entity type; the new entity is
in the start states its constructor named, with their fields (§7.25.3;
since 2026-12-12 any `start` state, §7.1). An identity already in the list makes the
action fail with `DuplicateKey` at the append; one that, when the body has
run, an entity of another owned list of the same entity type has too makes
it fail with `DuplicateKey` then (§7.14.1, §12.3, 4). Entities are only ever made by their constructors (§7.25.4),
so the argument comes from a command that wrote `Line.name(args)`.

An entity of an owned list is removed by calling one of its deletions on
it (D1, 2026-12-09; written this way since A1): `lines[p].drop()`, where
`p` is an `Identity<Line>` parameter and `drop` names a deletion
`deletion Line.drop() { requires { ... } }` beside the entity's file. It
removes the entity with that identity (`NotFound` when there is none) when
the deletion's rules hold for that entity's states (`NotEnabled` otherwise;
the rules are tag rules over the entity's own dimensions). A plain
`lines.remove(p)` on an owned list is `E0269 remove-needs-deletion`; an
unknown deletion is `E0228`, with a `fix` to the closest one. An entity without deletions cannot be removed. Replacing an owned list in a change action
(`lines := p`) is reserved (`E0900`, construct `assign owned list`).

Along one branch path (§7.14.6), and together with what the action calls
(§7.13.3), an owned list gets at most one of: members by key, one `append`,
one `remove`, one `for each` (`E0222`, at the second, or at the call).
After an `if`, a list counts as changed in the way its branches changed it:
when any branch used `append`, `remove` or `for each`, no member may follow.

7.14.4 **`for each`.** The member `for each x in lines [where c] { members
}` changes every entity of an owned list (`E0224` when `lines` is not one).
`x` is a new lowerName for the current entity (`E0221` when it equals a
parameter). Its members are:

- `x.d: S to T [supplies]`: a move of the entity's dimension. Inside
  `for each` a move is a filter, not a requirement: an entity whose tag for
  `d` is not in `S` is left as it is. A dimension may have several moves
  when their source sets are disjoint (`E0222` when they overlap), so
  `x.status: Picked to Shipped, x.status: Open to Cancelled` is one
  mapping. Every move reads the tag before the step.
- `x.f := p`: sets a field of the entity.
- `x.f.append(p)`, `x.f.remove(p)`: edit a list field of the entity
  (§7.14.3). The edit reads the list as it was before the step.
- `if` (§7.14.6).

Anything else inside `for each` (aggregate moves and edits, members by key,
list edits, calls, a nested `for each`) is `E0235 not-allowed-in-for-each`,
at the member. A member or atom that names another entity than `x`, or an
entity outside a `for each`, is `E0225`. `where c` is short for wrapping the
members in `if c { ... }` (any condition, on states, on data or both, §7.7). Conditions may read `x.d is S`, the aggregate's
tags and quantifiers, and quantifiers over `x`'s own lists (§7.14.10). Every entity is changed independently, from the state
before the step; an empty list changes nothing. **[Lean]**

7.14.5 **Quantifiers (Q1, 2026-12-12).** `lines |> all(lambda line =>
line.d is S)` and `lines |> any(lambda line => line.d is S)` (or
`all(lines, lambda line => ...)`, §7.38) are atoms of a tag expression
(§7.7) usable in `requires` rules, `if` conditions and invariants; "none
is" is `not (lines |> any(...))`. `all` holds on an empty list, `any` does
not. `lines` must be an owned list (`E0224`), the lambda has one name and
its body is one test `name.d is S` of that name for the model checker to
read it as a quantifier (any other lambda, such as `lambda line =>
line.status is Picked and line.quantity > 0`, is data for it, §7.7); `d`
and `S` follow §7.3 on the entity's dimensions. `E0207`
does not apply to quantifiers: the rule `allPicked: not (lines |>
any(lambda line => line.status is Open))` together with a `for each` that
moves the statuses is the intended use.

7.14.6 **`if`.** The body member `if c { members } [else if c2 { ... }]
[else { members }]` is allowed in change actions (public and private) and
inside `for each`. Its conditions are tag expressions (§7.7) and
read the state before the step, so unlike `requires` rules they may mention
dimensions the action moves (`E0207` does not apply): `if` chooses which
changes happen. A **branch path** is one way through the `if`s of a body.
The rules of §7.12.3 apply along each branch path: a dimension moved in a
branch and outside it, or in a branch and in an `if` nested in it, is
`E0222`; the two branches of one `if` may move the same dimension. Calls
inside `if` are reserved (`E0900`, construct `call in if`). Conditions on
data (`quantity > 0`) are §7.12.11 (A2). An action
with `if` behaves as a set of **variants**, one per branch path, each with
the guard `requires ∧ path conditions`; exactly one variant applies in any
state. **[Lean]**

7.14.7 **Checking.** The abstract state (§7.4) gets, per owned list, a
**capped count** per entity tag: none, one, or many (two or more). An
aggregate without constructors starts with every owned list empty. A
constructor sets every owned list from a parameter (§7.12.4), so it starts the
list with none, one or many entities in each **start tag** (a tag whose
state in every dimension is marked `start`, §7.1) and none in any other
tag. A member by key moves one entity of any tag that its
move sources allow (so many can become one or stay many); `append` adds one
entity in any start tag; `remove` takes away one entity of any tag; a `for
each` maps every count exactly. The quantifiers read the counts exactly.
This is a simulation of the real lists, so the checker stays sound: it
never accepts a program that a real run can violate. **[Lean]** The counts
make the abstract state finite (3 to the power of the number of entity
tags), but a counterexample can be spurious: it may need a history that no
real run with that many entities has. An `E0300` whose path goes through a
state with an entity in an owned list carries `"approximate": true`;
replaying it with real entities is a later step.

So that checking stays fast, the owned lists of one aggregate may have at
most 8 entity tags together (per list the product of the state counts of
its entity's dimensions, summed over the lists); more is reserved (`E0900`,
construct `more than 8 entity tags`, at the list field that crosses the
limit).

Reports. In `found`, each owned list shows its nonzero counts after the
aggregate's tags: `lines: status is Picked ×1, status is Shipped ×2+`, or
`lines: none`. In `path` (§7.8.1), a change of an owned list is a move
object with `list` and `entities`: a move of entity states is `{ "list",
"dimension", "from", "to", "entities": "one" | "each" }` (`from` is the
state of the one entity, or the move's sources joined with ` or `), an
`append` is `{ "list", "to": tag, "entities": "one", "edit": "append" }`, a
`remove` is `{ "list", "from": tag, "entities": "one", "edit": "remove" }`,
where a tag is written like in `found` (`status is Open`); a creating step
adds `{ "list", "entities": "none" | "one" | "many" }` per owned list. A
`for each` lists the moves it writes, whether or not an entity matched.
`W0301` also reports, at the state, entity states that no entity of the
owned list is ever in. An action none of whose variants is ever enabled is
`W0302`.

7.14.8 **Invariants in an entity (decided 2026-12-04, E6).** An entity may
declare invariants, written like an aggregate's (§7.7, `E0216`):

```
entity OrderLine {
    identity lineId: String

    status: LineStatus     // state LineStatus { start Open {}, Shipped {} }
    payment: LinePayment   // state LinePayment { start Unpaid {}, Paid {} }

    invariants {
        shippedMeansPaid: status is Shipped implies payment is Paid
    }
}
```

Its atoms read the entity's own dimensions (`E0205`, `E0206`). It cannot
read the aggregate that owns it, or its sibling entities: a dimension of
the aggregate is `E0205`, and a quantifier is `E0224`, because an entity
owns no lists yet (PLAN.md E7). The invariant holds for **every entity of
every owned list of that entity type**, in every reachable state of the
owning aggregate: it means the same as a quantifier over the whole
condition would in the aggregate. It is checked with the aggregate
(§7.14.7): the counts say exactly whether some entity has a tag that breaks
it. A violation is `E0300` at the invariant's name in the entity's file;
its message names the invariant with the list (`lines.shippedMeansPaid`),
and its path and `found` are the aggregate's (§7.8.1). An entity that no
aggregate owns is not checked. **[Lean]**

7.14.9 **`Identity<Entity>` is a type of its own (decided 2026-12-09,
built 2026-12-11, I1; changed 2026-12-11, I2).** `Identity<E>` of an
entity `E` is the type of `E`'s identity. It is a value with one field,
`value`, whose type is the type of `E`'s `identity` field, its **base**
(`String` for `identity lineId: String`). Nothing converts to or from it
on its own:

- an identity is made in four ways: the identity field of the entity holds
  one, so a constructor sets it from a parameter of type `Identity<E>`
  (`lineId := lineId`; a parameter of the base is `E0226`); written as a
  value, `Identity<OrderLine> { value := code }`, from an expression of
  its base (the only type written with a type argument in an expression;
  another is `E0226`, a missing `value` `E0223`, another field `E0224`);
  a **literal** of its base written where the identity is expected
  (`order.pick("L1")`, `line = "L1"`), as any literal takes the type
  expected where it stands; and, for a command, its argument (§7.26.6),
  read as the base, one that is not (`abc` for an `Int` identity) being a
  `BrokenInvariant` with `invariant` `"Identity"`;
- `id.value` is the value it holds, of the base; it has no other field
  (`E0224`);
- an identity never fits where its base or anything else is expected: a
  parameter, `let` or result of type `String` given an identity, or the
  identity named inside a text (§7.30.2), is `E0226 type-mismatch`; show
  it through a `let` of its `value`;
- no expression of its base becomes an identity except a literal: a
  `String` parameter, `let`, function result or text with names where an
  `Identity<OrderLine>` is expected is `E0226`, at the expression, also
  inside a `List` or an `Option`;
- it is compared with `=` and `/=` only with an identity of the same
  entity or a literal (`E0226` at the other side otherwise);
- the identities of two different entities never fit each other and are
  not compared, whatever their bases (`E0226`).

That `value` has the type of the entity's identity field is **compiler
magic**, accepted by Niklas 2026-12-11: `standard` declares the type as
`intrinsic type Identity<Item: Entity>` and the compiler fills in its
field, as if it had generated `value Identity<OrderLine> { value: String }`
for each entity. A general way to say it in Entia (an open idea:
`value: identity of Item`) waits for a second use.

**Aggregate ids behave the same (I3, Niklas 2026-12-11: "i want
aggregates and entity ids to behave the same way").** An aggregate that
declares its identity (§7.33, I4) has an `Identity<A>` exactly as an entity
has, over the type of its identity field. Every aggregate declares one
(§7.36, I8).

When the program runs an entity's identity is its base: Core (§11) and the
run form (§11.3) have the base, and `id.value` and `Identity<E> { value :=
x }` are `x` itself. An aggregate's id keeps its own type in the run form;
`id.value` and making one from a number are the same 64-bit number there.
Nothing is checked at run time beyond reading a command's argument. That this changes nothing that runs, and that no type becomes an
identity it was not already, is `proofs/Entia/Core/Identity.lean`.
**[Lean]**

7.14.10 **Entities that own entities (decided 2026-12-04, E7; checking
built 2026-12-12 as E7a).** An entity may own lists of entities, as an
aggregate does (CONTEXT "Entities work like aggregates", full parity):

```
// sales/Parcel.entity.entia
entity Parcel {
    identity parcelId: String

    state: ParcelState        // state ParcelState { start Packed {}, Sent {} }
}

// sales/OrderLine.entity.entia
entity OrderLine {
    identity lineId: String
    parcels: List<Parcel>

    status: LineStatus

    invariants {
        shippedMeansSent: status is Shipped implies parcels |> all(lambda parcel => parcel.state is Sent)
    }
}

// sales/Order.addParcel.action.entia
action Order.addParcel(line: Identity<OrderLine>, parcel: Parcel) {
    lines[line].parcels.append(parcel)
}

// sales/Order.sendParcel.action.entia
action Order.sendParcel(line: Identity<OrderLine>, parcel: Identity<Parcel>) {
    lines[line].parcels[parcel].state: Packed to Sent
}

// sales/Order.ship.action.entia
action Order.ship() {
    requires {
        allPicked: lines |> all(lambda line => line.status is Picked)
    }

    for each line in lines {
        line.status: Picked to Shipped
        for each parcel in line.parcels {
            parcel.state: Packed to Sent
        }
    }
}
```

1. **Declaring.** A `List<E>` field of an entity, where `E` is an entity,
   is an **owned list** of that entity (§7.14.1 lifts `E0232` for it). An
   entity that owns itself, directly or through other entities, is
   reserved (`E0900`, construct `entity that owns itself`, at the type
   name). Identities stay unique in the aggregate per entity type, at any
   depth (§7.14.1): `DuplicateKey` when an append would break it.
2. **By identity, through several lists.** `lines[l].parcels[p]` names one
   parcel of one line; every step needs a parameter of the identity of that
   list's entity (`E0226`). After it come the members of §7.14.3:
   a move `.d: S to T`, `.f := q`, `.f.append(q)`, `.f.remove(q)`, and
   `.drop()` with a deletion of the parcel's entity. `lines[l].parcels.append(q)`
   appends to the line's list (`q` of type `Parcel`). The action fails with
   `NotFound` when the line or the parcel is missing. The rules of §7.14.3
   (one identity per list along a branch path, `E0234`; one kind of change
   per list, `E0222`) hold at every level: one line may have its own move
   and changes in its parcels, all by the same `l`.
3. **Nested `for each`.** Inside `for each x in lines`, the member
   `for each y in x.parcels { members }` changes every parcel of every
   line, with the members of §7.14.4 on `y`. Not allowed inside `for each`
   (`E0235`): appending to or dropping from `x.parcels`, and `x.parcels[p]`.
4. **Quantifiers read one level down.** In an entity's invariants, `parcels |>
   all(lambda parcel => parcel.state is Sent)` reads the entity's own list (§7.14.5). On the
   aggregate, `lines.parcels |> all(lambda parcel => parcel.state is Sent)` is `E0224` (the message
   says to write an invariant in `OrderLine` and quantify over `lines`).
   A condition in `for each` may read the loop entity's own lists, one
   level down (built 2026-12-22, E7):

   ```
   action Order.shipSent() {
       for each line in lines {
           if line.parcels |> all(lambda parcel => parcel.state is Sent) {
               line.status: Picked to Shipped
           }
       }
   }
   ```

   `all`, `any` and `no` over `line.parcels` read the line's list as it was
   before the step, like every condition there (§7.14.4); `all` of an empty
   list is true. A list the loop entity does not own is `E0224` (with a
   suggestion). The aggregate's check takes such a condition as "may hold
   either way" per line, so lines of one tag may split between the two
   branches (Core `Sub`, §11, lowered per §11.2); the level of the loop
   entity's type (item 5) reads it exactly, so an invariant like
   `shippedMeansSent` is proved for `shipSent` and broken by the same
   action with `any`. Such conditions split the entities of one tag into
   **classes** (the tag, and where the body takes it); one `for each` may
   count at most 8 classes and read at most 8 different such conditions,
   which keeps its lowering within what 8 entity tags give without them.
   More is reserved (`E0900`, construct `more than 8 entity classes in for
   each`, at the action's name), reported before any state is checked.
   A `for each` without such conditions has at most as many classes as
   entity tags, so it never meets the limit. A change in an inner `for
   each` that names an outer loop's entity is `E0225`: inside, only the
   inner loop's entity changes. A condition there may read the entities of
   all the loops around it, at any depth: their data, and their states
   and lists alone or mixed with data (`where line.status is Open and
   parcel.weight > limit`). For each entity of the inner loop such a test
   is fixed, so the checks read it as a part on data, decided by its value
   (§7.7.1; case `rules/outer-loop-states`).
5. **Checking, level by level.** The aggregate is checked as before
   (§7.14.7): its abstract state counts the tags of its direct entities
   only; changes deeper down count as "the line must exist". Then every
   entity type that owns lists is checked as its own small machine, its
   **level**: its own dimensions plus capped counts of the tags of its
   direct entities, the 8-tag limit applying per level. Its start states
   come from the entity's constructors (they fill its lists from
   parameters: none, one or many). Its steps are what each action of every
   aggregate can do to one entity of that type: the members by identity
   that reach it, and the `for each` bodies that run on it. Anything such
   a step would read outside the entity (the aggregate's states, its
   rules, the entity's siblings) is taken as "may hold either way". An
   invariant of the entity that reads its own lists is checked here; one
   that reads only its own dimensions stays exact on its owner (§7.14.8).
   This is sound (a program whose entity can really break an invariant is
   never accepted) and may give false alarms: every `E0300` of a level is
   `"approximate": true`. Its message names the entity (`invariant
   shippedMeansSent of OrderLine may be violated`), its path starts with
   the entity's constructor and lists the actions as `Order.ship`, and
   `found` shows the entity's tag and the counts of its lists (`status is
   Shipped, parcels: state is Packed ×1`). `W0301` reports states of the
   level's entities that no entity reaches; a level has no `W0302`.
6. **Core** (§11) gets `levels`: one lowered-checkable aggregate per
   entity type that owns lists, built from the program by the front end
   (§11.4). An external model checker checks them after the aggregates and
   answers in the same order.
7. **Running** (E7b): a change through a path runs like a change by key
   (§12.3, 3) one level at a time: every list on the path is read on the
   step's state before it, a missing identity at any level is `NotFound {
   key }` with that level's identity, and a move at the end is not a
   filter (`NotEnabled` with the innermost key). A nested `for each` runs
   over the loop entity's list as it was before the step. Identities stay
   unique per entity type in the whole aggregate at every depth (§12.3,
   4).
8. **Proved** (E7c): Lean works out, from the run form alone, every body
   an action can be on one entity of a type that owns lists
   (`proofs/Entia/Core/Levels.lean`), and the audit checks that the
   front end's level has each one (§11.4). `levels_safe`
   (`LevelRun.lean`, no `sorry`): when the checker accepts a level that
   covers the program, every entity of its type, at any depth, in every
   aggregate a command produces, satisfies the level's invariants.
   A condition on the loop entity's own lists (item 4) is covered by the
   same proofs: the semantics of `for each` (`Tags.lean`) takes, per
   entity, what its own lists answer (an oracle the executor fills in
   from the entity before the step, `subOf`), `lower_steps` holds for
   every such answer, and on the entity's level `Sub` becomes the exact
   `All` / `Any` (`tcond_eval`).

7.15 **Failure (decided 2026-11-30, E5; changed 2026-12-11, A1).** An
action either **succeeds**, making all its changes as one step, or
**fails**, making no change at all and returning one failure to its caller
(a command gets it as a typed result). A failed action is not a step.

7.15.1 **Built-in failures.** Every change and deletion can fail with
`NotEnabled` (a `requires` rule is false, or a moved dimension is in none
of its move's sources), and an action with members by identity, `append` or
an entity deletion with `NotFound { key }` or `DuplicateKey { key }`
(§7.14.3; `DuplicateKey` also when two owned lists of one entity type
would share an identity, §12.3, 4). These are the only failures. A `requires` rule is what a client
can show before trying (a disabled button with its reason).

`NotEnabled` says what did not hold (A2, 2026-12-11), in a `broken` list
beside its name, like `BrokenInvariant` (§7.26.6):

```
{ "name": "NotEnabled", "broken": [ { "rule": "isConfirmed" }, { "rule": "hasLines" } ] }
```

- When the action's rules do not hold, **every** rule that is false is
  listed, in expansion order (§7.13.3): `{ "rule": "isConfirmed" }`; a
  rule written in a private action the action calls also names that
  action: `{ "rule": "isMains", "action": "Door.arm" }`.
- When a move's dimension is in none of its sources, the move as
  written: `{ "move": "lifecycle: Draft to Confirmed" }`; for an entity's
  move by identity, with its key: `{ "move": "status: Open to Picked",
  "key": "L1" }`.
- When an entity's deletion does not hold, every false rule of the
  deletion, with the deletion and the key: `{ "rule": "notShipped",
  "deletion": "OrderLine.drop", "key": "L2" }`.

The rules are all read on the state before the step, so the list does not
depend on their order; only the first thing that fails (§12.3) gives a
list.

7.15.2 **No `fail` in actions (A1, tentative).** Since A1 an action refuses
only through its `requires` block: the members `fail Name { ... }` and the
header clause `fails A or B` are gone (plain `E0100`), like functions,
which are total (CONTEXT "Functions never fail"). Niklas (2026-12-11):
this "seems limiting, but we will go with your suggestion for now". Named
failures may come back after a few real cases need them. The retired
codes are listed in §10.

7.15.3 **Checking.** Counterexample paths contain only successful steps.

7.16 **Commands: one kind (2026-11-30, W1; one kind since 2026-12-23).**
A **command** is the part of a program that does something: it makes
aggregates and entities with their constructors, calls their actions and
deletions, and, when its body begins with a `uses` block, calls the
operations of those effects (§7.26). There is **one kind** of command
(Niklas, 2026-12-22: "there should only be one kind of command where
effects are optional"): whatever a command with a `uses` block may do, a
command without one may do too, through the same checker, run form,
prover, code generator and Lean reference. A command without a `uses`
block simply has no effects. The first kind of W1, a command of literal
arguments only, is gone (PLAN.md, "one kind of command").

```
// sales/demoOrder.command.entia
command demoOrder() {
    let line := OrderLine.create("L1", 3)
    let order := Order.create("A-1001", [line])
    order.confirm()
    order.pickLine("L1")
    order.ship()
}
```

7.16.1 **Declaration.** `command name(params) { body }` is a top-level
declaration, one per file (§1.3); `name` is a lowerName and the file is
`name.command.entia` (§1.3.1, `E0213`). Command and function names are
unique in the program, together (`E0200`). A command may sit in any
directory. Its parameters follow §7.26.4 ("Parameters"); its body is the
body of §7.26.4, after the optional `uses` block (§7.26.3). A command
without parameters is written `command name()`; `command` without `()` is
reserved (`E0900`, §9). A command whose body has a member dropped for a syntax error
reports no `E0240` (cascade, §3.4).

7.16.2 **Calls of constructors, actions and deletions** (§7.28.2, §7.54.2),
in the order written:

- `let x := Aggregate.name(args)` runs a constructor of the aggregate,
  `let x := Entity.name(args)` one of the entity. `Aggregate` or `Entity`
  must be one of the program, imported where it is declared in another
  folder (§1.5; `E0262`); a name that is no aggregate, entity or effect is
  `E0218`, at the name. `name` must be one of its constructors (`E0228`,
  at the name, with a `fix`). The call is the whole value of the `let`:
  elsewhere, also as the argument of another call, it is `E0900`,
  construct `constructor outside a let` (until PLAN.md step 5, "one body
  language everywhere"; give it a `let` of its own).
- `x.name(args)` as a statement of its own calls a public action or a
  deletion of the aggregate in the let `x` (`E0228` with a `fix`; `E0242`
  for a private action; `E0243` for a constructor). `x` must be a `let`
  that holds an aggregate (`E0226` otherwise); an unknown name is `E0240`,
  at the name.
- The arguments are expressions, checked against the parameters as for a
  function call (§7.17.5: `E0230` for the count, `E0226` for a type, and
  the obligations of §7.23.3 for a refinement). A parameter that is a
  reference to an aggregate takes an `Identity<Aggregate>`: the identity
  of a let, `order.assign(ann.key)`, or a literal of its base (§7.14.9).
  A record literal of an entity is `E0268`, in every expression: an entity
  is made by its constructor.

**Deleting.** `x.purge()` calls the deletion `purge` (§7.25.2). When its
rules hold, the aggregate in `x` is gone: a later use of `x`, as a
receiver or in an expression, is `E0244 used-after-delete`, at the name,
with the deletion in `related`; after an `if` or `when`, `x` is gone when
one of its branches deleted it. A deletion inside a loop of an aggregate
made before the loop is `E0244` too: it would run on every round. An
aggregate no store holds (one made by a constructor or given its
identity in this command, and not given to `insert`) is deleted by its
deletion alone. One a store holds is deleted through that store: the
deletion's call is given to the store's `delete`, `FileDb.delete(
order.purge())` (§7.28.3; decided by Niklas 2026-12-23: an action or a
deletion never uses an effect, so only the command touches the store).
`order.purge()` alone on one a store holds is `E0299 store-deletion`,
and so is a store's `delete` of one no store holds.

7.16.3 **Literals.** A literal in any expression is read as its place
says (§7.17.5):

| Literal | Fits |
|---|---|
| Integer (`3`, `1_000`) | `Int`; also `Decimal` |
| Decimal (`12.50`) | `Decimal` |
| String (`"A-1001"`) | `String`; `Date` when it is a calendar date `YYYY-MM-DD`; `Instant` when it is `YYYY-MM-DDThh:mm:ss` with an optional fraction and a final `Z`; an `Identity<T>` whose base is `String` |
| `true`, `false` | `Bool` |
| `none` | `Option<T>` |
| a literal that fits `T` | `Option<T>` (the option then holds it) |
| `[a, b]` | `List<T>` when every element fits `T` |
| `Name { field := value }` | the value `Name` (an entity here is `E0268 entity-literal`) |

An Integer above 9223372036854775807, and a String given for a `Date` or
`Instant` that is not one, are `E0245 invalid-literal`, at the literal. A
`Name { }` literal gives every field of the value exactly once (`E0224`
for an unknown field, at its name; `E0222` for a repeated one; `E0223` for
missing ones, at `Name`, listing them in `expected`).

7.16.4 **What a command means** is §12.2: its statements run in order; a
failing call (a rule of a constructor, action or deletion that is false, a
duplicate identity, `NotFound`, `Overflow`) ends it with nothing kept
(CONTEXT "Commands coordinate across groups").

**A call that fails on every run is a build error** (decided 2026-12-23 by
the coordinator while Niklas was away, Option A; the alternative was to
find it only when the command runs). The prover reads every command, in
every branch of `if` and `when` and in every loop, with what it knows
there (§7.19.3): the arguments as expressions, and what a constructor
made (its fields from its arguments, its entities with their identities
and start states). When it proves that a call fails wherever it is
reached, and that some run reaches it, the build reports it at the
call's name:

- a rule of the constructor, action or deletion called that is false on
  every such run is `E0310`, naming the rule (its tests of states are read
  as any state, so only its part on data decides);
- two entities of one type with one identity anywhere in what a
  constructor makes (§7.14.1, §7.54.4) is `E0246`, naming the type.

A call that fails on some runs only is no error: it fails when it runs,
as §12.3 says. A call that no run reaches (inside `if x > 0 and x < 0`) is
no error either. The prover does not model the states of an aggregate an
action gave back (§7.28.8), so a rule on states alone is never found false
here. This replaces the checks a command of literals had (§7.45.4: a
constructor's rules proved for the literals; `E0246` across list
literals), and holds wherever the call is.

7.17 **Functions and expressions (decided 2026-12-08, X1).** A **function**
is a pure computation: it takes values, gives one value back, changes
nothing and reads nothing but its parameters. This milestone has functions
over values and built-in types, an expression language for their bodies,
and running a function without parameters (§12.8). Calling a function from
an action or a command, `requires`, and expressions in invariants and in
action bodies come later (§9).

```
// shared/add.function.Money.Money.entia
function add(a: Money, b: Money): Money {
    return Money {
        amount := a.amount + b.amount
        currency := a.currency
    }
}

// shared/demoMoney.function.entia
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

7.17.1 **Declaration.** `function name(params): Type { lets, return result }` is
a top-level declaration, one per file (§1.3); `name` is a lowerName and
the file is `name.function.Types.entia`, with the types of the parameters
(§1.3.1, `E0213`): `total.function.Order.entia`. Function and command
names are unique in the program, together (`E0200`). A function may sit in
any directory. Parameter names are unique (`E0221`, at the second). A
parameter type and the result type follow §5.2; an entity or an aggregate
may be a parameter or the result, also inside `List` or `Option` (X1b,
§7.55, §7.58.1). A function whose header has a syntax error is
dropped (§3.3), and so is its body when a member of it was dropped for a
syntax error: such a function is not checked further and uses of it are
not reported (§3.4).

7.17.2 **Body.** After an optional `requires` block (§7.19.2), the body
is a **block**: a list of **statements**, one per line (§3). A
statement is

- `let name := expression`, which names the value of its expression for
  the statements after it in its block, and in the blocks inside those;
- `var name := expression` (X5), a let whose name can get a new value;
- `let name: Type := expression` and `var name: Type := expression`
  (X17; decided by Niklas, 2026-12-10), a let or var with its type
  written: the type is that of the name, and the expression's place says
  it (§7.17.5), as for a parameter. So `let xs: List<Int> := []` and `let
  n: Option<Int> := none` have a type, `let n: PositiveInt := count` is
  an obligation of `PositiveInt`'s rules (§7.23.3), and `let text:
  TrimmedNotEmptyString := id` views a refinement as its base, the way to
  mix siblings on purpose (§7.23.3). A type that does not resolve is
  reported as for a parameter. Only one name has a type: `let a: Int, b
  := x, y` is `E0100`. A `let` of a command has no type (§7.16);
- `name := expression` (X5), which gives the `var` `name` in scope a new
  value of its type (`E0252 not-a-var`, at the name, for a let, a loop's
  name or a parameter; `E0240` for another name);
- `a, b := x, y` (X5; decided by Niklas, 2026-12-09), which gives several
  `var`s new values at once: there are as many expressions as names
  (`E0100`), each name follows the rules of `name := expression` and is
  named once (`E0241`, at the second), and every expression is evaluated,
  left to right, before any name gets its value, so `a, b := b, a + b`
  reads the old `a`. `var a, b := x, y` and `let a, b := x, y` declare
  several names the same way: as many expressions as names, and the
  names are in scope only after the statement, so no expression reads
  one of them. In the run form it is one `Let` per expression into
  a slot of its own, then one `Let` per name from that slot (§11.3);
- `for each name in first to last { block }` (X5): `first` and `last` are
  expressions of type `Int`; `name` is a let of type `Int` in the block.
  The block may start with invariants (§7.19.7). `for`, `each`, `to` and
  `var` are not reserved words;
- `for each name in list { block }` (L8): the block runs once for every
  item of `list`, an expression whose type is a list (`E0226`, expected `a
  list`), in order, with the item in `name`, a let of the list's item
  type. The list is worked out once, before the first round, so a round
  that assigns the `var` the list was read from does not change the items
  the loop walks. It means exactly `for each position in 0 to count(list)
  - 1 { let name := list |> at(position) block }`, with `list` read once
  and `position` a name nothing else can read: the proofs, the run and the
  run form (§11.3) know it only in that form, so whatever is proved of a
  loop over the positions of a list is proved of a loop over its items.
  The block may start with invariants (§7.19.7); they read what is in
  scope at the loop, not `name`. What the loop means needs no import:
  `count`, `at` and `-` are imported only where the program writes them
  (a position loop `0 to count(list) - 1` imports `-`);
- `return expression`, which ends the function with that value: its
  **result expression**, which must have the function's result type
  (§7.17.5);
- `if condition { block }`, optionally followed by `else { block }` or by
  `else` and another `if` (X4). The condition is an expression of type
  `Bool`. `if` and `else` are not reserved words.

A statement **returns** when it is a `return`, or an `if` with a final
`else` whose blocks all end with a statement that returns. The body of a
function ends with a statement that returns, and nothing follows a
statement that returns, in any block. So a body without one at its end, a
statement after one, and a result expression without the word `return`
are `E0100`. (An `if` with a `return` and no `else` is an early return:
what follows it happens when its condition is false.)

The name of a let is distinct from the parameters and from every let in
scope (`E0241`, at the second, with the first in `related`); two blocks
that are not inside each other may use the same name. The same holds for
a `var` and for the name of a loop.

```
function fibonacci(n: Int): Int {
    requires {
        notNegative: n >= 0
    }

    if n < 2 {
        return n
    }
    return fibonacci(n - 1) + fibonacci(n - 2)
}

function fibonacciLoop(n: Int): Int {
    requires {
        notNegative: n >= 0
    }

    var a, b := 0, 1
    for each step in 1 to n {
        a, b := b, a + b
    }
    return a
}
```

7.17.3 **Expressions.** From loosest to tightest binding:

| Form | Meaning |
|---|---|
| `a implies b` | right-associative; `b` is not evaluated when `a` is false |
| `a or b` | `b` is not evaluated when `a` is true |
| `a and b` | `b` is not evaluated when `a` is false |
| `not a` | |
| `a = b`, `a /= b` | equal, not equal (§12.3.1) |
| `a < b`, `a <= b`, `a > b`, `a >= b` | order |
| `a + b`, `a - b` | left-associative |
| `a * b` | left-associative |
| `-a` | negation |
| `a.field` | the field of a value |
| `a with { field := b }` | a copy of the value `a` with the named fields replaced |
| `a \|> name(b)` | the call `name(a, b)`, written as a chain (§7.38) |
| `name(a, b)` | a function call |
| `Name { field := a }` | a new value |
| `[a, b]` | a list |
| `name`, a literal, `(a)` | a parameter or let; `none`, `true`, `false`, numbers and strings as in §7.16.3 |

A comparison does not chain: `a < b < c` and `a = b = c` are `E0100` at the
second operator. `==` is `E0100` with a `fix` to `=`. `with` is a word
with this meaning only after an expression and before `{` (it is not
reserved). In an argument list and in a `[ ]` list the trailing comma is
optional and the formatter drops it; a `Name { }` literal and a `with { }`
follow the trailing-comma rule (§3). There is no operator for division, and
none for text.

7.17.4 **Names.** A lowerName used as a value names a parameter or an
earlier let of the function (`E0240 unknown-name`, at the name, with a
`fix` to the closest such name); `none` is always the literal. A call
names a function of the program (`E0247 unknown-function`, at the name,
with a `fix` to the closest function) and gives one argument per parameter,
in order (`E0230`, at the closing `)`).

A function may call itself in its body (X4); it is then proved to end
(§7.19.6). Functions must not call each other in a cycle of two or more,
and a function must not call itself in its own `requires`: each such
cycle is reported once, as `E0248 recursive-function`, at the name of the
function in the cycle whose file comes first in path order (§10.1), with
the other functions of the cycle in `related`.

7.17.5 **Types.** Every expression has one type. Where the place of an
expression says which type it must have (the result against the result
type, an argument against its parameter, a field of a `Name { }` or `with
{ }` against the field, an element of a list against the list's element
type, the other side of a comparison or of an arithmetic operator, an operand of
`not`, `and`, `or` and `implies`), a literal is read as in §7.16.3: an Integer fits `Int` and
`Decimal`, a String fits `String` and, when it is one, `Date` and
`Instant` (`E0245` otherwise), `none` and a value of type `T` fit
`Option<T>`, and `[ ]` fits a `List<T>` when its elements fit `T`. Where
the place says nothing (the expression of a `let`, the left side of a
comparison whose right side says nothing either, the expression before
`.field` or `with`), an Integer is an `Int`, a Decimal a `Decimal`, a
String a `String`, a `[ ]` list with elements a list of its first
element's type, and `none` and the empty list `[]` are `E0249
type-not-known`, at the literal. For a comparison, the side that is not a
literal, `none`, `[ ]` list, or arithmetic on only such, says the type for
the other; with two such sides the left one does. An Integer above
9223372036854775807 is `E0245` wherever it is read as an `Int`, also after
`-`.

- `+`, `-`, `*` and negation take two `Int` and give `Int`, or two
  `Decimal` and give `Decimal`. One operand says the type for a literal on
  the other side, as for a comparison, so `amount + 1` adds decimals when
  `amount` is a `Decimal`.
- `<`, `<=`, `>`, `>=` take two `Int` or two `Decimal` and give `Bool`. On
  `String`, `Date` and `Instant` they are reserved (`E0900`, construct
  `ordering`, at the operator).
- `=` and `/=` take two expressions of the same type and give `Bool`.
- `not`, `and`, `or`, `implies` take `Bool` and give `Bool`.
- `a.field`: `a` must be a value with that field (`E0224`, at the field
  name, with a `fix` to the closest field); the type is the field's.
- `Name { ... }`: `Name` must be a `value` (`E0201` when nothing has that
  name, `E0226` at the name when it is an aggregate, an entity or a shape); every
  field is given exactly once (`E0224`, `E0222`, `E0223`, as in §7.16.3).
  The type is the value.
- `a with { ... }`: `a` must be a value; each field named is a field of it
  (`E0224`) and is named once (`E0222`); at least one field is named
  (`E0100`). The type is `a`'s.
- A call has the function's result type.

Any other mismatch is `E0226 type-mismatch`, at the expression, with the
type expected and the type found. An expression whose own parts were
reported is not reported again (§10.1).

7.17.6 **What an expression means** is §12.8. Evaluation always ends (a
command may wait for ever, §7.51, a function never), and
it can fail in one way only: a number outside the range of §12.8 is the
failure `Overflow`.

7.18 **Shapes (decided 2026-12-08, X2).** Types match by name: a function
that takes a `Customer` takes only a `Customer`. A **shape** is the one
exception. It lists fields, and a function may take "anything that has
these fields":

```
// shared/Named.shape.entia
shape Named {
    name: String
}

// shared/greeting.function.Named.entia
function greeting(who: Named): String {
    return who.name
}
```

`greeting(customer)` is accepted for every value `customer` that has a
field `name: String`. Nothing is declared on the value.

7.18.1 **Declaration.** `shape Name { fields }` is a top-level declaration,
one per file, named like its file (§1.3); its name is a declaration name
(§6.1, `E0200`). It has fields only, with unique names (`E0202`) and types
that follow §5.2; it may have no fields. A state dimension in a shape is
`E0239`, at the dimension's name; `identity` is `E0233`.

7.18.2 **Where a shape is a type.** A shape may be named only as the whole
type of a function parameter. Anywhere else a type is written (a field of
a value, aggregate, entity, state or shape, a parameter of an action, a
function's result, and inside `List< >` or `Option< >` also in a function
parameter) it is `E0250 misplaced-shape`, at the name. `Name { }` with the
name of a shape is `E0226`: a shape is not built.

7.18.3 **What fits.** An argument for a parameter of shape `S` is an
expression whose place says no type (§7.17.5) and whose type is `S`, a
value, or another shape, that has every field of `S` under the same name
with the same type; it may have more fields, in any order. Types of fields
are compared as written: a `String` field does not fit an `Option<String>`
field of the shape, and a value-typed field fits only the same value. An
argument that does not fit is `E0226`, at the argument, naming each field
that is missing or of another type. Aggregates and entities are not
arguments of functions yet (§12.8, limits).

7.18.4 **A shape is read-only.** An expression whose type is a shape (the
parameter, a let of it) can be read with `.field` (`E0224` for a field the
shape does not list, also when the argument has it), named by a `let`, put
in a `[ ]` list, and passed to a parameter it fits. It is not copied
(`with` on it is `E0226`, at the expression), not compared (`=` and `/=`
on a type that is or holds a shape are `E0226`, at the left side), and
never a function's result (§7.18.2).

7.18.5 **Meaning.** A call passes the fields the shape lists, taken from
the argument, in the shape's order; the argument is evaluated once, as
any argument (§12.8). **[Lean]** `shape_field` and `shape_length` in
`proofs/Entia/Core/Expr.lean`: field `k` of what the function receives is
the argument's field that the shape names at `k`, and it has as many
fields as the shape lists.

7.19 **Rules that are proved (decided 2026-12-08, X3).** A value may
state invariants, and a function may state what it requires of its
arguments. Both are proved for all inputs when the program is checked;
nothing is checked when the program runs.

```
// shared/Money.value.entia
value Money {
    amount: Decimal
    currency: String

    invariants {
        notNegative: amount >= 0
    }
}

// shared/add.function.Money.Money.entia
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

7.19.1 **Invariants of a value.** `invariants { name: expression }` is a
member of a `value`, after its fields (§8.2), with one rule per
invariant and at least one rule (`E0100`). The expression of a rule follows
§7.17.3 to §7.17.5 with the value's fields as its names (`E0240` for
another name), and its type is `Bool`. Invariant names are unique within
the value (`E0216`). A value is **valid** when all its invariants are true
of its fields and every value inside it is valid. A shape has no
invariants (`E0100`).

7.19.2 **`requires`.** `requires { name: expression }` is a member of a
function's body and states what every call must make true: each line is
a named **rule**. A function has at most one `requires` block, it is the
first member of the body, and it holds at least one rule (`E0100`
otherwise; `requires` on the header line is `E0100` too). Each expression
follows §7.17.3 to §7.17.5 with the parameters as its names (the lets
come later and are not in scope), and its type is `Bool`. Rule names are
unique within the function (`E0216`). A function without parameters has
no `requires` (`E0251 requires-without-parameters`, at the name of the
first rule).

7.19.3 **What is proved, and where.** Three kinds of places give
**obligations**:

- a `Name { }` of a value: each invariant of that value, of the fields
  given;
- an `a with { }`: each invariant of the value, of the copy;
- a call: each rule in the `requires` of the function called, of the
  arguments.

Each obligation must be true for **every** value of the parameters of the
function it is in, given these facts:

- every parameter is valid (a value that comes in is valid, also inside an
  `Option`);
- every rule of the function's own `requires` holds (not for obligations
  inside the `requires` itself);
- at the right side of `and` and `implies` the left side is true, and at
  the right side of `or` the left side is false (§12.8: the right side is
  only evaluated then);
- a let is its expression, and a call is the body of the function called,
  on the arguments.

The expression of an invariant is checked the same way, with the value's
fields as the parameters. Numbers are the integers and the decimal numbers
themselves: a computation that would leave the range fails with `Overflow`
(§12.8) and so builds nothing. Nothing is known about a `List` that is a
parameter or a field, so a comparison with one is neither true nor false
for the proof.

An obligation that can be false is `E0310 rule-broken`, naming the
invariant and its value or the rule and its function, at the place (the
name of the value, the `with` expression, or the name of the function
called), with values of the parameters that make it false in `found` (as
`name = value`, at most six; fields of a parameter are `a.amount`, and an
`Option` parameter also has `name is set`). An obligation that is neither
proved nor shown false is `E0311 cannot-prove`, at the same place: the
program is rejected, there is no check at run time instead (CONTEXT
"Invariants proved for all inputs"). The proofs run only on a program
without other errors.

7.19.4 **The guarantee.** In an accepted program, every value that a
function builds or returns is valid, and every call satisfies the
`requires` of the function called, whenever the parameters of the function
that is run are valid and satisfy its `requires`. A function without
parameters, the only kind that is run (§12.8), therefore only ever builds
valid values. Trusted, not proved: the translation of obligations into
solver formulas (`crates/entia_prove`), and the solver's answer that a
formula has no counterexample (Z3, linked into the tool, with a fixed
resource limit so that the answer is the same on every machine); with
`--certify`, Lean re-checks that answer and the solver is no longer
trusted (§7.48). The Lean
statement of this guarantee over `Entia.Run.eval` is an open obligation
(PLAN.md X3).

7.19.5 **Limits of this milestone.** A command cannot yet build a value
that has invariants: `Name { }` of such a value in a command is `E0900`,
construct `value with invariants in a command` (a command has no
expressions and nothing is proved in it yet). Aggregates have invariants
over data since V1 (§7.44), entities since V2a (§7.45).

7.19.6 **A function that calls itself ends (X4).** For a function with a
call to itself in its body, a **measure** must exist: one of its `Int`
parameters `p`, or the difference `q - p` of two of them, such that at
every call to itself, given the facts there (§7.19.3), the measure of the
parameters is at least 0 and the measure of the arguments is smaller.
The parameters are tried in order, then the differences. Without one the
function is `E0312 may-not-end`, at its first call to itself; the measure
cannot be written by hand yet. Calls then nest at most as deep as the
first measure, so every run of an accepted function ends (or fails,
§12.8).

In the proofs (§7.19.3), a call to the function that is being proved, or
to one whose body is being read for it already, is not read through its
body: its result is some valid value of the result type about which
nothing else is known. An obligation that depends on such a result and is
not proved is `E0311`, never `E0310`. (That the result is valid is the
induction step: the function ends, and its own obligations are proved.)

7.19.7 **Loops in the proofs (X5).** A loop is not run by the proofs:
its body is read once, for a round about which this is known: the loop's
name is at least `first` and at most `last`; every `var` declared before
the loop that the body assigns holds some valid value of its type; and
every invariant of the loop held after the round before.

`invariants { name: expression }` at the start of a loop's block states
what every round keeps true, one rule per invariant. The expression of a
rule has type `Bool` and reads
what is in scope at the loop and the loop's name; names are unique within
the loop (`E0216`); an `invariants` block elsewhere in a function is
`E0100`. Each rule gives two obligations, at its name: it is true **before the first
round**, with the loop's name being `first - 1`; and it is true **after a
round** that did not return, given that it was true after the round
before (with the loop's name one lower). After the loop, when `first <=
last`, every invariant is known with the loop's name being `last`, and
the `var`s the body assigns are otherwise unknown valid values; when
`first > last` they are what they were (but for a loop that only adds to
them, which is read exactly: §7.46.1). Invariants are not evaluated when
the program runs.

A loop over the items of a list (`for each name in list`, L8, §7.17.2)
is read as the loop over its positions it means, from 0 to `count(list)
- 1`: what is said here of the loop's name is said of that position,
which no rule can read, so its invariants read only what is in scope at
the loop.

A loop with a `return` in its body may return some valid value of the
result type; nothing else is known of it, unless the loop assigns no
`var` declared before it: such a loop is read exactly (Y1, §7.43.5). An obligation that is not
proved and that arose after such unknown values came into play is
`E0311`, never `E0310` (the after-a-round obligation always). A loop
always ends: `last` is evaluated once.

7.20 **Operators of the program (decided 2026-12-09, X6).** A program can
say what an operator of §7.17.3 means for its own values. An **operator**
is declared like a function, with the word `operator` and the operator in
quotes where a function has its name, and it is used by writing the
operator between or in front of expressions. A use is a call: everything
that holds for a function and its calls (the body, `requires` proved at
every use, the invariants of the result, how it runs) holds for an
operator and its uses.

```
// shared/plus.operator.Money.Money.entia
operator "+"(a: Money, b: Money): Money {
    requires {
        sameCurrency: a.currency = b.currency
    }

    return Money {
        amount := a.amount + b.amount
        currency := a.currency
    }
}

// shared/demoTotal.function.entia
function demoTotal(): Money {
    let price := Money {
        amount := 100
        currency := "SEK"
    }
    return price + price
}
```

The standard library, `intrinsic`, type parameters and `Key` of the design
(docs/CONTEXT.md) are later milestones.

7.20.1 **Which operators.** What is in the quotes is one of `+`, `-`, `*`,
`<`, `<=`, `>`, `>=`, `not`, `and`, `or`, `implies`, written without
spaces. Anything else is `E0253 unknown-operator`, at the quoted operator:
`=` and `/=` mean the same for every value (§12.3.1) and cannot be
declared, and a program cannot make new operators. Such a declaration is
not checked further. `operator` is a word with this meaning only at the
start of a declaration (it is not reserved); `operator` followed by
anything but a string is `E0100`, with a `fix` that puts the next token in
quotes.

7.20.2 **Declaration.** `operator "op"(params): Type { ... }` is a
top-level declaration, one per file (§1.3), with the body of a function
(§7.17.2, §7.19.2). Its **name** is its file name without `.entia`
(§1.3.1): the word of the operator, `operator`, and its parameter types,
with the words

| `+` | `-` | `-` (one operand) | `*` | `<` | `<=` | `>` | `>=` | `=` | `/=` | `not` | `and` | `or` | `implies` |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `plus` | `minus` | `negate` | `times` | `lessThan` | `atMost` | `greaterThan` | `atLeast` | `equal` | `notEqual` | `not` | `and` | `or` | `implies` |

so `operator "+"(a: Money, b: Money)` is `plus.operator.Money.Money` and
`operator "-"(a: Money)` is `negate.operator.Money` (`=` and `/=` are the
standard library's, §7.21.3). A file not so named is `E0213`, at the
quoted operator. The name is unique among the
functions, operators and commands of the program (`E0200`): there is at
most one operator for an operator and its parameter types. The name is
what `rule.of` carries (§10.1) and what the run form has (§11.3); a call
by name cannot be written.

7.20.3 **Parameters.** `not` has one parameter, `-` one or two, every
other operator two (`E0254 operator-parameters`, at the quoted operator).
A parameter type is `Bool`, `Int`, `Decimal`, `String`, `Date`, `Instant`
or a value: a `List` or an `Option` is reserved (`E0900`, construct
`operator on a list or an option`, at the type), a shape is `E0250`, an
entity `E0232`. At least one parameter is a value declared in the program
(`E0254`): what an operator means between built-in types cannot be
changed. The result type is any type a function can have; it need not be
`Bool` for a comparison. An operator that breaks this paragraph is not
matched by any use.

7.20.4 **Use.** In an expression `a op b`, `op a`, where `op` is one of
§7.20.1: when the program declares an operator for `op` with that number
of operands, and an operand is seen to be a value of the program, the
expression is a use of an operator of the program; otherwise it means
what §7.17.3 and §7.17.5 say. An operand is **seen to be** a value of the
program when it is a parameter, let or var of that type, a `Name { }`, a
`with { }` of such an operand, a field of that type, a call or a use of
an operator with that result, or one of these in parentheses.

A use is matched by the types of its operands. An operand that is not a
literal (§7.17.5: a number, a string, `none`, a `[ ]` list, or arithmetic
on only such) has its own type. The operators for `op` whose parameter
types equal those types are the candidates. With one candidate, a literal
operand is read as the candidate's parameter type, which must be `Int`,
`Decimal`, `String`, `Date` or `Instant`; with several, a literal operand
is first read as on its own (an Integer is an `Int`, a Decimal a
`Decimal`, a String a `String`) and the candidates are matched again. No
candidate is `E0255 operator-not-declared`, at the operator, naming the
operator and the operand types. The expression is then a call of the
candidate with the operands as arguments, in order; its type is the
candidate's result type, and the place of what is proved for the call
(§7.19.3) is the operator.

Both operands are always evaluated, left then right: `and`, `or` and
`implies` skip their right operand only with their built-in meaning on
`Bool`, and only there does the left operand count as a fact for the
right one (§7.19.3). Binding strength, association and where a line may
continue (§3, §7.17.3) never depend on what an operator means; a
comparison does not chain.

7.20.5 **Cycles.** An operator may use itself in its body, and is then
proved to end like a function that calls itself (§7.19.6). Operators and
functions must not use or call each other in a cycle of two or more, and
an operator must not use itself in its `requires`: each such cycle that a
use of an operator is part of is `E0248`, at the quoted operator or the
name of the member whose file comes first in path order, with the others
in `related`. These cycles are looked for in programs whose functions and
operators have no other diagnostic.

7.21 **The standard library (decided 2026-12-09, X7).** What Entia
provides is itself written in Entia, in the folder `standard` of the
language: one declaration per file, the file named after it as in a
program (§1.3.1, §7.20.2): `Int.value.entia`, `List.type.entia`,
`plus.operator.Int.Int.entia`, `length.function.String.entia`. The files are part of the `entia` tool,
which writes them into a program's `.entia/libraries/standard` (§1.5.5).
Like any other declaration, a program sees what it imports: `import
standard { value Int }`, `operator "+"(Int, Int)` in such a block (§1.5).

7.21.0 **Folders (decided 2026-12-13).** The basics stand in `standard`
itself: `Bool`, `Int`, `Decimal`, `String`, `Option`, `Primitive`, the
shapes `Type`, `Value`, `Ordered` and `Addable`, the operators of `Bool`, `Int` and `Decimal`, `remainder`,
`Int.zero`, `Decimal.zero`, and the operators written once for any type (`=`, `/=`, `>`,
`<=`, `>=` on `Item`). The rest is in a folder by topic, imported by its
path like any folder (§1.5.1): `standard.text` (`length`, `trim`, `isInt`,
`toInt`, `TrimmedNotEmptyString`, the `StructuredString` values),
`standard.time` (`Date`, `Instant`), `standard.collections` (`List` and
the list functions), `standard.entities` (`Identity`, `Unidentified`,
`Deleted`, `withIdentity`, the shapes `Entity` and `Aggregate`), `standard.console` (`Console`) and `standard.storage`
(`FileDb`, `MemoryDb`). As in a program, a folder of `standard` is a
folder of its own: `import standard { ... }` brings nothing of
`standard.text`. Inside the library every file sees every other.

```entia
import standard {
    value Int
    operator "+"(Int, Int)
}

import standard.text {
    function toInt(String)
}

import standard.console {
    effect Console
}
```

7.21.1 **`intrinsic`.** A declaration that begins with the word
`intrinsic` is provided by the compiler. It states the name and, for an
operator or a function, the parameters and the result, and has no body:
its braces are always written and are empty.

```entia
/// A whole number from -9223372036854775808 to 9223372036854775807.
intrinsic value Int {
}
```

```entia
/// The sum. The run fails with `Overflow` when the result does not fit.
intrinsic operator "+"(a: Int, b: Int): Int {
}
```

`intrinsic` stands before `value`, `operator` or `function`. An intrinsic
operator or function may hold a `requires` block (§7.19.2) and nothing
else; a statement there is `E0100`, at the statement. An intrinsic value
has no members. `intrinsic` is a word only at the start of a declaration
(§2): elsewhere it is a name.

7.21.2 **Only the standard library.** `intrinsic` in a file of a program
is `E0256 intrinsic-outside-standard`, at the word. The declaration is
not checked further.

7.21.3 **What the standard library declares.** As of X7:

- the types `Bool`, `Int`, `Decimal`, `String`, `Date` and `Instant`
  (§5.1), each an `intrinsic value`;
- on `Int` and on `Decimal`, each with both parameters of that type: `+`,
  `-`, `*`, `-` with one parameter, `<`, `<=`, `>` and `>=` (§7.17.3,
  §7.17.5);
- on `Bool`: `not`, `and`, `or` and `implies` (§7.17.3). With these, the
  right operand is skipped as §7.17.3 says; an operator of a program is
  different (§7.20.4).

As of X8, with type parameters (§7.22):

- `List` and `Option`, each an `intrinsic type` with one type parameter:
  `intrinsic type List<Item: Type> {` `}`. `type` is a word only after
  `intrinsic`;
- `=` for every value: `intrinsic operator "="<Item: Value>(a: Item, b:
  Item): Bool`, in `equal.operator.Item.Item.entia`;
- `/=` for every value, the first declaration with a body: `operator
  "/="<Item: Value>(a: Item, b: Item): Bool` with the body `return not (a
  = b)`, in `notEqual.operator.Item.Item.entia`.

As of X12 (§7.24): the shape `Ordered`, and `>`, `<=` and `>=` for every
type that fits it, each with a body (§7.24.4).

As of X10: the function `length(text: String): Int` (§7.23.7). As of
X15: the function `trim(text: String): String` (§7.23.8), and the value
`TrimmedNotEmptyString`, the first value written in Entia (§7.21.5):

```entia
value TrimmedNotEmptyString refines String {
    invariants {
        notEmpty: length(value) > 0
        trimmed: trim(value) = value
    }
}
```

In the standard library an operator may have type parameters and may be
`=` or `/=`; in a program neither (§7.22.2, §7.20.1).

A program cannot declare what the standard library declares: an operator
whose name (§7.20.2) is that of a file of the standard library is `E0200`,
at the quoted operator, naming the file; this comes before `E0254`. A
declaration named like a built-in type is `E0200` as before (§6.1).

7.21.4 **The compiler reads the files (X11).** The types, operators and
functions that are built in are those the files of `standard` declare,
and nothing else; the compiler has no list of its own. What it holds is what an
`intrinsic` declaration can ask for: the meaning of each type of §5.1,
of each operator of §7.17.3 and of `length` (§7.23.7). So:

- a type exists when a file declares it with `intrinsic value` or
  `intrinsic type`; without the file its name is `E0201` like any
  unknown type;
- a built-in operator exists for the types its file names. The
  operand types pick the declaration (§7.17.5); when none has them, the
  operand is `E0226`, expecting the types that have the operator
  (`` `Int` or `Decimal` ``). For `not`, `and`, `or`, `implies`, `=` and
  `/=`, whose operand types are not in question, a missing declaration
  is `E0255` at the operator, naming the standard library;
- an operator **with a body** means its body: a use is checked as the
  body's expression with the operands in place of the parameters, at
  the place of the use, so its diagnostics are reported there. `a /= b`
  is checked as `not (a = b)`. Such a body is one `return` whose
  expression uses only operators, literals and the parameters, each
  parameter once. Inside the standard library the operators keep the
  meaning the compiler gives them, so that no body uses itself.

A test of the compiler keeps the folder whole: every file parses
without a diagnostic, is in the canonical layout (§8), asks only for
what the compiler provides, with exactly those types; a body is checked
as one of a program is (§7.22.3); and everything the compiler can
provide has its file. A file that fails this declares nothing.

7.21.5 **Values written in Entia (X15).** A value of the standard
library without `intrinsic` is written as in a program; so far that is a
refinement (§7.23). A program has it as if one of its own files declared
it: it is checked with the program, its rules are proved where it is
made, and it is built into the program's code. A file imports it like
any declaration of the standard library (`import standard.text {` /
`value TrimmedNotEmptyString` / `}`), and a program cannot declare a value of
the same name (`E0200`). A diagnostic about it names its file in the
program's copy of the library,
`.entia/libraries/standard/text/TrimmedNotEmptyString.value.entia`.

7.21.6 **The kinds are shapes (F2, decided 2026-12-13).** `Type`,
`Value`, `Entity` and `Aggregate`, what a type parameter can be limited
to without a shape that asks for something (§7.22), are declared in the
standard library as intrinsic shapes, with no type parameter and nothing
between their braces: `Type` and `Value` in `standard`, `Entity` and
`Aggregate` in `standard.entities`.

```entia
intrinsic shape Type {
}
```

The compiler says which declarations fit each (§7.22, §7.24): this is
its meaning, which no file can state. Like any declaration, a limit
needs its import (§1.5.3): `function same<Item: Type>(a: Item): Item`
needs `shape Type` in an `import standard { }` block, `E0262` at the
limit without it. Inside the standard library every file sees them. The
keyword `aggregate` of a declaration is not the shape and needs no
import. `intrinsic shape` in a program is `E0256`, as any `intrinsic`.

7.22 **Generics (decided 2026-12-09, X8).** A function can be
written for types it does not name: a type parameter stands for the type
each use gives it.

```entia
function pick<Item: Type>(first: Bool, a: Item, b: Item): Item {
    if first {
        return a
    }
    return b
}
```

`pick(true, price, fee)` is a `Money` when both are; `pick(false, "a",
"b")` is a `String`.

7.22.1 **Declaring them.** The type parameters stand between `<` and `>`
after the name of the function, each as `Name: Limit`, with `,` between
them. The name is an UpperName. The limit is always written (Niklas,
decided 2026-12-09): a type parameter without `: Limit` is `E0100`. The
limits are the built-in types that name the concepts:

- `Type`: any type;
- `Value`: a type whose values are compared with `=` (§7.17.5). As of X8
  every type a function can name is one (a function has no entities,
  §7.17.1), so the two limits differ only in what the body may do
  (§7.22.3);
- `Entity` and `Aggregate` (every aggregate is also an entity): `E0900`,
  construct `type parameter limited to an entity`, at the limit, until
  functions take entities.

A limit may also be a shape, of the program or of the standard library
(§7.24.2). Any other limit is `E0257 unknown-limit`, at the limit.

7.22.2 **Their names.** A type parameter is known in its function only:
in the types of the parameters, in the result type and, through them, in
the body. Its name must not be that of a built-in type, of a limit, or of
a declaration of the program, and is declared once in its function:
otherwise `E0200`, at the name. Each type parameter must be in the type of
at least one parameter, so that a use says what it stands for: otherwise
`E0258 type-parameter-not-in-parameters`, at the name (the standard library's
`constantsOf`, whose type comes from the place, is the one exception, §7.42.9). An operator of a program
has no type parameters yet: `E0900`, construct `generic operator`, at the first one.

7.22.3 **The body is checked for every type.** In the body nothing is
known of a type parameter but its limit. An expression of a type parameter
can be named, given as an argument, put in a list, returned, and, with
the limit `Value`, compared with `=` and `/=`. It has no fields, is not
written `Name { ... }`, has no copy `with { ... }`, and no arithmetic or
ordering: each is `E0226` (`E0224` for a field). Comparing with the limit
`Type` is `E0226`, and so is giving a type parameter limited to `Type`
where a call needs a `Value`. What is checked this way holds for every
use, so a use reports nothing about the body.

A function may call itself (§7.19.6) with its own type parameters
unchanged; with other types it is `E0900`, construct `call of itself with
other types`, at the call.

7.22.4 **A use.** A call of a generic function is written
like any call. The types of its arguments say what each type parameter
stands for: an argument whose type is known without help (a parameter, a
`let`, a field, a call, a `Name { ... }`) first, then a number, a string
or a list read as on its own (§7.17.6). Then every argument is checked
against its parameter with those types, as in any call (§7.17.4), and the
result has the result type with those types. So:

- two arguments that give one type parameter two types: `E0226`, at the
  later argument;
- `none` or `[]` where nothing else says what the type parameter stands
  for: `E0249`, as anywhere (§7.17.6);
- a shape (§7.18): `E0226`, at the name of the function; a type parameter
  does not stand for a shape.

A use of a function whose declaration has a diagnostic reports nothing
more.

7.22.5 **In the run form.** A generic function is not in the
run form itself. For each list of types it is used with there is one
function, named with them (`pick<Int>`, `pick<Money>`), typed as if it
had been written for those types; a call names that function. They follow
the functions without type parameters, in the order they are first needed.
Core, the code generator and the reference executor see no type
parameters. **[Lean: nothing new reaches Core]**

7.22.6 **Proofs.** What §7.19 proves is proved for each function of
§7.22.5. To the proofs a `String` is as unknown as any type (they know
only when two are equal), so every generic function is also
there with `String` for each of them, used or not: its rules, the rules
of what it calls, and that it ends (§7.19.6) are proved for every type. A
diagnostic of a proof names the function as declared (`pick`, also in
`rule.of`), and one that several uses share is reported once. A function
with a type parameter limited by a shape is proved for each list of
types it is used with only (§7.24.3).

7.23 **Refinements (decided 2026-12-09, X10).** A **refinement** is a
value that *is* another value with rules added: every `PositiveInt` is an
`Int`. It is declared with the word `refines` after its name, and its
rules read the value itself as `value`:

```entia
// shared/PositiveInt.value.entia
value PositiveInt refines Int {
    invariants {
        isPositive: value > 0
    }
}

// shared/LargeMoney.value.entia
value LargeMoney refines Money {
    invariants {
        large: value.amount >= 1000
    }
}
```

A refinement is for "is a". For "has a", a value with its own fields
(`value Sku { code: String }`) stays the way: a `Sku` is not a `String`
and does not fit where one is expected (CONTEXT "Values").

7.23.1 **Declaration.** `refines` is a word only after the name of a
value (§2); elsewhere it is a name. The **base** after it is a value: a
built-in one (`Bool`, `Int`, `Decimal`, `String`, `Date`, `Instant`), a
value of the program, or another refinement. A `List`, an `Option`, a
shape, an entity or an aggregate as the base is `E0260
invalid-refinement`, at the base; a field in a refinement is `E0260` at
the field: a refinement has no fields of its own. Refinements that refine
each other in a cycle, also through the fields of a value, are `E0208`
(§5.3). The `invariants` block is optional; a refinement without it
holds the same values as its base, but is still a type of its own
(§7.23.3): `value UserName refines TrimmedNotEmptyString { }` and
`value ExternalId refines TrimmedNotEmptyString { }` do not mix.

7.23.2 **Rules.** The rules of a refinement are written as the
invariants of a value (§7.19.1); their only name is `value`, the value
itself, with its base's type (`E0240` for another name). (`value` is
not reserved, §2.4: elsewhere it is an ordinary name; a field `value` of
the base is `value.value` in these rules.) The **rules of a refinement** `R` are its own rules and
those of its base when the base is a refinement too; a value of type `R`
is **valid** when it is valid as its base and all of `R`'s own rules are
true of it.

7.23.3 **Where a refinement fits.** Where the place of an expression says
its type (§7.17.5):

- a refinement fits wherever its base fits, as it is, also inside a
  `List` or an `Option` (`List<PositiveInt>` fits `List<Int>`);
- an expression of the base type, or of a type the base refines, fits
  where the refinement is expected, and that place is an **obligation**
  (§7.19.3): every own rule of each refinement between the type found and
  the refinement, of the value there. A literal and built-in arithmetic
  are read as the base first (`return 0` in a function with the result
  `PositiveInt` is the obligation `0 > 0`). Inside a `List` or an
  `Option` only literals become a refinement this way;
- `Name { ... }` of a refinement of a value builds the base with these
  fields and is an obligation of the refinement's rules; for a
  refinement of a built-in type it is `E0226`, at the name;
- `a with { ... }` of a refinement is the refinement again, and an
  obligation of its rules for the copy;
- `.field` of a refinement of a value reads the base's field; a refinement
  of a value fits a shape as its base does (§7.18.3).

**Siblings.** Two refinements are **siblings** when neither refines the
other, directly or through refinements between them, though they share a
base. A sibling never fits where the other is expected, also inside a
`List` or an `Option`, and not through the base they share: that is
`E0226`, at the expression, naming the nearest shared base. Where a type
parameter stands for one, the other does not fit it either (§7.22). To
use one as the other on purpose, give it to a `let` of the shared base
(§7.17.2) or pass it to a parameter of that type; the base then fits the
other as any base does, as an obligation of the other's rules:

```entia
function sameAccount(name: UserName, id: ExternalId): Bool {
    let text: TrimmedNotEmptyString := id
    return name = text
}
```

An obligation of a refinement that can be false is `E0310`, naming the
rule and the refinement (`the invariant isPositive of PositiveInt does
not hold here when n = 0`), at the expression; one neither proved nor
shown false is `E0311`.

7.23.4 **Operators come from the base.** An operand of a built-in
operator or of an operator of the program (§7.20.4) is matched as its
base, and the result has the operator's result type: `n + n` of two
`PositiveInt` is an `Int`, which becomes a `PositiveInt` only where the
place asks for one and the obligation is proved. For `=`, `/=` and a
comparison, the other side is read as the base, but two siblings
(§7.23.3) are not compared: `name = id` of a `UserName` and an
`ExternalId` is `E0226`, at the right side, as is `/=`, `<`, `<=`, `>`
or `>=` of two siblings. Arithmetic of siblings is not limited: `net +
tax` of two refinements of `Decimal` is a `Decimal`. An operator with a
refinement as a parameter type is `E0254`, at the type.

7.23.5 **What is known.** In the proofs of §7.19.3 a parameter, a field
or anything else of a refinement type is valid (§7.23.2): its rules are
facts, as the invariants of a value are.

7.23.6 **When the program runs** a refinement is its base. Core (§11)
and the run form (§11.3) have the base wherever a refinement is named, and
nothing is checked at run time: the rules are proved when the program is
checked.

7.23.7 **`length`.** The standard library declares the function
`length(text: String): Int`, the number of characters (Unicode scalar
values) of a text, so that a refinement of `String` can bound it:

```entia
value ShortText refines String {
    invariants {
        short: length(value) <= 80
    }
}
```

A program may declare a `length` of its own for other types (§7.24.5).
In the proofs, the length of a text written in the program is its number
of characters, and every length is at least 0; nothing else is known of
the length of a text that comes in.

7.23.8 **`trim`.** The standard library declares the function
`trim(text: String): String`: the text without the spaces, tabs, line
feeds and carriage returns at its start and its end. Other white space,
such as a no-break space, stays. Like `length` it is `intrinsic` for now,
until texts can be cut in Entia itself. A program may declare a
`trim` of its own for other types (§7.24.5).

In the proofs, the trim of a text written in the program is worked out
when the program is built. Of every text, three things are known:
trimming twice is trimming once; the trim is no longer than the text;
and a text is its own trim or longer than it. Each is a theorem in
`proofs/Entia/Text/Trim.lean`, about a definition of `trim` that is this
section.

The solver is first given these facts, and that every length is at least
0, only for the texts the proof trims or measures, when the proof has no
"for every" of its own (a text written in the program needs none: its trim
and length are stated). What that proves follows from the facts for every
text, and Lean re-checks that proof (§7.48). A model of it is an example:
the named texts keep what the model gives them, texts written in the
program keep their stated trim and length (true of the real texts, so the
facts hold for them), and every other text is its own trim, of length 0
(`ground_model_extends` in `proofs/Entia/Text/Trim.lean`, applied with the
texts written in the program among the trimmed and measured ones).
Only when that gives no answer is the solver given the facts
for every text. So a rule that texts written in the program break, such as
the same refined key twice in a list of a constant, is reported as broken
(`E0310`) with its example, as quickly as with `String` keys.

7.23.9 **Limits of this milestone.** A command cannot give a refinement
from a literal (`E0900`, construct `refinement in a command`, at the
literal), as for a value with invariants (§7.19.5). Text outside the program is not checked against a
refinement yet (PLAN.md X3 (e)).

7.24 **Shapes that ask for operators and functions (decided 2026-12-09,
X12).** A shape may list, beside fields, operators and functions that a
type must have. Such a shape limits a type parameter, so that a generic
function can use them on a type it does not name.

```entia
// standard/Ordered.shape.entia
shape Ordered<Item: Type> {
    operator "<"(a: Item, b: Item): Bool
}

// largest.entia
function largest<Item: Ordered>(a: Item, b: Item): Item {
    if a >= b {
        return a
    }
    return b
}
```

Every type with `<` fits `Ordered`: `Int`, `Decimal`, and a value of the
program that declares `operator "<"`. Nothing is declared on the type.

7.24.1 **What a shape asks for.** A member of a shape is a field
(§7.18.1), `operator "op"(params): Type`, or `function name(params):
Type`; the last two have no body (`E0100` at a `{`). The operator is one
of §7.20.1 (`E0253`), with its number of operands (§7.20.3, `E0254`).

A shape that asks for an operator or a function names the type that fits
it as a type parameter, written after its name as for a function
(§7.22.1), its limit always written: `shape Ordered<Item: Type>` (Niklas,
decided 2026-12-10; there is no special word for it). Without one it is
`E0261 without-type-parameter`, at the name of the shape. So:

- It has one type parameter: a second is `E0900`, construct `shape with
  several type parameters`, at the second.
- Its limit is `Type` or `Value` (as of X8 the two allow the same types,
  §7.22.1). `Entity` and `Aggregate` are `E0900`, construct `type
  parameter limited to an entity`; a shape is `E0900`, construct `shape
  limited by a shape`; any other limit is `E0257`; each at the limit.
- Its name follows §7.22.2 (`E0200`, at the name). It is known only in
  the types of what the shape asks for, and only as a whole type
  (`List<Item>` is `E0900`, construct `type parameter of a shape inside
  another type`); in a field it is an unknown type.
- Each operator and function the shape asks for has at least one
  parameter of that type: otherwise `E0261`, at the quoted operator or the
  name.
- A shape with only fields has no type parameter: one is `E0258`, at its
  name.

The other types follow §5.2.

7.24.2 **Only a limit.** A shape that asks for an operator or a
function, and every shape of the standard library, is not the type of a
parameter (`E0250`, at the name): the function would not know which
operator to use. It is written as the limit of a type parameter, `<Item:
Ordered>`, where a shape with only fields may be written too. A program
cannot declare a shape named like one of the standard library (`E0200`).

7.24.3 **What fits, and what the body may do.** A type fits a shape when

- it has every field of the shape, as in §7.18.3;
- for every operator the shape asks for, with the type in place of the
  shape's type parameter: the operator exists for those operand types (declared by the
  program, declared by the standard library, or written once for a shape
  the type fits, §7.24.4), gives exactly the result type asked for, and
  states no `requires`;
- for every function the shape asks for, likewise: a function of that
  name for those parameter types (§7.24.5).

A use of a generic function with a type that does not fit is `E0226`, at
the name of the function, saying what the type lacks.

In the body of the function a type parameter limited by a shape has the
fields of the shape (read-only, §7.18.4), the operators and functions
the shape asks for, with the results it states, what is written once
for a shape that the limit itself fits (so `>=` with `Ordered`), and `=`
and `/=` (as with the limit `Value`). Any other operator on it is
`E0255`, at the operator. In the run form the function exists once for
each list of types it is used with (§7.22.5), where each operator and
function is the one of that type. What §7.19 proves is proved for each
of those; there is no proof for all types, since no type stands for
every type that fits (§7.22.6).

7.24.4 **Written once for a shape.** The standard library declares

```entia
operator ">"<Item: Ordered>(a: Item, b: Item): Bool {
    return b < a
}
```

and likewise `<=` as `not (b < a)` and `>=` as `not (a < b)`. A use of
such an operator whose operands have one type that fits the shape, and
for which no operator is declared for exactly those types, is checked as
the body with the operands in place of the parameters (§7.21.4).

**A type's own operator wins.** A program may declare the operator for
its type (`operator ">"(a: Weight, b: Weight): Bool`), for instance to
compute it faster; a use on that type is then a use of that operator
(§7.20.4). It must mean the same: for all values of its parameters for
which its `requires` hold, it is proved to give what the body written
for the shape gives. When that can be false it is `E0310`, at the quoted
operator, with example values; when it is not proved, `E0311`. The rule
has kind `agrees`, the shape as its name, and the operator as `of`
(§10.1). `>`, `<=` and `>=` on `Int` and on `Decimal` are such operators
of the standard library itself: they stay `intrinsic`, and a test of the
compiler proves them equal to the bodies above.

When the type does not fit the shape and has no operator of its own, the
use is `E0255`, at the operator, saying what the type lacks.

A program cannot yet declare an operator with type parameters (`E0900`,
§7.22.2).

7.24.5 **Functions that share a name.** Several functions may have one
name when each is for other parameter types. Each is in its own file,
which names the types of its parameters as every function's does
(§1.3.1): `function describe(of: Money): String` in
`describe.function.Money.entia`, `function describe(of: Int): String` in
`describe.function.Int.entia`. The name of such a function, in `rule.of`
and in the run form, is that of its file without `.entia`; a function
whose name no other file has keeps its plain name (`describe`).

A call `describe(x)` is matched by the types of its arguments: an
argument that is not a literal has its own type, a literal is read as on
its own (§7.20.4). No function for those types is `E0247`, at the name,
naming the types. Such a function has at least one parameter (one
without, beside others of its name, is `E0200` at its name). Functions
that share a name must not call each other in a cycle (`E0248`,
§7.20.5).

As of L3 (Niklas, 2026-12-12: a program has its own `sum`), such a
function may have type parameters (§7.22), a `List` or an `Option` as a
parameter's type, and parameters that take a function (§7.39), and it
may have the name of a function of the standard library. A function
**fits** a call when it has as many parameters as the call has
arguments and each argument fits its parameter: a type parameter stands
for any type, the same one wherever it is written; a parameter that
takes a function is fit by a lambda or the name of a function; any
other type is fit by an argument of that type. The call means

1. the function without type parameters that fits, when there is one;
2. or else the one function with type parameters that fits; more than
   one is `E0247`, at the name, naming the types and the functions;
3. or else, when the name is that of a function that the compiler
   provides (`count`, `at`, `append`, `length`, `trim`, `isInt`,
   `toInt`, `remainder`), that one, with its own errors;
4. or else nothing: `E0247`, as above.

A program declares no function with the name and the parameter types
(as the file name writes them, §1.3.1) of a function of the standard
library: `E0200`, at its name. A command may have the name of a
function of the standard library that is written in Entia (§7.41).

7.24.6 **Nothing new when the program runs.** Shapes, limits, and the
choice of operator or function are settled when the program is checked.
Core, the code generator and the reference executor see calls of named
functions and the built-in operators, as before. **[Lean: nothing new
reaches Core]** The proof of §7.24.4 is the prover's (§7.19.4, trusted
as stated there).

7.25 **Constructors and deletions (decided 2026-12-09, D1).** Creating
and deleting are their own concepts beside actions. Design notes: CONTEXT
"Constructors" and "Deleting is a database effect"; plan: PLAN D1. What is
built today is the subset below; the full design (function bodies,
`Db.insert` / `Db.delete`) waits for statements in constructors and for
effects (§7.25.5).

7.25.1 **Constructors.** A **constructor** makes a new aggregate or
entity. It is a top-level declaration, one per file:

```
// sales/Order.create.constructor.entia
constructor Order.create(number: String, customer: Identity<Customer>) {
    return Order {
        number := number
        customer := customer
        lines := []
        lifecycle: Draft
        fulfillment: Pending
    }
}
```

- A type may have any number of constructors, each with its own name. The
  dotted name `Type.name` follows §7.12.1 (parameters unique, types per
  §5.2) and shares one name space with the type's actions and deletions
  (§7.12.8).
- The file is `Type.name.constructor.entia`, beside the type's file (the
  checks of §7.12.9 with the concept `constructor`).
- The body ends with exactly one `return Type { ... }` (`E0267
  constructor-return` when it is missing or names another type, with a
  `fix` for the type name). Its members follow §7.12.4: every field set
  with `:=` exactly once, Option fields included, and exactly one start
  state per dimension (A1: nothing is filled in; a missing one is `E0223`
  at the type name, naming the dimension).
- **Rules and values (D2, 2026-12-13).** Before the `return` a
  constructor of an aggregate may have a `requires` block and `let`s, and
  the value after `:=` of a field, or of a field of a start state, is any
  expression of its type (§7.17): of the parameters, the `let`s before
  it, literals (`none` too) and functions.

  ```
  constructor Order.place(key: Identity<Order>, quantity: Int, price: Int) {
      requires {
          some: quantity > 0
          priced: price >= 0
      }

      let total := quantity * price
      return Order {
          key := key
          quantity := quantity
          total := total
          note := none
          lifecycle: Open { day := 1 }
      }
  }
  ```

  The rules read the parameters only: there are no states before a
  constructor, so a dimension named in a test of states there is unknown
  (`E0205`, §7.7). The
  expressions are checked like an action's values (§7.12.11: a rule that
  is not a `Bool`, a value of another type `E0226`, an unknown name
  `E0240`), and their refinements are proved (§7.19). Run (§12.3): every
  rule is read, in order; when one is false the constructor fails
  `NotEnabled` with every broken rule in `broken`; then the values are
  worked out in the order written (the `let`s, then the fields, then the
  fields of start states), and a failure there (`Overflow`) is the
  constructor's; only then is the aggregate made. A failed constructor
  ends its command like a failed action (§12.2). The invariants that read
  data are proved with the rules known (§7.44.3).
- **`if`** (2026-12-22, X1b-2): a constructor may branch with `if`,
  each branch ending with its own `return` (§7.57).
- **Reserved today** (`E0900`): any other statement in a constructor
  (loops, `fail`, `var`; construct `statement in a constructor`), a call
  (`call in constructor`) and `private constructor`. A constructor of an
  entity has the same members since X1b (§7.54); its `requires` is read
  when a command runs it (§7.54.4), and a call whose rule is false on
  every run is a build error (§7.16.4).
- The model checker's initial states are the start states the
  constructors return, in constructor file order.
- A command calls an aggregate's constructor with `let x :=
  Order.create(args)` (§7.16.2). Later the constructor only returns the
  aggregate and the command saves it with `Db.insert(x)`.

7.25.2 **Deletions.** A **deletion** says when an aggregate or entity may
be removed. It is a top-level declaration, one per file, whose body holds
only a `requires` block of named rules (§7.7; a rule may read the data of
the aggregate or entity it deletes, alone or mixed with tests of its
states):

```
// sales/Order.purge.deletion.entia
deletion Order.purge() {
    requires {
        isCancelled: lifecycle is Cancelled
    }
}
```

- The file is `Type.name.deletion.entia`, beside the type's file; the name
  space is shared with actions and constructors.
- A type may have several deletions, one per purpose. A type without a
  deletion cannot be deleted.
- The conjunction of the rules is the deletion's guard (§7.12.7). Any
  member but a `requires` block is a syntax error (`E0100`); `private
  deletion` is reserved (`E0900`). A deletion used in `remove` is called
  without arguments.
- **A rule of an entity's deletion that reads data** (2026-12-22): it may
  read the entity's fields (`enough: quantity > 5`), mix them with tests
  of its states (`status is Open and quantity > 5`) or test the entity's
  own lists (`parcels |> all(lambda parcel => parcel.shipping is Sent)`),
  which the entity's tags do not decide. A drop works each such rule out
  on the entity its keys name, at any depth (`lines[line].drop()`,
  `lines[line].parcels[parcel].drop()`), as it is before the step, like
  any value of the action (§12.3 step 2): a `Bool` per rule, `true` when
  a key names no entity (the drop then fails `NotFound`). When one is
  false the drop fails `NotEnabled`, naming every rule that does not
  hold, those on states included (§7.15.1). The rule is typed once, on
  the entity's fields, as the entity's invariants are (§7.45); a
  private action that drops an entity with such a rule works out data, so
  it is `E0900` like any private action with data (§7.13).

  ```entia
  deletion OrderLine.drop() {
      requires {
          enough: quantity > 5
          mixed: status is Open and quantity > 5
          sent: parcels |> all(lambda parcel => parcel.shipping is Sent)
      }
  }
  ```
- A deletion gives a `Deleted<Order>`, and a store's `delete` takes a
  `Deleted<...>` (the only way to get one): an aggregate a store holds
  is deleted with `FileDb.delete(order.purge())` (§7.28.3); one no store
  holds with `order.purge()` alone (§7.16.2). Either way the run's trace
  shows `deleted` (§12.4) and a later use is `E0244`.

7.25.3 **Entities.** Constructors are the only way to make an entity (no
entity record literals, `E0268`), and an entity leaves its owned list
only through one of its deletions, `lines[line].drop()` (`E0269`,
§7.14.3). Today an entity constructor is
called in a command (`OrderLine.create("L1", 3)`) and reaches the action
as an `append` parameter; `lines.append(OrderLine.create(sku, 2))` inside
an action waits for expressions in actions. An entity constructor names
every start state like an aggregate's (A1), any state marked `start`
(§7.1; `E0291` for another, `E0223` for a dimension left out), and supplies
that state's fields: `status: Open`, or `status: Backordered { expected :=
expected }`. A deletion's rules are checked when it
runs (`NotEnabled`), not proved at each use; the model checker treats
the deletion as "may remove", which is sound.

7.25.4 **Run form.** Constructors become the `creates` of the run form, as
constructors did, and an aggregate's deletions become actions with
`delete` true and their guard. Entity constructors are evaluated when the
run form is made, into entity literals: the fields and, per dimension, the
start state with its fields (`{"entity": {"fields": [...], "dims":
[{"state": 1, "fields": [...]}]}}`). `Drop` carries the guard of the
entity's deletion and its rules (§11.3): a rule on states as its tests of
the entity's states, a rule worked out on the entity as `Value k`, the let
slot the action worked its value out into (`ListFind`, `ListAt` and
`Choose` along the keys, §7.25.2).

7.25.5 **Open.** Statements in constructors other than `let` and `if`
(§7.57); a `let` that holds a `Deleted<T>` (§7.28.9); moving or
copying an entity to another aggregate (parked, CONTEXT "Moving
entities"); how a command shows a deletion's condition after `Db.load`;
who may insert or delete an aggregate of another group; references to a
deleted aggregate; private constructors and deletions; entity start
states other than the first; whether values get named constructors.

7.26 **Effects (decided 2026-12-10, U1).** An **effect** is something a
command does outside the program: write to a terminal, read what a person
types, later read and write the database or ask for the time. Functions
never have effects (§7.17): they stay pure. A command says which effects it
uses in a `uses` block, and calls an effect's **operations** by the
effect's name. This milestone has one effect, `Console`, and the commands
that use it. Decided by Niklas, 2026-12-10, in the thread "Design effects
with guess-the-number example": the word `effect`; the `uses` block as the
first member of a command's body (a block "for now", over a one-line list);
calls by the effect's name (`Console.write(...)`); one file per effect and
one per operation (`Console.effect.entia`, `Console.write.operation.entia`);
randomness is not an effect yet; loops stay bounded (no `repeat until`; on
2026-12-20 Niklas allowed `repeat` in commands, §7.51).
The rest are Claude's choices.

```entia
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

What `Console.ask` gives, `isInt` and `toInt` are §7.27 (U2), which
replaced the typed answers this section had in U1.

7.26.1 **Declaring an effect.** An effect and its operations are
declared by the standard library only, each with `intrinsic` (§7.21.1),
one per file:

```entia
// .entia/libraries/standard/console/Console.effect.entia
/// Text in a terminal: what the program writes, what a person types.
intrinsic effect Console {
    supports {
        console
    }
}

// .entia/libraries/standard/console/Console.write.operation.entia
/// Writes the text and a line break.
intrinsic immediate operation Console.write(text: String) {
}

// .entia/libraries/standard/console/Console.ask.operation.entia
/// Writes the question and reads one line, as the text it is.
intrinsic immediate operation Console.ask(question: String): String {
}
```

- `effect` and `operation` are words with this meaning only after
  `intrinsic` (§2). An effect's file is `Name.effect.entia` and an
  operation's `Effect.name.operation.entia`, beside its effect, in the same
  folder (§1.3.1, `E0213`). An operation whose effect is not declared there
  is `E0201`, at the effect's name.
- An effect's body holds its `supports` block (§13.4) and, when it has
  `atomic` operations, its `commit` block (§7.32.2). An operation says
  what it does with a word between `intrinsic` and `operation` (§7.32.1),
  has parameters, may have a result type, and has an empty body (it has
  no type parameters, U2). An operation without a result type gives no value
  (§7.26.3).
- `effect` in a file of a program, with or without `intrinsic`, is
  reserved (`E0900`, construct `effect declared by a program`, at the
  word); `intrinsic` itself stays `E0256` (§7.21.2).
- What the compiler provides is the meaning of `Console`, `Console.write`
  and `Console.ask` (§7.21.4: the files and the compiler agree, checked by
  the same test).

7.26.2 **Importing an effect.** `effect Console` is an import entry
(§1.5.1): `import standard.console {` / `effect Console` / `}`. It brings the
effect and all its operations; an operation has no entry of its own. An
effect that is imported and named in no `uses` block of the files the
import serves is `E0263 unused-import` (§1.5.4), as for any import.

7.26.3 **The `uses` block.** A command whose body begins with `uses {
... }` may call the operations of the effects it names; a command without
one has no effects, and is otherwise the same (§7.16). The block names one effect per line
and nothing else; there is no comma between names, and an empty block is
`E0100`. Each name must be an effect the file sees (§1.5): a name that is
not imported is `E0262 not-imported`, one that names nothing is `E0201`,
one that names something other than an effect is `E0226`, expecting an
effect. An effect named twice is `E0279 duplicate-effect`, at the second,
with the first in `related`. An effect named in `uses` that no call of the
body uses is `E0280 unused-effect`, at its name, with a `fix` that removes
its line. `uses` is a word only as the first member of a command's body
(§2). The formatter keeps the names in the order written. A blank line
follows the block.

7.26.4 **The body of a command** is a block of §7.17.2 (lets,
typed lets, vars, assignments, `for each`, `if`) that may use the
command's parameters, plus:

- a **call of an operation**, `Effect.name(args)`: `Effect` must be named
  in the command's `uses` block (`E0276 effect-not-in-uses`, at the
  effect's name, with a `fix` that adds the line to the block, or adds the
  block); `name` must be an operation of that effect (`E0228`, at the name,
  with a `fix` to the closest operation); the arguments follow §7.17.5
  against the parameters (`E0230` for the count, `E0226` for a type). An
  operation **without a result** is called as a statement of its own. An
  operation **with a result** is called only as the whole expression of a
  `let`, `var` or assignment; such a call elsewhere is reserved (`E0900`,
  construct `operation inside an expression`, at the effect's name), a
  call of one without a result where a value is needed is `E0226`, and a
  call of one with a result as a statement of its own is `E0226` at the
  call, with `expected` saying its value must be named;
- `return` without an expression, which ends the command. `return` with an
  expression in a command, and `return` without one in a function, are
  `E0100`. Unlike a function's body, a command's body need not end with a
  `return`.

A body begins after the `uses` block; `requires` is not allowed there yet
(`E0100`). A command creates aggregates and entities and calls their
actions and deletions as §7.16.2 and §7.28.2 say. It calls functions as
an expression does (§7.17.3).

A call of an operation in the body of a function or an operator is `E0277
effect-in-function`, at the effect's name: functions are pure.

**Parameters.** A command may have parameters (`command play(seed:
Int)`), with or without a `uses` block. Each parameter's type is `Int`, `String`, `Bool`, a
refinement of one of them (§7.23), the identity of an entity (§7.14.9) or
of an aggregate (§7.28.2); another type is reserved (`E0900`,
construct `command parameter of type T`, at the type), unless another
command calls the command (§7.52.1). Their values come
from outside the program (§7.26.6) and are checked there.

**Answers.** The result of `Console.ask` is a `String` (§7.27.1, U2; in U1
the place of the call said a type the answer was read as). The `let`,
`var` or assignment that names it is checked as for any expression of type
`String` (§7.17.5, §7.23.3): a `let` without a type holds a `String`, a
place of another type is `E0226`, at the call, and a place whose type
refines `String` has the obligations of §7.23.3, which nothing proves for
text from outside.

**Proofs.** The value of a parameter is known to be valid for its type
(§7.23.5), as a function's parameters are: it was checked at the boundary
(§7.26.6). An answer is a text about which nothing else is known. The
obligations of §7.19.3 arise in the body as in a function's.

7.26.5 **What the operations do.**

- `Console.write(text)` writes the text and a line break.
- `Console.ask(question)` writes the question and one space, with no line
  break, and reads one line (without its line break, `\n` or `\r\n`). The
  line, as it is, is the call's value (§7.27.1). Nothing is asked again
  and no message is written. When there is no line left to read, the run
  fails with `EndOfInput`. A byte order mark before the first line read is
  not part of it.

7.26.6 **Running a command.** `entia run [<dir>] <command>
[<argument>...]` runs it with a console host: what the command writes goes
to standard output, and what it reads comes from standard input. There is
one argument per parameter, in order (another count is a usage error, exit
code 2). Each argument is read as its parameter's type: for `String` the
text as it is; for `Int` the text without spaces around it must be an
optional `-` and decimal digits within the range of `Int`; for `Bool`,
`true` or `false`; for a refinement, first its base and then every rule of
the refinement and of the refinements it refines (§7.23.2). When one or
more are not, the run does not start and fails with
`BrokenInvariant` (CONTEXT "Outside input is checked at the boundary"),
listing every broken invariant of every argument that was not read, in the
order of the parameters and, for one argument, in the order declared (the
rules of the refinement it refines first): `{ "name": "BrokenInvariant",
"broken": [ { "parameter": "seed", "type": "Int", "invariant": "Int" }
] }`, where `invariant` is the name of a broken rule, or the base type's
name when the text is not one of that type.

When the command ends, by a `return` or at the end of its body, the exit
code is 0; when it fails (a call's failure, `Overflow`, `TooDeep`,
`EndOfInput`, `BrokenInvariant`), 1. What the tool prints after the
command's own text is its **result** (§12.4), on a line of its own (after
a line break when the last text written did not end with one), indented
unless `--compact`: when the command failed, when it holds aggregates
that no store was given (§12.4), or with `--trace`. Otherwise nothing more
is printed: `{ "command": "play", "result": "failed", "failure": {
"name": "EndOfInput" }, "aggregates": [] }` is printed only for a failed
`play` (§12.8). `--trace` and `--compact` come before the arguments.

The compiled module (§12.5) then has imports, the first it has: those of
the table below that its commands need (`Console.ask` is made of
`prompt` and `read`), each in the import module named before the
dot. Every command is exported under its name with the type `(trace:
i32) -> i32` (§12.5), returning 0 when there is nothing to print and
otherwise the length of the result's JSON (§12.4), which lies in memory
from address 0. Text crosses the boundary in
memory from address 0, as UTF-8:

| Import | Type | Meaning |
|---|---|---|
| `Console.write` | `(length: i32)` | write the text, then a line break |
| `Console.prompt` | `(length: i32)` | write the text, then a space |
| `Console.read` | `() -> i32` | read a line into memory, its length, or -1 at the end |
| `entia.argument` | `(index: i32) -> i32` | copy argument `index` into memory, its length |

The host makes sure memory is large enough before it writes into it.

7.26.7 **Remainder (U1).** The standard library declares
`intrinsic function remainder(a: Int, b: Int): Int` with `requires {
positiveDivisor: b > 0 }`, in `remainder.function.Int.Int.entia`. Its
value is the `r` with `0 <= r < b` such that `a - r` is a multiple of `b`,
also when `a` is negative: `remainder(-1, 100)` is `99`. It never fails.
The proofs know it exactly (the integer remainder of SMT-LIB, which agrees
for `b > 0`), so `remainder(x, 100) + 1` proves a refinement for 1 to 100.
Division stays out until rounding is decided (CONTEXT, X1).

7.26.8 **The run form, Lean and the external executor** (2026-12-10).
Commands are in the run form as `commands` (§11.3),
with what reading their arguments needs (each parameter's base, its
type's name and the rules of its refinements, base-most first), their
`uses` block and their body; `remainder` is the expression `Remainder`.
They are not in Core v3, which is about aggregates; what a command does
with aggregates and entities is in the run form (§7.28.8). Their meaning is `proofs/Entia/Core/Effects.lean`
(`Entia.Effects.runCommand`, written once for any host of the operations)
and `remainder` in `proofs/Entia/Core/Expr.lean`. Proved there, without
`sorry`: **effect soundness** (`run_effects`: when every operation a
command's body calls is of an effect its `uses` block names, which the
checker ensures with `E0276`, every event of a run is of such an effect,
and a run only adds events), what the operations do (`ask_reads`,
`ask_none`, `ask_end`, `write_writes`), that a body without operations
adds no event (`run_pure`), and that `remainder(a, b)` is the only `r` with
`0 <= r < b` and `b` dividing `a - r` (`remainder_bounds`, `remainder_dvd`,
`remainder_unique`), which never overflows (`remainder_inRange`).
Functions have no effects by construction: their evaluation is given no
host. `entia --executor ...` runs a command as §12.7 says.

7.26.9 **Not yet.** Other effects (`Db`, `Time`, `Random`, `Http`, `Log`);
effects in jobs, endpoints and queries; supplying a stand-in effect in a
test (`using`); operations inside expressions; `requires` in a command. (A loop without a bound came in
M1: `repeat`, §7.51.)

7.27 **Text from outside is text (decided 2026-12-10, U2).** Niklas,
after seeing U1 run: the loop that `Console.ask` generated (reading a
typed answer, asking again with messages of the language's own) "was way
off". What a person types is text; making a number or a `Guess` of it is
the program's own logic, with its own messages. This replaces the typed
answers of §7.26.4 and §7.26.5. Decided by Niklas: text from outside is
text, and **check first, then convert**: `isInt(text)` says whether the
text is a number and `toInt(text)` gives it, the prover refusing a call
that no check guards. He chose this ("i think it is better than the
option<> solution") over `toInt` returning an `Option<Int>` (first
accepted as "not ideal but might work here", then "not happy about it";
built and dropped before it was committed) and over a choice `Int or
NotANumber` (kept for cases with several outcomes, or where the "no"
carries information, PLAN X11). Functions stay total: he asked whether
functions should fail, with a try mechanism; Claude advised no for now,
to be revisited after choices, and nothing else was decided. The names
`isInt` and `toInt` and the rest are Claude's choices.

```entia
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
            ...
        }
    }
}
```

7.27.1 **`Console.ask` gives text.** The operation is `intrinsic operation
Console.ask(question: String): String`, without a type parameter. It
writes the question and one space, with no line break, reads one line
(without its line break; a byte order mark before the first line read is
dropped) and gives it as it is. When there is no line left to read, the
run fails with `EndOfInput`. Nothing is asked again and no message is
written. `E0278 answer-not-readable` is no longer reported (the code is
not reused), and a `let` without a type holds the answer as a `String`.

7.27.2 **`isInt` and `toInt`.** The standard library declares two
intrinsic functions (§7.21.1), imported with `function isInt(String)` and
`function toInt(String)`:

```entia
// .entia/libraries/standard/text/isInt.function.String.entia
intrinsic function isInt(text: String): Bool {
}

// .entia/libraries/standard/text/toInt.function.String.entia
intrinsic function toInt(text: String): Int {
    requires {
        isNumber: isInt(text)
    }
}
```

- `isInt(text)` is true exactly when the text, without the spaces, tabs
  and line breaks around it, is an optional `-` and one or more decimal
  digits, and the number is within the range of `Int`.
- `toInt(text)` is that number. It never fails: its rule `isNumber` is an
  obligation at each call, like any `requires` (§7.19.3), proved from the
  facts of the path: inside `if isInt(text) { ... }`, after `if not
  isInt(text) { ...; return }`, in the `else` block of `if not
  isInt(text)`, on the right of `isInt(text) and`. A call that nothing
  guards is not proved and the program is not built (`E0311`, naming
  `isNumber` of `toInt`).
- In the proofs both are functions of the text about which nothing else
  is known, except that the same text gives the same result (so
  `toInt(text)` written twice is one number), and that for a text written
  in the program both are known exactly. An obligation that depends on
  them and is not proved is `E0311`: a tested text says some number, not
  which, so `let guess: Guess := toInt(text)` needs the program's own
  range check first.

7.27.3 **`is none`.** `e is none` is an expression of type `Bool`
(§7.17.3, binding as a comparison does; it does not chain). `e` is any
expression whose type is an `Option<T>`: a parameter, a `let`, a loop's
name, a call, a field (`pick(flag) is none`, `box.note is none`; `E0226`,
at the expression, for another type, expecting an option; also where
§7.27.4 already gave a name the type `T`). It is true when the option
holds nothing. Only a name that is not a `var` is narrowed by the test
(§7.27.4): a `var` can change after it.
`is` followed by anything but `none` in an expression of a function or a
command is `E0100`.

7.27.4 **What a test tells the rest.** When the condition of an `if` is
exactly `name is none` (parentheses aside):

- in the block of its `else`, and in the condition and blocks of every
  `else if` that follows it in the same chain, `name` has the type `T`
  and is the value the option holds;
- when the block of the `if` returns (§7.17.2; in a command, when it ends
  with a `return`), the same holds for the statements after the `if` in
  its block.

Inside the block of the `if` itself, `name` stays an `Option<T>`. So after
the test no unwrapping is written. Any other condition (`not (name is
none)`, `name is none or ...`, `name = none`) tells nothing: `name` stays
an option. In the proofs (§7.19.3), where `name` has the type `T` it is a
valid `T`, and the conditions of the chain are facts as before, so for a
`number` of type `Option<Int>`, `let guess: Guess := number` after `number
is none` and `number < 1 or number > 100` were false is proved.

7.27.5 **When the program runs** `name is none` tests the option
(§12.5: a null reference), and a use of `name` as a `T` reads what the
option holds.

7.27.6 **The run form, Lean and the external executor** (2026-12-10).
`isInt`, `toInt` and `is none` are the expressions `IsInt`, `ToInt`,
`IsNone` and `Held` of the run form (§11.3). `isInt` and `toInt` are
`Entia.Text.isInt` and `Entia.Text.toInt` of `proofs/Entia/Text/Int.lean`,
which proves that a number read is within the range of `Int`
(`readInt_range`, so `toInt` never overflows), that the blanks around a
text change nothing (`readInt_trim`), and that every `Int` written in
decimal is read back as itself (`readInt_decimal`, `toInt_decimal`).
`proofs/Entia/Core/Expr.lean` proves that `toInt` where `isInt` holds
gives that number (`toInt_guarded`) and that after `is none` was false the
name is what the option holds (`isNone_some`, `isNone_none`).

7.27.8 **`else` (decided 2026-12-12, A2, Niklas).** `a else b`, where
`a` is an `Option<T>`, is what `a` holds when it holds something and `b`
otherwise. `b` is a `T` or an `Option<T>` (or `none`); the result has
`b`'s type, so `Option<T> else T` is a `T` and `Option<T> else Option<T>`
is an `Option<T>`. `else` binds tighter than a comparison and looser than
`+` and `-` (`a else b >= c` is `(a else b) >= c`, `a else b + 1` is `a
else (b + 1)`), and chains to the right: `a else b else c` is `a else (b
else c)`, the first that holds something. `b` is worked out only when `a`
holds nothing. A left side that is not an option is `E0226`. It is an
expression like any other: in functions, commands, `let`, `requires`,
invariants and after `:=` in actions. The run form is `Else { of,
otherwise, keep }` (`keep` when the result is an option); in Lean
`Expr.orElse`, typed by `ExprTy.orElse` and `ExprTy.orElseKeep`, and
covered by the type soundness proof (`eval_sound`).

7.27.7 **Not yet.** (Choices and `when` came in C1, §7.29.) `is none` on a field (`order.note is
none`) or on any expression; a way to say why text is not a number;
other conversions of text (`Decimal`, `Bool`, dates).

7.28 **FileDb and MemoryDb (decided 2026-12-10, S1).** The first
databases: a key-value store of aggregates, kept in one JSON file
(`FileDb`) or in memory (`MemoryDb`). A command gets one aggregate by its
identity (§7.33) or all aggregates of one type; querying comes later. Decided by Niklas,
2026-12-10, in the thread "Design the first database (FileDb)": FileDb
first and in a single file, so that the data can be read as JSON; no
shared `Db` abstraction, the code names the store it uses; getting an
identity that is not there fails the command; "get all" takes its type from a typed
`let`, because a type is never passed as an argument; simple blocking
concurrency, ready for running under a web server. The rest are Claude's
choices (CONTEXT "First databases").

```entia
// shop/Order.aggregate.entia
aggregate Order {
    identity number: String

    status: OrderStatus
}

// shop/openOrder.command.entia
command openOrder(number: Identity<Order>) {
    uses {
        FileDb
    }

    let order := Order.create(number)
    FileDb.insert(order)
}

// shop/confirmOrder.command.entia
command confirmOrder(number: Identity<Order>) {
    uses {
        FileDb
    }

    let order := FileDb.get(number)
    order.confirm()
}

// shop/listOrders.command.entia
command listOrders() {
    uses {
        FileDb
        Console
    }

    let orders: List<Order> := FileDb.all()
    for each order in orders {
        Console.write(order.number)
    }
}
```

7.28.1 **The effects.** The standard library declares two effects, each
with `supports { console }` (§13.4), and the same operations for each
(written here for `FileDb`; `MemoryDb.insert` and so on are the same):

```entia
intrinsic effect FileDb { supports { console }  commit { } }
intrinsic atomic operation FileDb.insert(stored: Aggregate)
intrinsic read operation FileDb.get(id: Identity<Aggregate>): Aggregate
intrinsic read operation FileDb.exists(id: Identity<Aggregate>): Bool
intrinsic read operation FileDb.all(): List<Aggregate>
intrinsic atomic operation FileDb.delete(deleted: Deleted<Aggregate>)
```

(Written short here; each is in its own file, in the canonical layout.
The words `read` and `atomic` and the `commit` block are §7.32, K1.)

`Aggregate` stands for any aggregate of the program; the files in
`standard` say it with the word `Aggregate`, which only an operation of a
store may use. The two effects share nothing: each is its own store, and a
command may use both.

7.28.2 **Aggregates in a command.** In the body of a command (§7.26.4;
§7.16.2 says it for every command):

- `let x := Aggregate.name(args)` runs a constructor of the aggregate
  (§7.25.1): `Aggregate` must be an aggregate of the program and `name` one
  of its constructors (`E0228`, with a `fix`). The arguments are
  expressions, checked against the parameters as for a function call
  (§7.17.5, `E0230`, `E0226`, refinement obligations of §7.23.3). The let's
  type is the aggregate, with its identity set by the constructor (§7.33),
  or an `Unidentified<...>` that a store gives its identity (§7.34).
- `x.name(args)` as a statement of its own calls a public action or a
  deletion of the aggregate in the let `x` (`E0228` with a `fix`; `E0242`
  for a private one; a deletion of one a store holds is given to the
  store's `delete` instead, §7.28.3, `E0299` otherwise). `x` must be a `let` whose type is an
  aggregate (`E0226` otherwise); a `var`, a parameter and a loop's name
  are not. When the action succeeds, its result replaces the aggregate in
  `x`. When it fails, the command fails with the action's failure
  (§12.2).
- `x.field` reads a field of the aggregate (not a dimension, `E0224`).
- The identity is a field like the others, `x.number`, read as an
  `Identity<Aggregate>` (§7.33.3). There is no `x.id` (S2 had one, given
  by the store; gone with I8, §7.36).
- An expression whose type is an aggregate is allowed only as such a let,
  as the receiver of an action, in `x.field`, and as the argument of
  `insert`: elsewhere it is `E0226`, expecting a value.
- A parameter of a constructor or action that is a reference to an
  aggregate (`Identity<Aggregate>`, §4.2) takes an expression of that
  type.
- A parameter of a function of type `Aggregate` (§7.58) takes the whole
  aggregate a `let` holds: `size(order)`.

`Identity<Aggregate>` is the type of an aggregate's identity (§7.33.2). A
command may have a parameter of that type (§7.26.4);
`Identity` takes one type argument, an aggregate or an entity (`E0209`,
`E0226`). Identities are compared with `=` and `/=`, with an identity of
the same aggregate or a literal of its base (§7.14.9).

7.28.3 **The operations.** Each is called as §7.26.4 says (one with a
result only as the whole value of a `let`, `var` or assignment):

- `FileDb.insert(x)`: `x` is a let holding an aggregate (`E0226`
  otherwise). The aggregate is put into the store, kept by its identity
  (§7.33.4). From then on `x` is **stored**. `insert` of an
  `Unidentified<...>` gives it its identity first (§7.34).
- `FileDb.get(id)`: the aggregate with that identity. When the store has
  none, the command fails with `NotFound { id }`. The let is stored.
- `FileDb.exists(id)`: whether the store has an aggregate with that
  identity.
- `FileDb.all()`: every aggregate of one type in the store, in the order
  of their identities (§7.33.4). The type comes from the place the value goes: `let
  orders: List<Order> := FileDb.all()`; without a type there it is
  `E0249 type-not-known`, and a type that is not a `List` of an aggregate
  is `E0226`.
- `FileDb.delete(x.purge())`: the deletion `purge` runs on the stored
  aggregate in `x` (its rules first, `NotEnabled` deletes nothing,
  §7.25.2), and what it gives, a `Deleted<Aggregate>`, is taken out of
  the store by its identity; `x` is gone as after any deletion (`E0244`
  after it, §7.16.2). Only a deletion's call gives a `Deleted<...>`, so
  `delete` takes nothing else (`E0226`), and nothing leaves a store
  without a deletion whose rules held. When the store has no aggregate
  with that identity (one another store holds), the command fails with
  `NotFound { id }`. `x` must be stored: for one no store holds the
  deletion alone deletes it (`E0299`). Whether a store holds `x` is
  known on every path: where the paths of an `if` or a `when` that reach
  what follows meet (a side or a case that returns does not) and a
  store holds `x` on some of them only (an `insert` on one side), neither
  way of deleting it fits, and both are `E0299`. The call is a statement of its
  own and gives no value (`E0226`); a `let` does not hold a
  `Deleted<...>` yet (`E0900`, PLAN.md).
- When an action changes a stored let, the store gets the changed
  aggregate. The store must still have one with its identity: after
  another let of the same identity was deleted, the command fails with
  `NotFound { id }`, so a deletion is never undone. An aggregate given to `insert` a second time, a stored one
  given to `insert`, or one whose identity the store has, fails the command
  with `AlreadyStored { id }`.

`for each name in list { ... }` (§7.17.2) walks a list here as in a
function, `FileDb.all()`'s too. `name` cannot be assigned, and no action
is called on it (`E0226`).

Within a run, what a command reads is what it wrote: `get`, `exists` and
`all` see the aggregates it inserted and changed before.

7.28.4 **All or nothing.** What a command does to a store is kept only when
the command ends without failing: the store's `commit` block runs then
(§7.32.2), and only then. When it fails (a failing action,
`NotFound`, `AlreadyStored`, `Overflow`, `EndOfInput`, ...), the store is
as it was before the command.

7.28.5 **Concurrency.** A command that uses a store holds that store for
its whole run: a second command that uses the same store waits until the
first has ended. Runs that use a store are therefore one after the other,
and nothing a command reads changes under it. For `FileDb` the hold is an
exclusive lock on the file `db.json.lock` beside the database file, taken
before the command first uses the store and released when the run ends, so
two `entia` processes
on one folder wait for each other too. Finer locking comes later.

7.28.6 **The file.** `FileDb` keeps its store in `db.json` in the
program's folder (the folder `entia run` was given). A missing file is an
empty store. The file is one JSON object with one member per aggregate
type, in the order the types first got an aggregate; each is a **list** of
the type's aggregates, in the order of their identities (§7.33.4), each
written as §12.4 writes it without the member `aggregate`, so with the
identity among its fields (§7.33.5). After a deletion took out the
aggregate with the highest `generated` number of a type, the file also
has a member named for that identity, `"Order/id": 5`, with the highest
number given (§7.34.5); a file without it has given none above what it
keeps:

```json
{
  "Order": [
    {
      "number": "A-1001",
      "status": {
        "state": "Confirmed"
      }
    }
  ]
}
```

It is written with two spaces of indentation and a line break at the end,
and only when a command that changed the store ends without failing; it is
replaced as a whole (written to `db.json.next`, then renamed). A file that is
not JSON of this form, or an aggregate in it that does not have the
fields, states and types its declaration says, fails the command that
reads it with `BrokenDatabase { reason }` and changes nothing; members it
does not know are ignored, and left out when the aggregate is written back. An aggregate read from the file is checked
against every invariant of its type (§7.37).

`MemoryDb` keeps the same in the memory of the host, which starts empty:
for `entia run` that is each run, for a host that runs many commands (a
web server, later) for as long as it runs.

7.28.7 **Running.** `entia run [<dir>] <command> [<argument>...]` runs a
command with stores as §7.26.6 says. An argument for an
`Identity<Order>` is read as its base (§7.33.2); one that is not is a
`BrokenInvariant` with `invariant` `"Identity"`. A failure of the store is
reported like any other, the identity as JSON: `{ "command":
"confirmOrder", "result": "failed", "failure": { "name": "NotFound",
"fields": { "id": "A-1001" } } }`, and a failing action as `{ "name":
"NotEnabled", "broken": [ ... ] }` (§7.15.1) or its built-in failure with
its fields.

The compiled module imports, from the module named after the store
(`FileDb` or `MemoryDb`), the operations of the table below; text and
JSON cross in memory from address 0 as in §7.26.6. Reading an aggregate is
done by the module through a cursor the host keeps on the JSON it found.

| Import | Type | Meaning |
|---|---|---|
| `insert` | `(type: i32) -> i64` | the next number of the `generated` identity named in memory (`Order/number`, §7.34.5) |
| `save` | `(length: i32)` | keep the aggregate whose JSON (§7.33.6) is in memory |
| `get` | `(length: i32) -> i32` | 1 and the cursor on the aggregate with the identity named in memory (§7.33.6), or 0 |
| `all` | `(type: i32) -> i32` | the cursor on the aggregates of the type named in memory (§7.33.6); their count |
| `delete` | `(length: i32) -> i32` | take the aggregate with the identity named in memory (§7.33.6) out of the store: 1, or 0 when it has none |
| `commit` | `()` | keep what the run did to the store (§7.32.2, K1) |
| `entia.enter` | `(length: i32)` | the cursor goes to the member named in memory |
| `entia.item` | `(index: i32)` | the cursor goes to that element, or that aggregate of `all` |
| `entia.leave` | `()` | the cursor goes back |
| `entia.int`, `entia.bool`, `entia.isNull` | `() -> i64`, `() -> i32`, `() -> i32` | what the cursor is on |
| `entia.text` | `() -> i32` | the text the cursor is on, copied into memory; its length |
| `entia.count` | `() -> i32` | the number of elements of the array the cursor is on |

A cursor on something of another form than the module asks stops the run
with `BrokenDatabase`.

7.28.8 **Proofs, the run form and Lean.** The arguments of constructors
and actions carry the obligations of §7.23.3; nothing is known about an
aggregate a store gives, beyond its type. What a constructor makes is
known from its arguments, and a call that fails on every run is a build
error (§7.16.4); what an action gives back is valid and otherwise unknown.
Since 2026-12-23 the run form carries a command's constructors, actions
and deletions of aggregates and entities (§11.3, `FnStmt::Create`, `Make`,
`Act`), and the Lean reference runs them (`Entia.Run.aggStep` in
`proofs/Entia/Core/Commands.lean`, inside `Entia.Effects.runCommand`). A
command that uses a store (an operation of `FileDb` or `MemoryDb`,
`withIdentity`) or makes an `Unidentified<...>` is not carried yet: the
run form's `commands` leave it out, an external executor (§12.7) is not
asked to run it (`entia --executor ... run` refuses with exit code 2), and
its Lean semantics are tracked as open.

7.28.9 **Not yet.** A `let` that holds a `Deleted<...>` (`let gone :=
order.purge()`, then `FileDb.delete(gone)`, as CONTEXT "Deleting is a
database effect" first wrote it): it needs a check that every path gives
it to the store; queries; calling
an action on a loop's name or a `var`; another place for the file;
optimistic concurrency; a constructor call as the argument of another
call (`Order.create("A", [OrderLine.create(...)])`, PLAN.md step 5); a
command named `memory`, which the module's exported memory already uses.

7.29 **Choices (decided 2026-12-10, C1; PLAN X11 choices).** A **choice** is a value that
holds exactly one of several other values, its **cases**. Discussed with
Niklas in the thread "Add choices with exhaustive match". Decided by
Niklas: each case is a value of its own, in its own file, and the choice
lists them with `is ... or ...` ("we start with A since it is less work",
over cases written inside a `choice Hint { ... }` block, which may be
added on top later; his worry was that every case name is a name of the
whole program). Code branches on a choice with a `when` block that names
every case, and a missing case is a build error (Claude's recommendation;
Niklas said "continue" with it on the table). The word **choice** is the
docs' word; no keyword `choice` exists. The rest of this section is
Claude's choices (mechanics).

```entia
// TooLow.value.entia
value TooLow

// Hint.value.entia
value Hint is TooLow or TooHigh or Correct

// hintFor.function.Guess.Guess.entia
function hintFor(guess: Guess, secret: Guess): Hint {
    if guess < secret {
        return TooLow
    } else if guess > secret {
        return TooHigh
    }
    return Correct
}

// in a command
let hint := hintFor(guess, secret)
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

7.29.1 **A value without fields.** `value Name` with nothing after the
name declares a value that has no fields and no invariants; `value Name
{ }` means the same, and `entia format` writes `value Name`. Such a value
is written as an expression by its name alone (`TooLow`), and `TooLow { }`
means the same. A name that starts with a capital letter followed by `{`
is a value written `Name { field := ... }` only when the `{` is followed
by `}` or by `name :=`; otherwise the `{` opens a block, so `if hint =
Correct {` reads `Correct` as the value. All values without fields of one type
are equal.

7.29.2 **The declaration.** `value Name is A or B or ...` declares the
choice `Name`, with the cases in the order written. A choice has no body:
no fields, no invariants, no braces. Each case is the name of a value
declared with `value` (with fields or without) or one of the built-in
types `Bool`, `Int`, `Decimal`, `String`, `Date` and `Instant`. It is
`E0281 invalid-choice` (at the case, or at the name for the first rule):

- a choice with fewer than two cases;
- a case named twice;
- a case that is a refinement (§7.23), a choice, a shape, an entity, an
  aggregate, a `List`, an `Option` or a generic's type parameter;
- the choice itself as a case.

A case that is not declared is `E0201` as for any type, and a case must be
imported like any type (§7.21). Importing the choice (`value Hint`) does
not import its cases; code that names a case (a value without fields, a
`Name { }`, an `is` in a `when`) imports it.

7.29.3 **Where a choice is used.** A choice is a value: it is a type of a
field of a value, of a parameter or the result of a function, of a `let`
or `var`, of an element of a `List` or of an `Option`, and of a generic's
type argument limited to `Type` or `Value`. In an aggregate or an entity,
as a field or in a state, it is reserved (`E0900`, construct `choice in an
aggregate`); so is a parameter of a command (`command parameter of type
T`, §7.26.4).

7.29.4 **A case where its choice is expected.** An expression whose type
is a case of a choice may be given where that choice is expected: a
`return` of a function with that result, a typed `let` or `var`, an
assignment to a `var` of the choice, an argument, a field of a value, an
element of a list of the choice. It becomes the choice holding that case.
Nothing else turns into a choice: `let hint := TooLow` has the type
`TooLow`. A value of a refinement of a built-in case, or of a value case,
fits as that case (`let parsed: ParsedNumber := guess` with `guess:
Guess` and a case `Int`). `=` and `/=` compare two values of one choice:
equal when they hold the same case and those values are equal.

7.29.5 **`when`.** In the body of a function or of a command with
effects:

```
when subject {
    is Case {
        statements
    }
    ...
}
```

- `subject` is any expression whose type is a choice, such as a name or
  a call (`when hintFor(guess, 5) { ... }`; `E0282 when-needs-a-choice`,
  at the subject, for another type). It is worked out once, before the
  blocks; a `var` is read once there too, so a block that changes it
  does not change which block runs.
- Each `is` names one case of that choice by the name it is declared
  with (`E0283 not-a-case`, at the name, for a type that is not one of its
  cases, and for a case named a second time). The order is free.
- Every case is named: a missing one is `E0284 missing-case` at `when`,
  naming the cases that are missing, in declaration order. There is no
  `else`.
- When `subject` is a name that is not a `var`, inside the block of `is
  Case` `name` has the
  type `Case` and is the value the choice holds, so `hint.text` reads a
  field of a case with fields.
- Exactly one block runs. A `when` returns (§7.17.2) when every block
  returns; what follows a `when` runs when the block that ran did not
  return.
- `when` is a statement, not an expression. It is not part of an action
  or a constructor.

7.29.6 **When the program runs** a choice is its case's index (counted
from 0 in the order of the declaration) and the case's value. `entia run`
writes a choice as a JSON object with one member, named by the case:
`{"TooLow":{}}`, `{"Int":5}`. Equality compares the index and then the
values.

7.29.7 **Proofs.** In the proofs (§7.19.3) a choice is its index, which
is at least 0 and below the number of cases, and a value for every case,
of which only the one at the index is meant; a valid choice is one whose
case at the index is valid. Inside the block of `is Case`, the index is
that case's, as a fact of the path. The invariants of a case are proved
where its value is made, as for any value.

7.29.8 **The run form, Core and Lean.** The run form (§11.3) lists the
choices in `choices` (`{ "name", "cases": [Ty] }`, in path order) and has
the type `{ "choice": "Hint" }`, the expressions `Case (choice, case, of)`
(the choice holding `of` as case `case`) and `CaseOf (of, case)` (what the
choice holds, where a `when` told that it holds that case), and the
statement `Match (of, arms)` with one block per case, in the order of the
declaration. `proofs/Entia/Core/Expr.lean` gives them their meaning
(the value `.case index v`), and proves that `Match` on a value made by
`Case` runs the arm of its case (`match_case`) and that `CaseOf` in that
arm is the value (`caseOf_case`). The model checker and the external
executor read them as the rest of the run form.

A list of named values of one base, each case a constant with its value
(`AuditOption.never := "never"`), is an enumeration (§7.53), not a choice.

7.29.9 **Not yet.** A test of one case as an expression (`if hint is Correct
{ }`); inline choices without a name (`Int or NotANumber` as a type, which
would make two such types with the same cases the same type); `value
None` in place of `Option` (`String or None`); cases written inside the
choice (`choice Hint { TooLow TooHigh Correct }`, `Hint.TooLow`); a choice
in an aggregate or an entity, and of entities in owned lists (waits for
the entity parity work); `when` on a `var`, a field or any expression;
a refinement as a case; reading a choice from outside (a command
parameter, a store).

### 7.30 Names inside text (decided 2026-12-11, U3)

A text can hold the names of values, which stand for those values as
text:

```
Console.write("Correct! It took {attempt} guesses.")
```

7.30.1 **Form.** In a string (§2.5), `{name}` is a name inside the text:
`{`, a name (`[a-z][A-Za-z0-9]*`), `}`, with nothing else between the
braces. This holds for every string; there is no mark on the string. The
character `{` is written `\{`. A `{` that is not the start of `{name}`
(`{` alone, `{}`, spaces, an expression, a name with a capital first) is
`E0006 invalid-name-in-text` at the `{`. A `}` that closes no name is the
character.

7.30.2 **The names.** A name is read as a name of the function or the
command where the string is: a parameter, a `let`, a `var`, the name of a
`for each`, with what the path tells about it (§7.27.4, §7.29.5). A name
that is none of these is reported as anywhere else (`E0240`), at the name.
Its type is `Int`, `String` or `Bool`, or a refinement of one of them; an
identity, of an entity or an aggregate, is not shown this way (§7.14.9);
another type is `E0226 type-mismatch` at the name.

7.30.3 **The value.** A string with names inside is an expression of type
`StructuredString` (§7.31.7), whose sentence is its texts and the values of its names, as text, one after the
other. An `Int` is written in decimal, with `-` before a negative one and
nothing else (`-7`, `9223372036854775807`); a `Bool` is `true` or `false`;
a `String` is itself, and is not read again for names. It is a `String`
wherever one is expected; it is not a literal, so it is not a `Date` or an
`Instant`.

7.30.4 **Proofs and running.** The proofs (§7.19.3) know nothing about
such a text but that it is a text: where a refinement of `String` is
expected, its rules are proved from what the path tests (`if length(text)
<= 10`), or stay unproved. In the run form (§11.3) it is the expression
`Join (parts)`, each part an expression of type `String`, `Int` or `Bool`
(a text between names is a `Text`). The WASM writes the parts into a
buffer and takes the text of it. In Lean (`proofs/Entia/Core/Expr.lean`)
`Join` is `Expr.join`, its parts written by `partText` (an `Int` by
`Entia.Text.decimal`, so `toInt` reads it back, `readInt_decimal`) and put
together by `joinTexts`; its typing rule is `ExprTy.join`
(`proofs/Entia/Core/Types.lean`): each part `String`, `Int` or `Bool`
(`Printable`), the whole a `String`. Type soundness covers it, so the
audit (`--audit`) accepts it and the external executor runs it.

7.30.5 **Not yet.** Anything but a name between the braces (an
expression, a field `{order.total}`, a call); a `Decimal`, a `Date`, an
`Instant`, an option, a list, a value or a choice as text; a way to say
how a value is written (width, digits). Names inside the text of an
action, a constructor, an invariant of an aggregate, or a command without
effects, where texts are literals: `E0900`, construct `name in a text`,
at the string.

### 7.31 Combinations: `is A and B` (decided 2026-12-11, X18)

A **combination** is a value that is several values at once: it has the
fields of all of them and fits wherever any of them is expected.
Designed with Niklas in the thread "Design and types for values" (CONTEXT
"Combinations: `is A and B`"). Decided by Niklas: `is` combines (with
`and` here, with `or` for a choice, §7.29) and never has a body;
`refines` adds rules, to one value (§7.23) or to a combination, and so
takes `and`; a combination is created with all its fields in one block;
it follows the normal rules of values. The rest of this section is
Claude's choices (mechanics).

```entia
// Employee.value.entia
value Employee is Person and Contact

// Period.value.entia
value Period refines Start and End {
    invariants {
        ordered: startDate <= endDate
    }
}

// StructuredString.value.entia (the standard library, §7.31.7)
value StructuredString is String and StructuredStringTemplate
```

7.31.1 **Declaration.** After the name of a value, `is` and two or more
**sides** joined by `and` declare a combination; the declaration ends
there, and a body after it is `E0287 invalid-combination`, at the `{`.
`refines` and two or more sides joined by `and` declare a combination
with rules: its body holds only an `invariants` block (§7.19.1), whose
rules read the fields of the combination; a field in it is `E0287`, at the
field (more fields come from one more side). `refines A and B` without
rules means the same as `is A and B`. `and` and `or` are not mixed in one
declaration, and `refines` does not take `or`: `E0287`, at the word. The
file is named as for any value: `Employee.value.entia`.

7.31.2 **Sides and fields.** A side is a value of the program with
fields (also one without any, or another combination), or a type
without fields: one of `Bool`, `Int`, `Decimal`, `String`, `Date` and
`Instant`, or a refinement of one of them. At most one side is a type
without fields. A choice, a shape, an entity, an aggregate, a `List`, an
`Option`, a refinement of a value with fields (for now) or a second side
without fields is `E0287`, at the side; a side named twice is `E0287`,
at the second; a side that is not declared is `E0201`. A combination has,
in the order of its sides, the fields of each side with fields, and for
the side without fields one field named `value` of that side's type.
Two sides with a field of the same name are `E0287`, at the later side,
also when the types agree. A combination that contains itself, through
its sides or their fields, is `E0208` (§5.3). With `value Code refines
String` and `value Tagged is Code and Contact`:

```entia
let employee := Employee {
    name := name
    email := email
}

let tagged := Tagged {
    value := "abc"
    email := "c@example.com"
}
```

7.31.3 **Rules.** A combination is **valid** when each of its fields is
valid for its type (so the side without fields keeps its refinement's
rules), each rule of each side with fields is true of it, and each of its
own rules is true. The rules of a side read the combination's fields of
the same names; in a diagnostic such a rule is named after its side,
`Person.named`, and a problem inside it is reported in the side's file.
Rules are proved where a combination is created or copied with `with`,
as for any value (§7.19.3), and are known where one is had (§7.23.5).

7.31.4 **Where a combination fits.** Where the place of an expression
says its type (§7.17.5), a combination fits where one of its sides fits,
also through a side that is a combination itself: the place gets that
side, made of the combination's fields of the side (for the side without
fields, its field `value`). A side that is a refinement fits further up
as a refinement does (§7.23.3), and a place that expects a refinement of
the side is an obligation of its rules. A combination does not fit where
a `List` or an `Option` of a side is expected when it is itself in a
`List` or an `Option` (`List<Employee>` is not a `List<Person>`), and a
side never fits where its combination is expected: create one. Fields are
read on the combination itself (`employee.email`), and a combination fits
a shape (§7.18.3) by its fields.

7.31.5 **Operators and comparisons.** A combination is compared with
`=` and `/=` as any value: two combinations are equal when every field
is. An operand next to an operand of another type is read as the side
that type is, and next to a literal as its side without fields; then the
operator of that side applies, and the result has its type: `message =
"Took 3 guesses."` compares the sentence only, and two
`StructuredString`s with the same sentence but different parts are not
equal. To compare only one side on purpose, give the combination to a
`let` of that side (§7.17.2).

7.31.6 **When the program runs** a combination is a value with its
fields (Core, §11, and the run form, §11.3, have it as such). Taking a
side is the run form's `Shape` (§7.18.5) for a side with fields and
`Field` for the side without fields, so nothing new is run or proved
beyond what values already have; `proofs/Entia/Core/Combination.lean`
states that taking a side keeps the fields of the side and that two
combinations that are equal have equal sides.

7.31.7 **`StructuredString`.** The standard library declares, in plain
Entia (none of it is `intrinsic`; decided by Niklas 2026-12-11, names his):

```entia
value Primitive is String or Int or Bool

value StructuredStringPlaceholder {
    name: String
    content: Primitive
}

value StructuredStringTemplate {
    pattern: String
    placeholders: List<StructuredStringPlaceholder>
}

value StructuredString is String and StructuredStringTemplate
```

A program has them as its own (§7.21.5). The one rule of the language
about them: a text with names inside (§7.30) is a `StructuredString`:
its field `value` is the finished text (§7.30.3), `pattern` the text as
written (a `{` or `\` of the text itself written `\{`, `\\`), and
`placeholders` each name with its value, in order (an id, §7.28.2, as its
text). It fits wherever a `String` is expected (§7.31.4), so `Console.write("Took {attempt} guesses.")`
is unchanged; `message = "Took 3 guesses."` compares the sentence
(§7.31.5); a name inside a text may itself be a `StructuredString`, and
stands there for its sentence.

```entia
let message := "Took {attempt} guesses."
message.pattern        // "Took {attempt} guesses."
message.placeholders   // [StructuredStringPlaceholder { name := "attempt" content := 3 }]
```

A map from names to values (`Dictionary`) or a pair type would read more
directly; both wait for the design of collections (Niklas, 2026-12-11).

7.31.8 **Not yet.** Giving a side whole when creating (`Person :=
person`), a refinement of a value with fields as a side, `List<Employee>`
as a `List<Person>`, and a command that takes a combination. A side
with a field named `value` and a side without fields in one combination
have the same field, which is invalid like any two sides with one field
(§7.31.2).
### 7.32 Operation kinds, `commit` and `defer` (decided 2026-12-11, K1)

What a command that fails leaves behind is said per operation. Decided by
Niklas, 2026-12-11, in the thread "Decide how effects behave when commands
fail" (CONTEXT "Effects and failing commands"): the kind belongs on each
operation, as a word in front of `operation`; the words `read`,
`immediate` and `atomic`; `defer` is a word at the call, not a kind of
operation; the end-of-command step is a block of the effect named
`commit`, and there is no failure block; nothing in the language is tied
to an effect's name: it knows the words, and every effect declares the
rest. The rule all of this follows from: **a command that fails leaves
nothing behind, except what its immediate calls already did.** The
details below are Claude's choices.

```entia
// .entia/libraries/standard/storage/FileDb.effect.entia
/// Aggregates kept in one JSON file, `db.json` in the program's folder.
intrinsic effect FileDb {
    supports {
        console
    }

    commit {
    }
}

// .entia/libraries/standard/storage/FileDb.insert.operation.entia
/// Puts a new aggregate into the store, kept by its identity.
intrinsic atomic operation FileDb.insert(stored: Aggregate) {
}

// shop/placeOrder.command.entia
command placeOrder(number: String, quantity: Int) {
    uses {
        Console
        FileDb
    }

    let order := Order.place(number, quantity, ["new"])
    FileDb.insert(order)
    let id := order.id
    defer Console.write("placed {id}")
}
```

7.32.1 **What an operation does.** Every operation carries exactly one of
three words, between `intrinsic` and `operation`:

| Word | Meaning | Operations of `standard` |
|---|---|---|
| `read` | Changes nothing. | `FileDb.get`, `FileDb.exists`, `FileDb.all`, and the same of `MemoryDb` |
| `immediate` | Happens right away and stays, also when the command fails later. | `Console.write`, `Console.ask` (it writes the question) |
| `atomic` | Changes the command's pending changes right away (the command sees them at once: the id `insert` gives, a later `all`); they land together when the command ends well, or not at all. | `FileDb.insert`, `MemoryDb.insert` |

An operation without a word is a problem of the standard library (§7.21.4,
"an operation says what it does"); so is a word that is not what the
compiler's operation does ("the operation is `read`, and what the compiler
provides for it is `immediate`"). The second check is how the body of an
intrinsic operation is held to its word: the compiler's operation is its
body. An operation written in Entia (not possible yet: an operation's body
is empty) will have its body checked against its word: a `read`
operation calls only `read` operations, an `immediate` one `read` and
`immediate` ones, an `atomic` one `read` and `atomic` ones.

7.32.2 **`commit`.** An effect with `atomic` operations has one `commit {
}` block, after its `supports` block (a blank line between them); an
effect without `atomic` operations has none. Either is otherwise a problem
of the standard library. The block is empty while the effect is
`intrinsic`: what it does is the compiler's (for `FileDb`, writing
`db.json` as §7.28.6 says; for `MemoryDb`, keeping what the run did).

When a command ends well (at the end of its body or at a
`return`), the `commit` of every effect in its `uses` block that has one
runs, in the order of the block, and then its deferred calls (§7.32.3).
When it fails, no `commit` runs and no deferred call: what its `atomic`
calls did is dropped (§7.28.4), what its `immediate` calls did stays. A
`commit` that fails fails the command (a run of `entia run` then stops
with an error of the host). Nothing else in the language knows when a
store keeps its data: the compiled module calls the effect's `commit`
import (§7.28.7), and the host no longer keeps a store's data on its own
when a command returns.

7.32.3 **`defer`.** `defer Effect.name(args)`, as a statement of its own
in the body of a command, calls the operation after the
command ended well:

- The operation must be `immediate`; on a `read` or `atomic` one `defer`
  is `E0288 defer-not-immediate`, at `defer`, with a `fix` that removes
  the word. Deferring an operation that gives a value is reserved
  (`E0900`, construct `deferring an operation that gives a value`): of
  today's operations that is `Console.ask`.
- It is checked as the call without `defer` would be: its effect must be
  in the `uses` block (`E0276`), the operation must exist (`E0228`), the
  arguments must fit (`E0230`, `E0226`, refinement obligations of
  §7.23.3), and in a function it is `E0277`.
- A deferred call gives no value: `let x := defer ...` is `E0100`, at
  `defer`.
- Its arguments are computed at the `defer`, with the values of that
  moment: a `var` changed later does not change them.
- The deferred calls run after the commits, in the order the `defer`
  statements were met when the command ran (a `defer` in a loop runs once
  per round, in order). When the command fails, none runs.
- Without `defer`, an immediate call has happened even if the command
  fails afterwards. Rule of thumb: ask immediately, do deferred.

7.32.4 **Running.** In the compiled module the arguments of each
deferred call are kept in the order met; after the body ended well, the
module calls the `commit` imports and then the operations, and only then
returns 0 (§7.26.6). The run form has `Defer` and the command's `commits`
(§11.3). The Lean executor runs deferred writes as `Entia.Effects` says
(`proofs/Entia/Core/Effects.lean`: the `deferWrite` statement, `later` and
`finish` of the host); the run form's commands have no store
(§7.28.8), so it has no `commit` to run. Proved there, without `sorry`:
`later_keeps` (a deferred write writes nothing yet and keeps its text),
`finish_writes`, `run_deferred` (a run whose body ended well writes the
kept texts after everything the body wrote, in order; a run whose body
failed writes none of them), and effect soundness with deferred writes
(`run_effects`: they are `Console` events, so `Console` is in `uses`).

7.32.5 **Not yet.** At most one effect with `atomic` operations per
command (two stores cannot land together; Claude's proposal, "maybe
later" per Niklas); the `Log` effect and `StructuredString` messages
(not now, per Niklas); deferring an operation that gives a value (an
outside call whose answer the command needs, such as a card charge, is
open in CONTEXT); keeping deferred calls when the host stops between the
commit and them, and running one again (at least once); operations and
effects written in Entia.

7.33 **Declared identities of aggregates (decided 2026-12-11, I4).** An
aggregate declares its identity the way an entity does, and a store keeps
it by that identity; the store does not make one up. Decided by Niklas,
2026-12-11, in the thread "Design declared aggregate identities":
aggregates and entities behave alike; `Order/1`, numbered by the store per
type, is a habit of one database (RavenDB) and not a thing of the
language; the identity belongs to the aggregate and each store maps it its
own way (a field in `FileDb`, the document id in RavenDB, the primary key
in SQL). The rest are Claude's choices.

```entia
// sales/Order.aggregate.entia
aggregate Order {
    identity number: String
    quantity: Int

    status: OrderStatus
}

// sales/OrderStatus.state.entia
state OrderStatus {
    start Draft {
    }
    Confirmed {
    }

    transitions {
        Draft to Confirmed
    }
}

// sales/Order.place.constructor.entia
constructor Order.place(number: Identity<Order>, quantity: Int) {
    return Order {
        number := number
        quantity := quantity
        status: Draft
    }
}

// sales/placeOrder.command.entia
command placeOrder(number: Identity<Order>, quantity: Int) {
    uses {
        FileDb
    }

    let order := Order.place(number, quantity)
    FileDb.insert(order)
}
```

7.33.1 **Declaring.** One field declared directly in an aggregate may be
marked `identity`, written in front of it as for an entity (§7.14.1), of
type `String`, `Int` or `Date`, or a value of those (§7.35). A second one (at the second `identity`,
with the first in `related`) and one of another type are `E0233
invalid-key`, at `identity`. A constructor sets it like every field
(§7.25.1), from a parameter of type `Identity<Aggregate>` (a parameter of
its base is `E0226`, §7.14.9). An action does not change it: `number :=
p` in a change action is `E0900`, construct `assign identity`.

Since I8 every aggregate declares its identity (§7.36); from I4 to I7 one
could still leave it to a store, which numbered it `Order/1`.

7.33.2 **`Identity<Aggregate>`.** `Identity<A>` of an aggregate `A` that
declares its identity is the type of that identity, with every rule of
§7.14.9 as for an entity: a value with one field, `value`, of the type of
the identity field (its base); made from the aggregate's identity field
(`order.number` in a command reads as an `Identity<Order>`),
written as `Identity<Order> { value := text }`, from a literal of the base
where one is expected, or from a command's argument (§7.26.6), which is
read as the base (the text as it is for a `String`), one that is not
being a `BrokenInvariant` with `invariant` `"Identity"`; never a value of
its base and never named inside a text; compared only with an identity of
the same aggregate or a literal. A **reference** to the aggregate is a
field, or a parameter of a constructor or an action, of type
`Identity<A>` (§4.2, §7.58). When the program runs, an identity is its base (§7.14.9):
Core and the run form have the base where a reference or an
`Identity<A>` stands.

7.33.3 **In a command** (§7.28.2), the identity is a field
like the others: `x.number`. The aggregate has it from the moment the
constructor made it, so nothing asks whether `x` is stored. `x.id` names a
field called `id` or is `E0224 unknown-field`.

7.33.4 **Stores.** The operations of §7.28.3 keep the aggregate by its
identity:

- `FileDb.insert(x)` puts `x` into the store. When the store has an
  aggregate of that type with the same identity, or `x` is stored already,
  the command fails with `AlreadyStored { id }`, `id` being the identity.
- `FileDb.get(id)` and `FileDb.exists(id)` take an `Identity<A>`; a
  missing one fails `get` with `NotFound { id }`.
- `FileDb.all()` gives the aggregates in the order of their identities:
  an `Int` by its size, a `String` or a `Date` by its bytes (UTF-8).

In a failure `id` is the identity as JSON: `{ "name": "NotFound",
"fields": { "id": "A-1001" } }`.

7.33.5 **The file.** In `db.json` (§7.28.6) a type that declares its
identity is a **list** of its aggregates, each written whole with the
identity among its fields, in the order of §7.33.4:

```json
{
  "Order": [
    {
      "number": "A-1001",
      "quantity": 3,
      "status": {
        "state": "Draft"
      }
    }
  ]
}
```

A type the file has as an object with aggregates in it (how a store kept
the ids it gave before I8, §7.36) fails the command that uses it with
`BrokenDatabase`, and is left as it is while no command uses it; an empty
object is read as a type without aggregates. Two
aggregates of one type with the same identity in a file written by hand
are not told apart: `get` gives the first.

7.33.6 **Running.** With the imports of §7.28.7, the module names the
identity's field: `get` is
given `Order/number/` and the identity as JSON (`Order/number/"A-1001"`,
`Item/id/7`), `all` is given `Order/number`, and the JSON given to `save`
has the member `identity` with the field's name
(`{"aggregate":"Order","identity":"number","number":"A-1001",...}`).
`insert` is called only for a `generated` identity (§7.34.5).

7.33.7 **A command** (§7.16) creates an aggregate with an expression for
its identity (`Order.create("A-1", 3)`). A reference to one is an
`Identity<...>`: a literal of the identity, or the identity read from a
let (`order.assign(ann.key)`, §7.16.2). Since there is one kind of command
(2026-12-23), a let itself is not a reference (it was in the older
commands of literals, from the I8 leftovers until then): references are
always written `Identity<Customer>` (Niklas). Its result (§12.4) has the
identity among the fields and no other id (§7.36).

7.33.8 **Not yet.** Identities for entities that a store gives (I7).

7.34 **Identities a store gives (decided 2026-12-11, I5).** An aggregate
whose identity is `generated` is made in two ways: with its identity, as
every aggregate of §7.33, or without one, as an `Unidentified<Order>` that
a store gives the identity when it is inserted.

```
aggregate Order {
    generated identity number: Int
    note: String
}

constructor Order.place(note: String) {
    return Unidentified<Order> {
        note := note
    }
}

command placeOrder(note: String) {
    uses {
        FileDb
    }

    let unidentified := Order.place(note)
    let order := FileDb.insert(unidentified)
    order.confirm()
}
```

7.34.1 **Declaring.** `generated` is written in front of `identity`
(`generated identity number: Int`), and only there. The field is an `Int`:
another type is `E0233`. A `generated` identity of an entity is reserved
(`E0900`, construct `generated identity of an entity`, I7). Everything of
§7.33 holds for the aggregate: a constructor that returns `Order` sets the
identity from an `Identity<Order>`, and a store keeps it by that.
`generated` is not a reserved word elsewhere.

7.34.2 **A constructor that leaves the identity out** returns
`Unidentified<Order> { ... }`: every field of `Order` but the identity,
and its start states. The name in front of `<` is `Unidentified`
(anything else is `E0267`, with a `fix`), and it is imported like every
type of `standard` (`type Unidentified`). `Unidentified<A>` of an
aggregate `A` without a `generated identity` is `E0267`, and so is setting
the identity inside one. `Unidentified<Item>` is declared in `standard`
(`intrinsic type Unidentified<Item: Entity>`); that it has the fields of
`Item` but the identity is filled in by the compiler, as the held type of
`Identity<Item>` is (§7.14.9). Both are noted as open in PLAN.md: the
language may get a general way to say them.

7.34.3 **A store that gives identities** declares a second `insert`:

```
intrinsic atomic operation FileDb.insert(unidentified: Unidentified<Aggregate>): Aggregate {
}
```

in `FileDb.insert.operation.Unidentified.entia`: the file names the type
of the parameter after `operation`, as the file of a function that shares
its name does (§7.24.5). This second `insert` is the one pair of
operations that share a name so far. `FileDb` and
`MemoryDb` declare it. Giving an `Unidentified<...>` to the `insert` of an
effect without it is `E0226`. Which of the two a call means follows from
the type of its argument.

7.34.4 **In a command.** A `let` holds the result of such a
constructor; its type is not written (`E0900`, construct `Unidentified as
a written type`) and a `var` does not hold it. Its fields but the identity
are read (`unidentified.note`); the identity is `E0224`. It takes no
action and is not saved by the command. `let order :=
Store.insert(unidentified)` gives the `Order`: the same fields with the
identity the store chose. It is stored, so it takes actions and is saved
as every stored aggregate (§7.28.2). `insert` of an `Unidentified<...>` as
a statement, without the `let`, is `E0226`. After the `insert` the
`Unidentified<...>` is not used again, and one made outside a loop is not
inserted inside it: both are `E0289 inserted-already`. Any command may
call such a constructor; without a store the `Unidentified<...>` is shown
in the result as it is (§12.4).

7.34.5 **The number.** `FileDb` and `MemoryDb` give one more than the
highest identity the store keeps of the type at that moment, counting what
the command inserted before, and 1 when it keeps none or none above 0. An
identity set by a constructor is kept as it is, so the two ways mix: after
`7` is inserted with its identity, the next given is `8`. A number is
never given again: when a store's `delete` takes out the aggregate with
the highest number of its type, the store keeps that number beside its
data, and the next one given is one more than the higher of it and the
highest kept. So an identity kept from before (in an invoice, say) never
names a newer aggregate; `FileDb.get` of it fails with `NotFound`. This
is the same for every store and every aggregate type. (Effects that
declare data of their own are a design still to come, CONTEXT.md.) No
number left above the highest is `BrokenDatabase`. In
`db.json` the aggregate is listed as §7.33.5 says. The host is asked for
the number with `insert` and the name `Order/number` (§7.33.6).

7.34.7 **`withIdentity`.** `standard` declares

```
intrinsic function withIdentity<Item: Entity>(unidentified: Unidentified<Item>, identity: Identity<Item>): Item {
}
```

in `withIdentity.function.Unidentified.Identity.entia`, imported as
`function withIdentity(Unidentified, Identity)`. `let order :=
withIdentity(unidentified, number)` gives the aggregate the
`Unidentified<Order>` becomes with that identity: the same fields, and the
identity. It is not in a store: `Store.insert(order)` keeps it as any
`Order` made with its identity. It is what a store's second `insert` does
once it has chosen the identity (a store written in Entia will call it),
and how a program chooses the identity itself for an aggregate a
constructor left unidentified. It is called as the whole value of a `let`
in a command. The first argument is a `let` of an
`Unidentified<...>` and the second fits the `Identity<...>` of its
aggregate (`E0226`); another number of arguments is `E0230`. The
`Unidentified<...>` is used up as by `insert` (§7.34.4, `E0289`). Like the
fields of `Unidentified<Item>`, what the function does is filled in by the
compiler.

7.34.6 **Not yet.** Other types than `Int`; entities (I7); a parameter or
a field of type `Unidentified<...>`; a store written in Entia that
declares the second `insert` itself.

7.35 **Identities of several fields (I6, Claude's proposal).** The
identity of an entity or an aggregate may be a value of several fields:

```
value OrderNumber {
    year: Int
    serial: Int
}

aggregate Order {
    identity number: OrderNumber
}
```

7.35.1 **The type.** The value is declared with a body of fields, each a
`String`, an `Int` or a `Date`, and at least one. A value with a field of
another type (a `Bool`, a list, another value), a refinement, a choice or
a combination as the type of an identity is `E0233`. The value may have
invariants. A `generated` identity stays an `Int` (§7.34.1).

7.35.2 **Using it.** Everything of §7.14.9 and §7.33 holds with the value
as what the identity holds: `Identity<Order> { value := number }` makes
one from an `OrderNumber`, `id.value` gives the `OrderNumber`, a
constructor sets the field from an `Identity<Order>`, and two identities
of one type are equal when every field is. No literal is such an identity
(`E0226`).

7.35.3 **Stores and owned lists.** A store keeps the aggregate by the
whole value, and an entity is found in its list by the whole value.
`NotFound`, `AlreadyStored` and `DuplicateKey` carry it as an object
(`{ "year": 2026, "serial": 1 }`). The order of two such identities
(§7.33.4) is that of their first field that differs, in the order the
value declares its fields: numbers by size, texts by their bytes.
`db.json` writes the identity as the object, in its place among the
fields. The host is asked with the object after the field's name
(`Order/number/{"year":2026,"serial":1}`).

7.35.4 **Not yet.** A command does not take such an identity as a
parameter (`E0900`): it takes the fields and makes it. A command without
effects has no way to write one, so it does not create such an aggregate
or entity.

7.36 **Every aggregate declares its identity (I8).** An aggregate without
a field marked `identity` is `E0233`, at its name, as for an entity
(§7.14.1). What a store gave an aggregate that declared none is gone:

- the ids `Order/1` a store numbered per type, in command arguments, in
  `db.json` (a type is a list, §7.33.5; one written as an object with
  aggregates in it is `BrokenDatabase`), and in failures (`NotFound` and
  `AlreadyStored` carry the identity);
- `x.id` and `E0286 not-stored` (§7.28.2): an aggregate a store numbers
  declares `generated identity id: Int` and is made as an
  `Unidentified<...>` (§7.34), so it has no identity to read before
  `insert`;
- the implicit `id` and `E0215` (§4.3);
- the member `id` of an aggregate in a command's result, and the id in a
  trace entry of a deletion: `"deleted"` is the identity of the aggregate
  that is gone (§12.4).

A reference to an aggregate is its identity (§7.33.7). The parts of the compiler,
the host and the Lean executor that carried store-given ids are gone
(PLAN.md, I8 leftovers, 2026-12-12): the id slot of an aggregate at run
time, the import `entia.id`, and `db.json` types kept by number.

7.37 **What an operation gives is checked (decided 2026-12-10 and
2026-12-11, R1).** A value an operation of an effect gives back to a
command comes from outside the program: a reply, a line typed by a
person, an aggregate read from `db.json` that someone may have edited by
hand. Nothing proved it, so before the command sees it, it is checked
against every invariant of its type (CONTEXT "Functions never fail;
invariants are checked at process boundaries"; Niklas, 2026-12-11:
values returned from effects have their invariants checked at the
border, `FileDb.get` from a hand-edited `db.json` included). The check
follows from the type the operation declares and from nothing else: the
same rule holds for every operation of every effect, and a type with
nothing to check costs nothing (`Console.ask` gives a `String`).

7.37.1 **What is checked.** At every place inside the value, the value
there against its type:

- a refinement (§7.23): first its base, then every rule of it and of the
  refinements it refines, base-most first;
- a value (§7.19): first each field, then its invariants, in the order
  declared; a choice (§7.29): the case it holds;
- an `Option`: what it holds, when it holds something; a `List`: each
  element in order;
- an entity (§7.14): first each field and the fields of the state each
  dimension is in, then the invariants written inside it: those over its
  states (§7.14.8), then those that read data (§7.45), each kind in the
  order declared;
- an aggregate: first each field and the fields of the state each
  dimension is in; then its identities (§7.14.1): in each owned list in
  field order, an entity whose identity an entity before it has, earlier
  in its list or in an earlier owned list of the same entity type, breaks
  `uniqueIdentity` (one entry for it, in the order of §12.3, 4); then its
  own invariants: those over its states and its owned lists (§7.8), then
  those that read data (§7.44), each kind in the order declared.

7.37.2 **`BrokenInvariant`.** When one or more do not hold, the command
fails at that call with `BrokenInvariant`, as an argument that breaks a
rule does (§7.26.6), listing every broken one in the order of §7.37.1. Each
entry names the operation, the identity of the aggregate when the value
is or is in one, the place inside it when it is not the value itself, the
type whose rule it is, and the rule's name:

```json
{ "name": "BrokenInvariant", "broken": [
  { "operation": "FileDb.get", "identity": "A-2", "field": "total",
    "type": "Money", "invariant": "notNegative" },
  { "operation": "FileDb.get", "identity": "A-2", "field": "lines[L1].status.by",
    "type": "TrimmedNotEmptyString", "invariant": "notEmpty" },
  { "operation": "FileDb.get", "identity": "A-2", "type": "Order",
    "invariant": "confirmedMeansPicked" } ] }
```

The place is the path of field names from the value, a dimension's name
before the field of its state (`status.by`), an entity of a list by its
identity (`lines[L1]`) and another element by its index from 0
(`tags[2]`). The command changes nothing (§7.28.4); what `immediate`
operations did before stays (§7.32.1). A rule that cannot be worked out
(`Overflow`) fails the command with that failure instead. `FileDb.all`
checks every aggregate it gives; `exists` gives a `Bool`, `insert`
nothing.

7.37.3 **Proofs.** Inside the command the value is then known to keep
every invariant of its type, as one the program made.
`proofs/Entia/Core/Results.lean` states the check on a model of a type
(its parts and its rules) and proves that the list has every broken
invariant at every place of the value and nothing else (`mem_broken`), so
it is empty exactly when everything holds (`broken_nil`). Commands with
stores are not in the run form yet (§7.28.8), so the external executor
does not run this check.

7.37.4 **Not yet.** Two aggregates of one type with the same identity in
the file (§7.33.5); a value given by an operation of an effect written in Entia.

7.38 **Chains: `|>` (decided 2026-12-12, P1).** Niklas, 2026-12-12: the
dot is for the fields of a value only (`order.lines`; widened 2026-12-22,
for now: a dot call changes something in place, see docs/CONTEXT.md "What
the dot means"); several calls after
each other are written as a **chain**, with `|>` ("i like if . is separate
from the chaining", "lets do pipe"). A chain is only a way of writing
calls: `a |> f(b, c)` is the call `f(a, b, c)`, and `a |> f()` is `f(a)`.
The ordinary call stays, so both are written; neither is rewritten into
the other by the formatter.

```
function shout(name: String): Int {
    return name |> trim() |> length()      // length(trim(name))
}
```

7.38.1 **Form.** `|>` is one token (§2.6). It follows an expression and is
followed by a call `name(arguments)` of a function (§7.17.4); anything
else after it is `E0100`. It binds as `.field` and `with` do, tighter
than every operator, and to the left: `a |> f() |> g()` is `g(f(a))`,
`lines |> count() > 0` compares the count, and `a + b |> f()` is `a +
f(b)`; a left side with an operator is written in parentheses, `(a + b)
|> f()`. An operation of an effect (§7.26.4) and an action (§7.28.2) are
not called this way.

7.38.2 **Meaning.** The expression on the left is the first argument of the
call, before the arguments written. Everything about a call holds for it
as if it were written `name(a, b)`: the function that is meant (§7.24.5),
the number and the types of the arguments (`E0230`, `E0226`), what
`requires` asks (§7.19.3) and generics (§7.22.4). Nothing of a chain is
left in Core or in the run form (§11).

7.38.3 **Lines.** A line that starts with `|>` continues the line before
it (§3). The formatter (§8.2) keeps a chain that fits on its line; in a
line that is too wide, every `|>` outside brackets starts a line of its
own, one level deeper.

```
return lines
    |> where(lambda line => line.quantity > 0)
    |> sum(lambda line => line.price)
```
(The `lambda` of this example comes with the next milestone.)

7.39 **Lambdas and parameters that take a function (decided 2026-12-12,
L1).** A function may take a function: a parameter whose type is written
like the header of a function, `keep: function(Item): Bool` (Niklas,
2026-12-12: "like a function header"). What is given for it is a
**lambda**, a small function written where it is used, `lambda line =>
line.quantity > 0` (Niklas, 2026-12-12: the word `lambda`, the names
without parentheses, `=>`; "lambda it is"), or the name of a function.

```
function twice<Item: Type>(start: Item, step: function(Item): Item): Item {
    return step(step(start))
}

function demo(by: Int): Int {
    return 1 |> twice(lambda n => n + by) |> twice(double)
}
```

7.39.1 **A parameter that takes a function.** The type `function(Types):
Type` is written with the word `function`, the types of the parameters
between `(` and `)` with `,` between them (none: `function(): Int`), `:`
and the type of the result. It is the type of a parameter of a function
(§7.17.1), and of a field of a value (§7.50), and nothing else: as the
type of another field, a `let`, a result, a
parameter of an operator, a command, an action or a constructor, or
inside `List< >`, `Option< >` or another function type, it is `E0900`,
construct `function type`, at the word `function`. Its types follow
§5.2 and may be type parameters of the function (§7.22.2); a type
parameter that is only in the result of a function type counts as being
in the type of a parameter (`E0258`), since a lambda says what it stands
for (§7.39.4). In the name of the file (§1.3.1) such a parameter is the
word `function`: `where.function.List.function.entia`. Two functions of
one name (§7.24.5) are not told apart by what their function parameters
take.

In the body, and in `requires`, the parameter is used in two ways only:
it is called, `keep(item)`, as a function with those parameters and that
result (`E0230`, `E0226`), or given as it is where another function
takes a function of the same type. Any other use (`let f := keep`,
`keep = keep`, returning it) is `E0226`. A call `name(...)` names the
parameter when there is one of that name.

7.39.2 **A lambda** is written `lambda`, its names with `,` between
them, `=>` and one expression: `lambda line => line.price`, `lambda
total, line => total + line.price`, without names `lambda => 0`. A name
may be followed by `:` and its type, `lambda order: Order => order.total`.
`lambda` is a word only in front of a name or `=>` (it is not reserved),
and `=>` is one token. The expression goes as far as it can: to the `,`
that ends the argument, or the `)`.

A lambda is written only as an argument for a parameter that takes a
function: anywhere else it is `E0900`, construct `lambda outside an
argument`, at the word `lambda`. It has as many names as the function
type has parameters (`E0230`, at `=>`), each name has the type of its
parameter, and a type that is written must be that type (`E0226`). The
names are lets of the expression: they are distinct from each other and
from the parameters and lets in scope (`E0241`). The expression has the
type of the result (§7.17.5), and reads its own names and the
parameters and lets of the function it is written in, as they are when
the call is made (a `var` with the value it then has).

7.39.3 **A function by its name.** Where a parameter takes a function,
the name of a function of the program is given as it is, without `( )`:
`lines |> where(isOpen)`. The function has no type parameters and no
parameters that take a function (`E0900`, construct `generic function as
an argument`), and its parameters and result are the types asked
(`E0226`, at the name); of several functions of that name (§7.24.5) the
one with those parameters is meant. A parameter or let of that name is
meant first (`E0226`: it is a value). A function that states `requires`
is given through a lambda, `lambda n => half(n)`, so that its rules are
proved in the program's own text (`E0900`, construct `function with
requires as an argument`); so is a function of the standard library
(`E0900`, construct `standard function as an argument`). The name is a
use of that function as a call is: a function of another folder is
imported (§1.5.4; `E0262` without it, and the import is not unused).

7.39.4 **Type parameters.** In a call of a generic function (§7.22.4),
the arguments that are not functions say first what the type parameters
stand for. Then each function argument, in order: the types of a
lambda's names must be known by then, from the arguments before it or
from the types written at its names (`E0249`, as §7.22.4, when a type
parameter is not), and the type of its expression says
what a type parameter in the result of the function type stands for.
So in `lines |> select(lambda line => line.price)` the result is a
list of what `line.price` is.

7.39.5 **In the run form** there are no functions as values. A function
with a parameter that takes a function is not in the run form itself,
as a generic function is not (§7.22.5): for each use there is one
function, named with what was given (`twice<Int>(demo.lambda1)`,
`twice<Int>(double)`), in which a call of the parameter is a call of
what was given. A lambda is a function of the run form, named after the
function it is written in and numbered in the order of the text, a
lambda inside another before it (`demo.lambda1`; in a use of a generic
function `pick<Int>.lambda1`); its parameters are its names and then
each parameter and let of that function that its expression reads,
which every call passes on (in the use, parameters named
`step.by`). A lambda may call or give on a parameter of that function
that takes a function. Core, the code generator and the reference
executor see only functions and calls. **[Lean: nothing new reaches
Core]**

7.39.6 **Proofs.** What §7.19 proves is proved for each function of
§7.39.5, as for a type parameter limited by a shape (§7.24.3). The
expression of a lambda is proved as the body of its function: what it
builds and calls must hold for every value of its names and of what it
reads, knowing their types only, not what the function it is written in
knows at the call. A diagnostic of such a proof is at the lambda. A
call of a function that was given a lambda is read with that lambda:
what `twice(start, lambda n => n + start)` gives is known to the
proofs of the function it is written in.

7.39.7 **Ending.** Evaluation still always ends (§7.17.6). A call in the
expression of a lambda, and a function given by its name, count as
calls made by the function they are written in for the cycles of
§7.17.4 (`E0248`), and that function itself must not be called or
named there: a function is not called again through a function it
gives (`E0248`, at the function). A function that calls itself gives its function
parameters on unchanged (`E0900`, construct `call of itself with
another function`), so that its uses are finitely many and §7.19.6
proves that it ends.

7.39.8 **Not yet.** A function kept in a `let` or a list, or returned
(a field of a value keeps one since L7, §7.50); a lambda with statements; a generic function, or one that
itself takes a function, given by its name; a lambda in an action that
reads a field of the aggregate by its name alone (§7.12.11).

7.40 **Lists in functions: `count`, `at`, `append` (L1b).** The
standard library declares three intrinsic functions (§7.21.1) for every
list, and everything else about lists is written with them in Entia
(§7.39): a function walks a list with `for each item in items`, or with
a loop over its positions from 0 to its count less one (§7.17.2), and
builds one with `append`.

```
intrinsic function count<Item: Type>(items: List<Item>): Int
intrinsic function at<Item: Type>(items: List<Item>, position: Int): Item
intrinsic function append<Item: Type>(items: List<Item>, item: Item): List<Item>
```

They are imported as `function count(List)`, `function at(List, Int)`
and `function append(List, Item)` (§1.5). A program may declare
functions of these names for other parameter types (§7.24.5), not for
these (`E0200`). The first argument is a list (`E0226`, expected `a list`);
`Item` is what it holds. A wrong number of arguments is `E0230`.

7.40.1 **`count(items)`** is how many items the list has, an `Int`.

7.40.2 **`at(items, position)`** is the item at the position: the first
item is at 0, the last at `count(items) - 1`, as a loop `for each position
in 0 to count(items) - 1` counts (Niklas, 2026-12-20: positions start at
0). `position` is an `Int` (`E0226`). Its rule `inRange: position >= 0
and position < count(items)` is proved at each call (§7.19.3), so a
position outside the list never runs.

7.40.3 **`append(items, item)`** is a list with the items of `items` and
then `item`, which has the type of the items (§7.17.5: a value for an
option is wrapped). `items` is not changed (§7.17: values do not change).

7.40.4 **Proofs.** Of a list written in the function, `[a, b]`, the
proofs know the items; of any other list they know its count only: a
number of its own that is at least 0, the same each time the list is
read, and one more after `append`. An item read from a list that
`append` gave is a value about which only its type is known (`E0311`
rather than `E0310` where a proof needs more); of any other such list
the item at a position is the same each time it is read (Y1, §7.43.5). A counterexample shows the count of a list
parameter as `count(name)`.

7.40.5 **Run form.** `listCount`, `listAt { element, of, position }`
and `listAppend { element, of, item }` (§11.3). **[Lean: `Expr.count`,
`Expr.itemAt`, `Expr.append`; `eval` fails `unproved` outside the list;
typing rules and their soundness in `Types.lean`]**

7.41 **List functions of the standard library (L2).** Niklas,
2026-12-12: the SQL names, "keep where ... so select goes with that",
"for now". The standard library declares, written in Entia with `count`,
`at` and `append` (§7.40) and a parameter that takes a function (§7.39):

```
function where<Item: Type>(items: List<Item>, keep: function(Item): Bool): List<Item>
function select<Item: Type, Result: Type>(items: List<Item>, change: function(Item): Result): List<Result>
function any<Item: Type>(items: List<Item>, test: function(Item): Bool): Bool
function all<Item: Type>(items: List<Item>, test: function(Item): Bool): Bool
function sum<Item: Type, Number: Addable>(items: List<Item>, of: function(Item): Number): Number
function firstOrNone<Item: Type>(items: List<Item>, test: function(Item): Bool): Option<Item>
function count<Item: Type>(items: List<Item>, test: function(Item): Bool): Int
```

`where` gives the items for which `keep` gives true, in their order;
`select` what `change` gives for each item, in their order; `any`
whether `test` gives true for at least one item (false for an empty
list) and `all` whether for every item (true for an empty list); `sum`
what `of` gives added up, for every type that fits `Addable` (L4,
§7.41.4): the zero of the type for an empty list; `Overflow` as `+`,
§7.17.3;
`firstOrNone` the first item for which `test` gives true, or `none`;
`count` with a `test` (L3) how many items it gives true for.
They are imported as `function where(List, function)` and so on (§1.5:
a parameter that takes a function is the word `function`).

```
lines |> where(lambda line => line.quantity > 0) |> sum(lambda line => line.price)
```

`first(items, test)` (Y1) is the first item for which `test` gives true,
for a list in which `any` finds one (§7.43.6). `where` promises that its
list is not longer than `items`, and `select` that its list has as many
items (§7.43.6).

7.41.1 **As the program's own.** Each of these is a file of the
standard library with a body, and a program has it as if one of its own
files declared it (as the values of §7.21.5): it is checked, proved and
built with the program, for the uses the program makes of it (§7.39.5).
Nothing about them is built into the compiler. A program may declare
functions of these names for other parameter types (L3, §7.24.5): its
own `sum(a: Money, b: Money)` beside the `sum` of a list.

7.41.2 **Type parameters.** In a function of the standard library a
type parameter hides a type of the program that has its name: a program
may declare an `Item` or a `Result` of its own.

7.41.3 **Not yet.** A type whose `+` or `<` has a `requires` fits
no shape (§7.24.2), so it has none of the functions of §7.41.4.

7.41.4 **Written once for a shape (L4).** Niklas, 2026-12-12: "couldn't
sum work on a shape that supports + operator", "and similar". These are
written once, in Entia, for every type that fits a shape (§7.24), a
program's own types included:

```
function sum<Item: Type, Number: Addable>(items: List<Item>, of: function(Item): Number): Number
function min<Item: Ordered>(items: List<Item>): Item
function max<Item: Ordered>(items: List<Item>): Item
function minOrNone<Item: Ordered>(items: List<Item>): Option<Item>
function maxOrNone<Item: Ordered>(items: List<Item>): Option<Item>
function orderBy<Item: Type, Key: Ordered>(items: List<Item>, of: function(Item): Key): List<Item>
function contains<Item: Value>(items: List<Item>, item: Item): Bool
```

- `sum` starts from the constant `Number.zero` (§7.42.5) and adds with
  the `+` of the type: `Int`, `Decimal`, or a value of the program with
  a `+` and a `zero`.
- `min` and `max` give the least and the greatest item by `<`; of
  several equal ones, the first. Each has the rule `notEmpty:
  count(items) >= 1`, proved at the call (§7.19.3): of a list written in
  the function it is known, of another list say it first (`if
  count(prices) >= 1`). `minOrNone` and `maxOrNone` have no rule and
  give `none` for an empty list.
- `orderBy` gives the items from the least to the greatest of what `of`
  gives for each; items for which it gives the same keep their order.
- `contains` is whether an item of the list `=` `item`; for lists of
  values.

A type that does not fit the shape is `E0226`, saying what it lacks
(§7.24.3).

7.41.5 **Counting by a key (L5).** Niklas, 2026-12-14: "each key once"
written as `all` over `count` is hard to read, "maybe we need a new
grouping thing"; 2026-12-15: `allDifferent` is "a bit too specific and
not general enough", "maybe a countBy?". The standard library declares,
in Entia, in `standard/collections`:

```
value Counted<Key: Value> {
    key: Key
    count: Int
}

function countBy<Item: Type, Key: Value>(items: List<Item>, of: function(Item): Key): List<Counted<Key>>
```

`countBy` gives one `Counted` for each key that `of` gives for the
items, with how many items give it, in the order the keys first come;
`[]` for an empty list. Keys are compared with `=`, so `Key` is a value
(§7.24.1). "Each key once" is then a rule on what it gives:

```
invariants {
    keysOnce: questions
        |> countBy(lambda question => question.key)
        |> all(lambda counted => counted.count = 1)
}
```

It is imported as `function countBy(List, function)`; a program that
writes the type `Counted` imports `value Counted` too. `Counted` is a
value with type parameters (§7.49) of the standard library, so a program
cannot declare its own `Counted` (`E0200`, §7.41.1). Nothing about it is
built into the compiler: the proofs read its loops as they read any
function's. On a constant, and on a list a function writes out, they read
it round by round (§7.42.6.1), so the rule above holds or is `E0310` at
the constant or the function; it reads about n²/2 rounds for n items,
which keeps it within the budget of one proof up to about 440 items. A
constant's own rules are run, not proved (§7.42.6), so no budget applies
there. On a list written out of values a function is given, the keys are
not known, so the count `countBy` has built is one of a few numbers; the
proofs still read it round by round (§7.42.6.1), so `[a, b, c]` with
keys that must differ holds `keysOnce` and `[a, a, a]` breaks a rule
`counted.count <= 2`. Over a list nobody knows when the program is
built (an aggregate's field after `append`, a list a function is given)
its loop is read exactly since Y2c (§7.46.7): it appends, for each item
that is the first with its key (no item before it has that key), that
key with the count of the items that have it. So `keysOnce` above is
proved through an action that appends a key the list does not contain
(case `standard/count-by-unknown-list`), and that every item's key is
among the keys it gives, where `countBy` is read outside the rule (a
`let`; §7.46.8). Written so, `countBy` reads its list
about n²/2 times for n items at run time, however many keys there are
(before Y2c n times the number of keys).

7.41.6 **Pairing two lists (L6).** Niklas, 2026-12-15: the rules that
check a questionnaire's texts against its definition (every question
has a text, no text for another question, the same for options) are
hard to read, "there are more which are bad"; 2026-12-14 he decided the
texts follow the definition's structure. The standard library declares,
in Entia, in `standard/collections`:

```
function allPaired<Item: Type, Other: Type>(items: List<Item>, others: List<Other>, test: function(Item, Other): Bool): Bool
```

`allPaired` is true when the two lists have as many items and `test`
gives true for the items at each position: the first with the first,
the second with the second, and so on. Two empty lists give true; lists
of different lengths give false without calling `test`. Texts that
follow a definition in order are then:

```
invariants {
    sameQuestions: questions |> allPaired(definition.questions, lambda text, question =>
        text.key = question.key)
}
```

It is imported as `function allPaired(List, List, function)`. Nothing
about it is built into the compiler: the proofs read its loop as they
read any function's, round by round on a constant and on a list a
function writes out (§7.42.6.1), so such a rule holds or is `E0310` at
the constant or the function, with an example (`[b, a]` paired with
`[a.key, b.key]` where the keys differ). It reads n rounds for n items;
an `allPaired` inside the test of another (each question's options
against the question's) reads the inner rounds for each pair.

7.42 **Constants (decided 2026-12-12, N1).** Niklas, 2026-12-12: a
zero for a generic `sum` "looks more like a constant" than a function
`zero()`. He picked constants **only on a type** (no free-standing
ones), values that are expressions "but only constant expressions
proven at build", and running Entia code while building ("like comp
time in some language but without the keyword").

```
/// Int.zero.constant.entia
constant Int.zero := 0

/// Order.maxDiscount.constant.entia
constant Order.maxDiscount := Order.discountSteps |> sum(lambda step => step)
```

7.42.1 **Declaring.** `constant Type.name := expression`, or with the
constant's type written, `constant Type.name: Type := expression`, one
per file, in `Type.name.constant.entia` (§1.3; another name is `E0213`).
The type is written only where the value cannot tell it, exactly as for a
`let` (decided by Niklas, 2026-12-14: "Type optional, like let",
§7.17.2): without it the constant has the type its value has where the
place says nothing (§7.17.5), so `constant Questionnaire.audit :=
Questionnaire { ... }` is a `Questionnaire`, `[5, 10, 20]` a `List<Int>`
and `0` an `Int`. With it, the value's place says its type: `constant
Decimal.zero: Decimal := 0`, `constant Money.note: Option<String> :=
none`, and `constant Money.steps: List<Int> := []`; a written type may also
view a refinement as its base or check a value against a refinement's
rules, as a typed `let` does (§7.23.3). A bare `none` or `[]` without the type is `E0249
type-not-known`, at the value, saying to write the type; one deeper in
the value is `E0249` as in a `let`. A constant that uses other
constants without their type written gets its type after theirs; a
cycle is `E0248` (§7.42.2).
`constant` is a word with this meaning only at the start of a file and
in a shape (§7.42.5). The type before the dot is the type the constant
**belongs to**: any type the file sees (§1.5), a value, an entity, an
aggregate, a choice or a type of the standard library, so a program may
write `constant Int.secondsPerDay := 86400`. An unknown type is
`E0201`; a shape, or `List`, `Option`, `Identity` or `Unidentified`, is
`E0226`. The constant's own type is any type (it need not be the type it
belongs to: `constant Order.maxLines := 50`). Two constants of one
name, `Int.zero` in two files or a program's `Int.zero` beside the
standard library's, are `E0200`. A constant and a field of its type may
share a name: a field is read through a value, a constant through the
type.

7.42.2 **The value.** Any expression of a function (§7.17) without its
names: a constant has no parameters and no lets (a name is `E0240`).
It may use literals, values, other constants, operators, functions and
lambdas; there are no effects in an expression (§7.26). Its type must be
the declared type, when one is written (`E0226`). Like the body of a
function, its rules must hold: the invariants of the values it makes and
the `requires` of what it calls; since its value is known, they are
checked by running it (§7.42.6.2), and one that is false is `E0310`. A constant that uses itself, directly or
through other constants or functions, is `E0248`, at the first in the
cycle.

7.42.3 **Using.** `Type.name` is an expression wherever one may stand,
in functions, commands and other constants: `Int.zero`,
`Order.maxDiscount`. The type before the dot is not a value: `Money.zero`
names the constant, never a field. A name that is no constant of that
type is `E0295 unknown-constant`.

7.42.4 **Imports.** A constant of another folder or of the standard
library is imported by its own entry, `constant Int.zero`; importing the
type does not bring its constants (§1.5.1). A constant of the same
folder needs no entry. A constant a shape asks for (§7.42.5) and finds
for a type needs no entry, as an operator it asks for.

```
import standard {
    value Int
    constant Int.zero
}
```

7.42.5 **Shapes ask for constants.** A shape with a type parameter may
ask for a constant of it: `constant Item.zero: Item`, without a value
(`E0100` with one). Any other type before the dot is `E0226`; a name
asked for twice is `E0200`. A type fits the shape only when it has every
constant the shape asks for, of the type asked for with the type in
place of `Item` (§7.24.3, `E0226` naming what is missing). In a function
whose type parameter the shape limits, `Item.zero` is that constant: for
each use, the constant of the type that stands for `Item` (§7.22.5). A
constant the limit does not ask for, or one of a type parameter limited
by `Type` or `Value`, is `E0295`.

```
shape Addable<Item: Type> {
    operator "+"(a: Item, b: Item): Item
    constant Item.zero: Item
}

function total<Item: Addable>(items: List<Item>): Item {
    var sum: Item := Item.zero
    for each position in 0 to count(items) - 1 {
        sum := sum + (items |> at(position))
    }
    return sum
}
```

7.42.6 **Worked out when the program is built.** A constant is checked
and compiled as a function without parameters whose name is
`Type.name`; a use is a call of it. When the program has no other error:
first every constant is run once, as `entia run` runs a function without
parameters (§12.8), and the run checks the constant's own rules
(§7.42.2, §7.42.6.2); then the body of each becomes the value it gave,
and the rest of the program is proved, once, and built with those
values. So the proofs know each
constant exactly: with the value above, a rule `discount <= 35` holds
for `Order.maxDiscount`. A run that fails (an `Int` that overflows,
§7.17.3) is `E0296 constant-fails`, at the constant, naming the
failure. Functions are total (§7.19), so working out a constant always
ends. `entia run <folder> Int.zero` runs a constant as a function
(§12.8). A value the run form cannot write as a literal (an entity)
stays a body that runs at each use; the proofs then read the body.

7.42.6.1 **Loops whose numbers are known (N4, 2026-12-14).** Since the
value of a constant is known, a rule on it may call functions whose loops
run over that value: `count` with a lambda, `all` inside `all`, or a
program's own helper that searches a list:

```
/// Translation.value.entia
invariants {
    keysOnce: texts |> all(lambda entry => texts |> count(lambda other => other.key = entry.key) = 1)
}

/// positionOf.function.List.String.entia
function positionOf(questions: List<Question>, key: String): Int {
    for each position in 0 to count(questions) - 1 {
        if (questions |> at(position)).key = key {
            return position
        }
    }
    return -1
}
```

Where the proofs read a call (§7.19.3) and both numbers of a `for each
name in first to last` loop in it are literals, as `count` of a list
whose items are written out gives, the loop is read **round by round**:
each round with its number and the `var`s the round before left, and the
loop returns what the first round that returns gives (Lean:
`iterate_append` in `Unroll.lean`, the reference loop read in parts). It
is the run itself, worked out in the formulas, so no loop invariant is
needed for it: those stay for the proof of the function itself, which
reads the loop for any numbers (§7.19.7, §7.43.5). What literals decide
is worked out as the rounds go (`+ - *`, comparisons, `and`, `or`, `not`,
and an `if` whose test they decide), so on a constant such a rule ends as
`true` or `false`. So `keysOnce` holds of
a `Translation` constant whose keys differ and is `E0310` for one with a
key twice, and a rule `positionOf(questions, skip.after) <
positionOf(questions, skip.to)` holds or is `E0310` for each skip.
Nothing is new in the language, and no function is known by its name.
One proof reads at most 100,000 rounds this way (a list of 316 items
counted inside `all` over it; 20,000 before Y2a); past that, when the numbers are too far
apart for an `Int`, and inside a reading "for every position" (§7.43.5),
a loop is read as before, which may be `E0311`. A position outside 0 to
the count less one of a written-out list reads its last item, however it is
read (`at` requires a position inside).

*Lists built round by round (Y2a, 2026-12-19).* A loop read this way
may build a list: `seen := seen |> append(item)` inside `if not (seen
|> contains(item))` (a plain-Entia `distinct`), or a new list each
round with one item replaced (counting how often each key comes). After
each round, the list the round left gets a name of its own, as an
`Int` does: its count is a named number (a literal, when literals
decide it), and an item read at a position is named the first time it
is read there, from what the round made of the list. So the next round
reads names, not the whole history again; before Y2a a list that might
have been appended to doubled in size each round (12 keys took 26 s,
14 ran out of memory). Where literals decide a condition, only the side
it picks is read. With the same rule as above, `count(texts |>
select(lambda entry => entry.key) |> distinct()) = count(texts)` on a
constant of 150 keys is proved in under a second, and is `E0310` when
a key comes twice. A function that counts each key this way reads
about n²/2 rounds for n keys, so it stays inside the budget up to about
447 keys. Nothing is new in the language; the names are
definitions (`name = term`), which Lean re-checks as any other
(§7.48).

*A last number of a few values (L5, 2026-12-19).* Where values that are
not known decide whether a round appends (the keys of entries a function
is given, in a list it writes out), the count the round leaves is not a
literal but one of a few: after `[a, b]`, `1` where `a.key = b.key` and
`2` where not. A loop over such a list, `for each other in 1 to
count(counted)`, is still read round by round when its last number is
made only of literals, `if`s between them and `+` (through the names
above): up to the greatest number it can be, each round past the least
read only where the last number reaches it, as if the round were inside
`if other <= count(counted)`. So `countBy` on `[a, b, c]` of entries
whose keys must differ is proved to count each key once (before L5 only
two entries were; ten take about 0.3 s), and `[a, b, a]` is `E0310`. The
rounds up to the greatest count are counted against the budget.

7.42.6.2 **Rules on constants are checked by running them (N6,
2026-12-19).** Niklas, 2026-12-17, approved making rules on big constants
fast (a questionnaire's definition with hundreds of questions), with
"run the rules instead of proving them" and "prove once per build". A
constant has no parameters, so its value is fully known when the program
is built, and it is already run to work it out (§7.42.6). That same run
checks its rules: wherever the constant's own expression makes a value,
calls a function with `requires`, reads `at`, `remainder` or `toInt`, or
views a value as a refinement (§7.23.3), the rule that a proof would
prove there (§7.19.3) is worked out on the value the run has. These are
exactly the places and rules the proofs read in a function's body, met in
the order the run meets them, and only where the run gets to (a branch
not taken checks nothing, as a proof under its condition proves
nothing). The first rule that is false ends the run and is `E0310` at its
place, worded as a proof would word it, without an example (a constant
has no inputs):

```
/// Translation.broken.constant.entia (with `keysOnce` of §7.42.6.1)
constant Translation.broken := Translation {
    texts := [Entry {
        key := "title"
        text := "AUDIT"
    }, Entry {
        key := "title"
        text := "Again"
    }]
}
```

```
error[E0310] the invariant `keysOnce` of `Translation` does not hold here
```

A run that fails otherwise (an `Int` that overflows) is `E0296`, as
before. Where a constant uses another, a rule of the other that is false
is reported once, at the other. Nothing of a constant's own expression
is then proved by the solver, so how big a constant is no longer meets
the budget of §7.42.6.1: the run counts 1,000 keys inside `all` over them
in a moment. The run that checks has a budget of its own, the same on
every machine (a billion steps of the compiled code, about a second): a
rule whose loops would run far longer (over every `Int`) is not run to
the end; that constant's expression is proved as written instead, as
any function's body (§7.19, §7.42.6.1), and then worked out without the
checks. The functions a constant calls,
and its lambdas, are still proved for all their inputs (their bodies'
rules, `ensures`, loop invariants), once; the rest of the program is
proved once, after the constants are worked out, with their values. A
rule on a constant that is read inside a function, together with values
the function does not know, is proved as before (§7.42.6.1).
A rule broken inside a lambda of the constant or inside a function it
calls stops the run there; those are proved for all their inputs, and
that proof reports it (`E0310` with its example). Nothing is new in the
language. The run is the code that `entia run` runs, with a test at each
of those places; the values of constants already came from it, so it was
already trusted by every proof that reads a constant.

7.42.6.3 **`--certify` runs the constants again in Lean (N6b,
2026-12-19).** No solver proved the rules on a constant, so with
`--certify` (§7.48) Lean has no proof to re-check; it runs the constant
again instead. Every constant whose run above checked its rules and ended
with a value is run a second time by the Lean reference evaluator: the
same definitions that `entia-ref` runs and that the theorems of `proofs/`
are about (`Entia.Core.Eval`, the meaning of §12.8), with the same tests
at the same places (`Entia.Core.ConstantRules`). It must end with the same
value the compiled run gave (a value the run form cannot write as a
literal, an entity, is not compared: only its rules are checked);
otherwise the program is rejected with `E0314 not-rechecked` at the
constant's name, saying what Lean found (a rule that does not hold,
another value, a failure, or no answer at all):

```
error[E0314] the run of `Translation.audit` checked its rules, but Lean's reference run of it does not agree: the invariant `keysOnce` of `Translation` does not hold
```

Lean that stops before it has answered (a crash, an exit code other than
0) fails the whole command with exit code 2, as for proofs (§7.48.1).
Calls nest as deep in Lean as in the compiled run (§12.8: a test at a
place is no call of its own), and Lean's threads get a large stack (512
MiB, only reserved) so that its interpreter reaches that depth.

Nothing a program says changes. The reference is built into the tool as
its own source files, which import nothing outside the Lean release
(§7.48.3), so it needs no build of `proofs/`; `#eval` runs them in Lean's
interpreter, one constant after the other. The first time, `lean`
compiles those files into its own form (`.olean`, about eight seconds)
and the tool keeps them in its cache folder (§7.48.5); every later run
loads them in a fraction of a second. Where they cannot be compiled or
kept, the files are read again each time, which takes those eight
seconds. The interpreter is about a hundred
times slower than the compiled run: 500 keys counted inside `all` take 3
seconds, 1,000 keys 10 seconds, and 3,400 keys, 94% of the compiled run's
budget (§7.42.6.2), 2 minutes. That budget bounds every constant's run,
so a constant takes at most about two to three minutes in Lean. A
constant whose run was too long to check its rules is not run again: its
expression was proved as written, and Lean re-checks that proof as any
other (§7.48.1), but its value is still the compiled run's (§7.48.4).

7.42.7 **In the standard library.** `Int.zero` (`0`), `Decimal.zero`
(`0`) and the shape `Addable` are files of the standard library written
in Entia; a program has the constants as if its own files declared them
(§7.41.1). Nothing about them is built into the compiler.

7.42.8 **Not yet.** Private constants; constants of a type with type
parameters (`List<Int>.empty`); constants on a type of a type parameter's
shape other than the one it limits.

7.42.9 **Every constant of a type (decided 2026-12-18, N7).** Niklas,
2026-12-18: a list of all the constants of a type (every questionnaire,
every language) needs no new language feature, "it could be a generic
intrinsic function". The standard library has

```
/// constantsOf.function.entia
intrinsic function constantsOf<Item: Type>(): List<Item> {
}
```

imported as `function constantsOf()`. It gives every constant that
**belongs to** the type (§7.42.1) and **is** of that type: for

```
/// Language.english.constant.entia
constant Language.english := Language {
    code := "en"
}

/// Language.swedish.constant.entia
constant Language.swedish := Language {
    code := "sv"
}

/// Language.all.constant.entia
constant Language.all: List<Language> := constantsOf()
```

`Language.all` is `[Language.english, Language.swedish]`; a constant of
`Language` of another type (`Language.all` itself, a `constant
Language.fallback := "en"`) is not in it. The constants are taken from the
whole program and every library it has, the standard library included
(`constantsOf()` for `Int` has `Int.zero`), whichever folder declares them
and with no import entry for them (§7.42.4): a constant is in the list by
being declared. They are in the order of their names (`Language.english`
before `Language.swedish`); the cases of an enumeration come in the order
they are written, and only they (§7.53.4). A type with no constants gives the empty list
(`List<String>`: `[]`).

- **The type comes from the place** the list goes, as the type of
  `FileDb.all()` does (§7.26): a typed `let` or `var`, a constant with
  its type written, a `return`, an argument whose parameter has a type,
  a field. Its type parameter is in no parameter (§7.22.2 asks that of a
  function of a program, not of this one). Where nothing says the type
  (`let languages := constantsOf()`, an argument of a generic function),
  it is `E0249 type-not-known` at the name, saying to write the type. A
  place that is no `List` is `E0226`, and so is a `List` of a type that
  takes types, which never has constants (`List<List<Int>>`,
  `List<Option<Int>>`, §7.42.1). An argument is `E0230`.
  In a generic function, a `List<Item>` of its type parameter is `E0900`,
  construct `constants of a type parameter`: which constants a use gives
  is not known in the check for every type (§7.22.3).
- **What it is:** the list of the constants written out, `[Language.english,
  Language.swedish]`, checked as if the program had written it there. So
  it is run (§12.8) and proved as that list: the proofs know each
  constant's value (§7.42.6), and with it how many there are and each
  item (a rule `at(choice)` with `choice` from 0 to 2 holds for three
  languages, `at(3)` is `E0310`).
- **Cycles:** a constant of the type that reads the list, itself or
  through functions and other constants, uses itself: `E0248`, at the
  first in the cycle (§7.42.2).

This is **compiler magic**, and is flagged as such (Niklas's rule of
2026-12-11): the compiler fills in the list for each type, which no
function written in Entia can do. It is provisional, a candidate for the
intrinsic review. Nothing new reaches the run form, Core or the code
generator. **[Lean: nothing new reaches Core: a list literal of calls of
constants.]**

7.43 **`ensures`: what a function promises of its result (decided
2026-12-13, Y1).** Niklas, 2026-12-13: "lets do ensures then", over the
proofs knowing `any` by its name; "making the prover better ... always
wins over complicating the language". A function may state what is true
of its result. It is proved once, against the body, and holds wherever
the function is called. Nothing of it runs.

```
function first<Item: Type>(items: List<Item>, test: function(Item): Bool): Item {
    requires {
        found: items |> any(test)
    }

    ensures {
        passes: test(result)
    }

    for each item in items {
        if test(item) {
            return item
        }
    }
    // Never reached: `found` says that some item passes, so the loop returned it.
    return items |> at(0)
}
```

7.43.1 **The block.** `ensures { name: expression }` is a member of a
function or an operator, written as `requires` is (§7.19.2): one named
**promise** per line. A function has at most one `ensures` block; it
comes after the `requires` block, if there is one, and before the
statements (`E0100` otherwise; an intrinsic has none, and a command has
none: `E0100`). A blank line follows it (§8.2). `ensures` is a reserved
word (§2.4). Names are unique within the block (`E0216`).

7.43.2 **The expressions.** Each has type `Bool` (`E0226`) and reads the
parameters and `result`, the value the function returns, with the type
after the `:` of the header. `result` is a name only in `ensures`
(`E0240` elsewhere); a function with an `ensures` block has no parameter
named `result` (`E0221`, at the parameter). A promise does not read the
lets of the body. It may call functions, the parameters that take a
function included; what a call there `requires` is proved from the
function's own `requires`. A function does not call itself in its
`ensures`, and the calls in `ensures` count for the cycles of §7.17.4
and §7.20.5 (`E0248`).

7.43.3 **Proved against the body.** Each promise gives one obligation,
at its name: it holds of what the body returns, on every path, for all
parameters that are valid and keep `requires`. One that can be false is
`E0310` (kind `ensures` in `rule`, §10.1), with an example where the
proofs have one; one that is not proved is `E0311`. A promise about a
`var` that a loop assigns needs an invariant of that loop (§7.19.7).

7.43.4 **Relied on at a call.** Where a function with promises is
called, and the arguments keep its `requires`, its promises hold of the
call's result: they are facts for everything proved after. This is in
addition to the body being read (§7.19.3): where the body tells less
(after a loop that assigns a `var`, or in a call of a function to
itself, §7.19.6), the promises are what is known. A call whose
`requires` is not proved is an error of its own; nothing is then known
from its promises. In a call to itself a function relies on its own
promises: that is sound because the function ends (§7.19.6).

7.43.5 **What the proofs read exactly (Y1).** Two readings of §7.19.7
and §7.40.4 are exact since Y1; they are general, and know no function
by its name.

- *The items of a list.* Of a list of which only the count is known (a
  parameter, an answer of a store), the item at a position is a value of
  its own for each position, the same each time it is read, and valid
  for the positions from 0 to the count less one. A list that `append` gave has
  the appended item after the items of the list before, which keep
  their positions; so a loop invariant can say what every item of a
  list the loop builds holds (`kept |> all(keep)`, §7.43.6).
  A list a loop assigns is, after the loop and at the start of a round,
  a list about which only its invariants are known (§7.19.7).
- *Lists inside items of lists (Y4).* A list that is a part of an item
  of such a list (`question.options` of an item of `questions`) is read
  the same way: its count and each of its items are values of their own
  for each position of the item it is in and each position of its own,
  the same each time they are read. So what an invariant says of every
  item's list holds of the list of the item at a position:
  `value Answers { picked: List<Int>; questions: List<Question>;
  invariants { pickAnOption: picked |> allPaired(questions, lambda key,
  question => question.options |> any(lambda option => option = key)) } }`
  proves `found` of `question.options |> first(lambda option => option =
  wanted)` where `question` and `wanted` are the items at position 0. This
  holds at any depth (the values of a cell of a row of a sheet), and
  such a list is one argument for §7.43.5's same call: the list of the
  item at one position is the same list each time it is read. A loop
  that searches (below) and returns such a list, or a list made from it,
  returns the list of the round that finds (`return question.options`
  where `question.key = wanted`). With
  `--certify`, Lean is also given each existential about such lists at
  the outer positions the formula reads (§7.48).
- *A loop that searches.* A `for each name in first to last` loop whose
  body assigns no `var` declared before the loop does the same in a
  round whatever the rounds before did. It is read as: the loop returns
  exactly when there is a number from `first` to `last` for which the
  body returns, and it returns what the body returns for the least such
  number; after the loop, the body returned for no number from `first`
  to `last`. Where the body needs a value about which nothing is known,
  the loop is read as in §7.19.7.
- *The same call (Y3).* Functions are total and have no effects, so a
  function called with the same arguments gives the same result. Where
  a proof reads two calls of one function on the same arguments (a
  parameter's invariant and the body, or two places in one body, under
  an `if` too), each call's body is read as before, and in addition the
  two results are one: values part by part, lists with as many items
  and, where their items are known by position, the same item at every
  position. That matters where the body tells little of its result (a
  list or a value a loop builds, §7.19.7): with
  `value Pair { left, right: List<Int>; invariants { sameItems: left |>
  allPaired(kept(right), lambda a, b => a = b) } }`, a function that
  reads `kept(pair.right) |> at(0)` where `count(pair.left) >= 1` is
  proved, though `kept` builds its list with `append` in a loop. Calls
  read inside a reading "for every position" are not compared (a fact
  there would be one fact for every position). A list inside an item of
  a list is compared item by item too (Y4), so a list in a result is the
  same list at every depth. Calls whose bodies the proofs read exactly need
  nothing more, and at most 64 calls are compared in one proof, so the
  proofs stay fast. Arguments count as the same where the proofs read
  them as the same terms (the same parameter, field or `let`).
  Where the earlier call was read under no condition (outside every
  `if` branch and every round of a loop the proofs read round by round,
  §7.46.9), what its reading says holds wherever the proof goes on: a
  later call on the same arguments is then that call's result itself,
  and its body is not read again. Reading it again would only name a
  second copy of what the first reading knows (the rounds of each loop,
  the lists it builds, §7.46.7), said to be the first by the facts above,
  and every proof about the two, Z3's and Lean's (§7.48), would have to
  go through them. So an invariant `answersPickAnOption: answers |>
  allPaired(askedQuestions(definition, answers), ...)` and a function
  body that reads `askedQuestions(answers.definition, answers.answers)`
  share one reading of `askedQuestions`; what the proofs accept is the
  same either way.

So `any` (§7.41), written in Entia as a loop that returns `true` at the
first item that passes, means to the proofs "there is a position from 0
to the count less one whose item passes", and `all` "there is none whose item
does not". That is why `first` above is proved: `found` says there is
such a position, so the loop returns, and the last line is not reached
(its `at(0)` is proved from the same fact). The proofs are Z3's, with
quantifiers; one that Z3 does not finish is `E0311`.

7.43.6 **In the standard library.** `first(items, test)` as above,
imported as `function first(List, function)`. A caller proves `found`
by testing `any` with the same test first, or by its own `requires`:

```
if lines |> any(lambda line => line.price > 4) {
    let line := lines |> first(lambda line => line.price > 4)
}
```

`where` promises `notLonger: count(result) <= count(items)` and `select`
promises `sameCount: count(result) = count(items)`, each proved from its
loop over the items as it is read exactly (§7.46.7, no loop invariant is
needed since L8); so `lines |> select(lambda line => line.price) |>
min()` is proved for a list with an item.
Since Y2a `where` also promises `allKept: result |> all(keep)`, proved
the same way: every item it keeps passes the test, for a list nobody knows:

```entia
function positive(numbers: List<Int>): List<Int> {
    ensures {
        allPositive: result |> all(lambda n => n > 0)
    }

    return numbers |> where(lambda n => n > 0)
}
```

is proved, and the same promise with `n > 1` is `E0311`.

7.43.7 **Run form, Lean.** `ensures` is not in the run form (§11.3) and
nothing is evaluated for it. **[Lean: nothing to state; that the proofs
are sound is the open obligation of §7.19.4, which now covers the
readings of §7.43.5. The same call adds no axiom of its own: that a
function gives one result for its arguments is what its run form, a
function in Lean, already is; every formula that uses it is re-proved
by Lean with `--certify` (§7.48).]**

7.43.8 **Not yet.** Promises on actions, constructors and commands;
`ensures` on an intrinsic; a promise of `select` about each item of
its result (`where` promises `allKept` since Y2a); `orderBy` promises
nothing yet; a body may not end without a
`return`, so a place that is never reached still returns something
(`first`). A counterexample shows the count of a list, not its items.
7.44 **Invariants of an aggregate that read data (V1).** An invariant
of an aggregate may read the aggregate's fields, alone or together with
tests of its own states. It is proved, when the program is checked, to
hold for every aggregate the program can make; nothing is checked when
the program runs (CONTEXT "Invariants proved for all inputs",
docs/VERIFICATION.md).

```
aggregate Account {
    identity key: String
    balance: Int
    pending: Int
    status: AccountStatus

    invariants {
        closedIsEmpty: status is Closed implies balance = 0
        frozenHasNothingPending: status is Frozen or Closed implies pending = 0
    }
}
```

7.44.1 **What may be written.** The expression is a `Bool` expression of
§7.17.3 in which a field of the aggregate is read by its name; it may
call functions and use everything a rule of a value may (§7.19.1). A
test of states may stand anywhere in it (§7.7): a test `d is S` of one
of the aggregate's own dimensions is one `Bool` for the expression per
dimension and state, and a
test over an owned list (`lines |> all(lambda line => line.status is
Picked) or total > 0`) reads the entities' states. An invariant with no
data in it is an invariant over states as before (§7.8), and the two
kinds share one `invariants` block and one set of names (`E0200`). Not
yet (`E0900`): a field of a state (§7.44.5). An invariant of an entity may read data since V2a (§7.45).

7.44.2 **The guarantee.** In an accepted program, every invariant of an
aggregate holds for the aggregate every constructor makes and for the
aggregate every change action leaves. So it holds for every aggregate a
command works with, except one a store has just given, which is checked
at that call (§7.37.1).

7.44.3 **What is proved.** One obligation per invariant, per constructor
and per change action; a deleting action has none.

- *A constructor:* for all arguments, **if** every rule of its
  `requires` holds (§7.25.1, D2), **then** the invariant holds for the
  aggregate made: every field is the parameter or the value it is set
  from, every dimension is in the start state named. A constructor that
  leaves the identity out (§7.34.2) is proved for every identity.
- *A change action:* for all aggregates and all arguments, **if** every
  invariant of the aggregate holds before the action (those that read
  data and those over its own states) **and** the action does not fail
  (every `requires` rule holds, every dimension it moves is in one of
  the move's source states), **then** the invariant holds after it.

As in §7.19.3 the parameters are valid values of their types (a
parameter of a refinement keeps its rules), and numbers are the integers
themselves: an action in which an `Int` would leave its range fails with
`Overflow` and changes nothing (§12.3), so it leaves no aggregate to
prove anything of. The action is read as §12.3 runs it: every value is
worked out on the aggregate before the step, an `if` on data or on the
aggregate's states picks its branch, and every assignment and move is
made at once.

Each obligation is about one action on its own: what is known before the
action is that the invariants hold and (V1b) that the aggregate's own
states are one of the combinations the model checker found reachable
(§7.11): a change action is never asked about a combination of states no
aggregate can be in. What the model checker knows is the states, not the
data, so an invariant that is true of every aggregate the program can
reach but does not follow from the invariants and the reachable states
is not proved; state the missing fact as one more invariant
(docs/VERIFICATION.md, V4).

```entia
invariants {
    lateCounts: stage is Late implies count > 0
}
// `prime` moves flag Down to Up and sets count := 0. Only `advance`
// (which requires flag is Up) moves stage to Late, so no reachable
// Ticket is Late with flag Down: lateCounts is proved after `prime`.
```

The obligations are part of the run form (§11.3, `steps`), written in
its own expressions, so that the Lean reference states them again from
the actions and compares (§7.44.7).

7.44.4 **Diagnostics.** An obligation that can be false is `E0310
rule-broken`, at the name of the constructor or the action (after the
dot, in its file), naming the invariant and the aggregate; for an
action, with a run that gets there when one is found, or as `E0311`
with the invariants that rule the example out (§7.47). `found` has
values that make it false: the fields the aggregate has before the
action, its states as `dimension is State`, and the arguments (for a
constructor the arguments alone); `rule` is `{ "kind": "invariant",
"name", "of": <aggregate> }`. An obligation that is neither proved nor
shown false is `E0311 cannot-prove`, at the same place. Either rejects
the program: there is no check at run time instead.

```
error[E0310] the invariant `closedIsEmpty` of `Account` does not hold after `Account.close` when balance = 1, pending = 0, status is Frozen
```

7.44.5 **Limits of this milestone.**

- A constructor of an entity has the members of an aggregate's since
  X1b (`requires`, `let`s, any expression for a field, `if`; §7.45.4,
  §7.54.1, §7.57).
- What a change of an owned list leaves in the field is said since V2b,
  at any depth since 2026-12-23 (§7.45.9). `append` on a list of values
  is the list with one more item at its end; `remove` is the list
  without its first item equal to the value, or the same list when it
  has none. So an invariant that reads the list (`count(tags) <= 3`) is
  proved after either. What a move puts in the fields of a state is not
  followed; no invariant reads those (`E0900`, below).
- A field of a state is `E0900` (V2b). Data in an invariant of an entity is §7.45.

7.44.6 **What a store gives.** An aggregate that comes from a store is
checked against these invariants as against the others (§7.37.1): the
proofs are about what the program makes, not about what the store held.

7.44.7 **Trusted and proved.** Trusted as in §7.19.4: the translation of
an obligation into solver formulas and the solver's answer. The Lean
reference (`proofs/Entia/Core/Verify.lean`) makes the obligation of every
constructor and every change action again from the run form
(`createStep`, `actionStep`); with `--audit` the Lean executor compares
them with the ones the compiler proved and refuses a run form in which
one differs (exit code 3), and it evaluates every such invariant on every
aggregate a run makes. Proved (`Entia/Core/VerifyCreate.lean`,
`create_sound`): when the obligation of a constructor is valid and its
rules hold and its values are worked out (`Entia.Run.prepareCreate`), the
invariants hold for the aggregate `Entia.Run.create` makes, for any
evaluator that gives what `Entia.Run.eval` gives wherever that succeeds
(one on ideal integers does). The same is proved for a change action as
`Entia.Run.execD` runs it (`Entia/Core/VerifyAction.lean`,
`action_sound`): when its obligation is valid, the invariants on data hold
before the action and those on states hold, every invariant holds for the
aggregate the action gives. What it takes from elsewhere is stated as
hypotheses: the aggregate is of the action's type, the action is one the
Lean audit accepts, every entity in the aggregate is there once (§7.14.10,
which the executor checks of every aggregate a run makes), the prover
does not see what states hold (§7.44.5), and it assumed of each parameter
what the values passed have.

7.44.8 **Budgets (V1c).** Every proof of the prover (§7.19.3, this
section) may take a fixed number of solver steps (Z3's resource limit,
5,000,000), the same on every machine, so a proof found once is found
again on any computer and in CI. A proof that is found but took more
than half of them is `W0310 fragile-proof` at the place its `E0310` would
be, with the same `rule`: a small change elsewhere, such as one more
invariant to assume, may make it `E0311`. Stating what the proof needs
as an invariant or a `requires` rule of its own makes each proof short.
A few procedures of Z3 (its nonlinear arithmetic) do not stop at the
step limit, so each check also has a backstop of 20 seconds (2026-12-14,
E8): a check that reaches it is not known, `E0311`, never a hang. The
backstop is far above what a proof within the step limit takes, so the
step limit stays what decides.

```
warning[W0310] the invariant `total` of `Order` is proved, but the proof took 3104711 of the 5000000 steps it may take, so a small change elsewhere may make it unprovable; state what it needs as an invariant or a `requires` rule of its own
```

7.45 **Invariants of an entity that read data (V2a, 2026-12-13).** An
invariant of an entity may read the entity's fields, alone or together
with tests of its own states, as an invariant of an aggregate may
(§7.44). It holds for every entity of every owned list of that entity
type, at any depth, in every aggregate the program can make; it is proved
when the program is checked, and nothing is checked when the program runs.

```entia
entity OrderLine {
    identity lineId: String
    quantity: Int
    price: Int

    status: LineStatus

    invariants {
        positiveQuantity: quantity > 0
        shippedIsPriced: status is Shipped implies price > 0
    }
}

constructor OrderLine.create(lineId: Identity<OrderLine>, quantity: Int, price: Int) {
    requires {
        positive: quantity > 0
        notNegative: price >= 0
    }

    return OrderLine {
        lineId := lineId
        quantity := quantity
        price := price
        status: Open
    }
}
```

7.45.1 **What may be written.** As §7.44.1, with the entity's fields and
its own dimensions in place of the aggregate's. It cannot read the
aggregate that owns it or its sibling entities. Since V2b it may read the
data of the entities of its own owned lists through list functions
(`parcels |> all(lambda parcel => parcel.weight >= 1)`, §7.45.8). An
invariant with no data in it is an invariant over states as before
(§7.14.8).

7.45.2 **The guarantee.** In an accepted program, every invariant of an
entity holds for the entity every constructor makes and for every entity
of every owned list of that entity type after every change action. So it
holds of every entity a command works with, except inside one a store has
just given, which is checked at that call (§7.45.6).

7.45.3 **What is proved.** One obligation per invariant:

- *Per constructor of the entity:* for all arguments, **if** every rule of
  its `requires` holds (§7.45.4), **then** the invariant holds for the
  entity made: every field is the parameter it is set from, every
  dimension is in the start state named.
- *Per change action* (since 2026-12-23 one step for the whole action,
  PLAN step 4): for all aggregates and all arguments, **if** the action's
  rules hold, the aggregate's invariants hold, every entity of every owned
  list at any depth (a list of the aggregate, then the lists of its
  entities) keeps the invariants of its entity type before the action
  **and** the action does not fail, **then** every entity of every such
  list keeps them on the aggregate the action gives back. The step is the
  aggregate's own step (§7.44.3): it reads the whole action as a function
  from the aggregate before it to the aggregate after it (§7.45.9), so an
  invariant is proved over what every member made, whichever entity it
  reached (by identity, `lines[line].parcels[parcel].weight := weight`,
  or by a `for each` at any depth), and a value may read an outer loop's
  entity (`parcel.weight := parcel.weight + line.quantity`). In
  `for each` a move is a filter, so an entity in none of its sources
  keeps its state. A list the action does not change is not proved again.

An entity that no member changes keeps its invariants, and so does every
entity `append` adds: only a constructor makes one. `remove` takes one
away.

The obligations are part of the run form (§11.3): the constructors of such
an entity and their steps in `entityRules`, and in each step of a change
action (`ProofStep`) `entityHolds` and `entityGoals`: per invariant of an
entity type and per path of owned lists to it that the action changes,
the invariant for every entity there, before the step (assumed) and after
it (proved). The prover reads one as `ListAll` over the list and the
lists below it down the path.

7.45.4 **Rules of a constructor of an entity.** A constructor of an entity
may have `requires`, rules on its parameters (§7.25.1), and since X1b
`let`s and values worked out (§7.54.1). A command reads them when it runs
the constructor (§7.54.4). A rule that is false on every run that reaches
the call is a build error at the constructor's name in the command
(§7.16.4): `E0310`, with `rule` `{ "kind": "requires", "name", "of":
"OrderLine.create" }`. (Until 2026-12-23 the older commands of literals
had the rules proved for the literals given, `E0311` when an argument was
not a plain literal; that kind is gone, §7.16.)

```
error[E0310] the rule `positive` of `OrderLine.create` is false on every run that reaches this call: `OrderLine.create` always fails here
```

7.45.5 **Diagnostics and limits.** As §7.44.4, at the name of the
constructor or the action, naming the invariant and the entity; `found`
shows the aggregate's fields and states, the arguments, and the entity
before the action by the names of the lists to it (`lines.quantity = 0`,
`lines.parcels.weight = 0`, `lines.status is Open`); an owned list is not
shown. Of an entity around it (the line of a parcel) what the invariant
after the action depends on is shown too (`lines.weight = -1`). Of more than
six values, those it depends on come first, then the entity's. The values
are those of one entity that breaks the invariant.

```
error[E0310] the invariant `positiveQuantity` of `OrderLine` does not hold after `Order.changeQuantity` when quantity = 0, status is Open, lines.quantity = 1, lines.price = 1, lines.status is Open
```

7.45.6 **What a store gives.** An entity inside an aggregate that comes
from a store is checked against these invariants after those over its
states (§7.37.1).

7.45.7 **Trusted and proved.** As §7.44.7: the Lean reference makes every
step again from the run form (`Entia.Verify.createStep` for constructors,
`Entia.Verify.actionStep` with its `entityHolds` and `entityGoals` for
change actions) and with `--audit` refuses a run form in which one
differs; it also evaluates these invariants on every entity of every
aggregate a run makes. That a valid step means every entity at any depth
keeps its invariants after the action as the Lean executor runs it is
stated as `Entia.Verify.entity_rules_sound`
(`Entia/Core/VerifyEntityRules.lean`), when they held before for the
entities of the aggregate and of the arguments. It is proved, from the
same hypotheses as `action_sound` (§7.44.7). That the rules of a
constructor hold for the literals a command gives is trusted to the
prover, as a function's `requires` at a call is (§7.19.4).

7.45.8 **Reading the entities of a list (V2b, 2026-12-13).** An
invariant of an aggregate or an entity may read the data of the entities
of its owned lists with the list functions of the standard library
(§7.41), as any function reads a list: `.field` on an entity reads its
field, and a generic function whose type parameter is given an entity
type works on a list of entities, and since X1b a function may name the
entity in its parameters (§7.55). Nothing new is written:

```entia
aggregate Order {
    identity key: String
    lines: List<OrderLine>

    status: OrderStatus

    invariants {
        smallLines: lines |> all(lambda line => line.quantity < 100)
        fewLines: count(lines) <= 10
        shippedIsPriced: status is Shipped implies lines |> all(lambda line => line.price > 0)
    }
}
```

The proofs know every item of a list of entities: each is an entity of
its type with its fields and states, and keeps the invariants of its
type (§7.45.2), which the proofs read like the rules of a refinement
(Y1, §7.43.5). So `heavy: parcels |> all(lambda parcel => parcel.weight
>= 1)` on `OrderLine` follows from `weighed: weight >= 1` on `Parcel`.

7.45.9 **What a change of an owned list leaves.** In the step of a change
action (§7.44.3), every change of an owned list of the aggregate sets the
field's slot to the list after it, as `Entia.Run.execS` makes it:

- `lines.append(line)`: the list before with `line` at its end.
- `lines[line].drop()`: the list before without the entity whose
  identity is `line`; when no entity has it, the action fails (`ok` is
  false).
- `lines[line].quantity := quantity`, `lines[line].status: Open to
  Shipped` (what a move fills is not followed, as below): that entity with the field
  set or in the target state; the move is a requirement, so `ok` is
  false when the entity is in none of its sources.
- `for each line in lines { ... }`: every entity of the list before, with
  what the members make of it: a set field (a value, one worked out for
  the entity, §7.12.13, or the field's list with a parameter appended), a
  move where the entity is in a source (a filter; what it fills is in
  the new state's fields, which no invariant reads, §7.44.5), `append` to
  one of the entity's own lists, a `for each` over one of them (the same
  at any depth, a value there may read every outer loop's entity), and
  `if` on the states of the aggregate and of the entity, on data worked
  out for the entity, and on tests over its own lists or the aggregate's.
- A change by identity at any depth (`lines[line].parcels[parcel]...`):
  each entity on the way is found in its list before the step and changed
  where it is; when one is missing, the action fails. At the end of the
  way: a set field, a move (`ok` false when the entity is in none of its
  sources), `append` to one of its lists or `remove` from one, or `drop`
  of an entity of one.
- `remove(value)` from a list of values, of the aggregate or of an entity
  at any depth: the list before without its first item equal to `value`,
  the same list when it has none.

A change by identity of an entity of the loop entity's own list inside a
`for each` (`line.parcels[parcel].weight := 1`) cannot be written yet
(`E0100`), nor can `drop` or `remove` of an owned entity there (`E0235`,
PLAN pull request 1b). The run form says these with expressions only steps use
(§11.3): `EntityState`, `EntityWith`, `EntityMove`, `ListFind` (the
position from 0 of the first item equal to a key, or whose given field
is, -1 when none; also in the
values of a drop's rules, §7.25.2),
`ListUpdate`, `ListRemoveAt`, `ListMap`, `ListAll` and `Choose`. The Lean reference
makes the step again and proves that it says what the executor does
(`sim_R` in `Entia/Core/VerifyAction.lean`, part of `action_sound`): the
proof of a data invariant of an aggregate holds for owned lists as for
its own fields, with nothing more trusted than in §7.44.7.

7.46 **Sums and counts in the proofs (V3, 2026-12-13).** Niklas,
2026-12-13: go for V3, and "making the prover better ... always wins over
complicating the language". Nothing new is written: `sum` and `count` of
the standard library (§7.41) stay plain Entia, and the proofs read the
loop in them exactly, as they read any loop of its kind. So an invariant,
a `requires` or an `ensures` that adds up or counts the items of a list
is proved through every change of the list, with no hint.

```entia
aggregate Order {
    identity key: String
    units: Int
    worth: Int
    lines: List<OrderLine>

    invariants {
        unitsMatch: units = lines |> sum(lambda line => line.quantity)
        worthMatch: worth = lines |> sum(lambda line => line.price * line.quantity)
    }
}

action Order.reprice(price: Int) {
    for each line in lines {
        line.price := price
    }
    worth := price * units
}
```

`reprice` is proved: after it, the sum of `price * line.quantity` is
`price` times the sum of the quantities, which is `units`.

7.46.1 **A loop that adds.** A `for each name in first to last` loop
whose body changes the `var`s declared before it only by adding to them
(`total := total + e` or `total - e`, also inside an `if`, so `found :=
found + 1` in `if test(item) { }`), where no `e` and no condition reads
one of them, and
that does not `return`, is read exactly (in addition to §7.19.7): after
the loop each such `var` is what it was plus the sum, over the numbers
from `first` to `last`, of what one round adds; when `first > last` that
sum is 0. It is general and knows no function by its name; it reads `Int`
and `Decimal` `var`s. Where a round needs a value about which nothing is
known, the loop is read as in §7.19.7. Inside another reading "for every
position" (§7.43.5) it is read the same way, for each position (§7.46.6).

7.46.2 **What the proofs know of a sum.** A sum is worked out over what
one round adds, as a term in the round's number, by the facts of
`proofs/Entia/Core/Sums.lean`, each proved there once:

- what does not depend on the number comes out of the sum, and a sum of
  sums is split (`sumRange_add`, `sumRange_mul`, `sumRange_neg`): so a
  common factor such as `price` above;
- an `if` on the number `k` alone keeps round `k` (`sumRange_point`); a
  test `number < k` and the like narrows the range (`sumRange_atMost`,
  `sumRange_atLeast`); a term that reads only the number plus 1 is the
  sum over the range moved by one (`sumRange_shift`);
- what is left is written with a function `P` for it, whose steps are
  that term (`P(t) - P(t - 1)`, stated at the numbers used; such a `P`
  always exists: `prefix_step`, and the sum is `P(last) - P(first - 1)`:
  `sumRange_steps`); one sum over the same term is the same `P`
  wherever it is read;
- a count is between 0 and the number of rounds (`sumRange_indicator`).

The items of a list are read as in §7.43.5 and §7.45.9, so what a change
of an owned list leaves comes out as these facts: `append` adds the new
item's term, a change by identity takes the old item's term away and
adds the new one's, `drop` takes the removed item's term away, and `for
each` gives the sum of the changed items. **[Lean: the facts above are
proved for every commutative ring (the integers, and the numbers the
proofs read decimals as), the count bound for the integers, and
`Entia.Run.iterate_adds` proves that the executor's loop leaves the sum
in an `Int` `var` (a `Decimal` one is read the same way; its statement
waits for the Lean decimals to be numbers, not digits); that the prover
writes these facts is trusted, §7.19.4.]**

7.46.3 **What is proved with them.** Everything of §7.44 and §7.45 that
reads a sum or a count of an owned list, and every `requires` and
`ensures` of a function. `units = lines |> sum(...)` with `units := units
+ line.quantity` after `lines.append(line)`; `lines |> count(lambda line
=> line.quantity > 10) <= 3` after a change by identity that sets a
quantity of at most 10; `boxes |> sum(lambda box => box.weight) <= 100`
after a `drop`, since every box keeps `positive: weight > 0`.

7.46.4 **Examples.** An obligation about a sum that can be false is
`E0310`, with an example, only when the example's sums are those of a
real list: the proofs ask once more, for an example in which every number
a sum is taken to is between -4 and 4 (then, when there is none, between
-16 and 16) and every function `P` is the sum of its steps from there
(§7.46.2), so that the sums in it are the real ones. When there is none,
the obligation is `E0311`. A list in an example is shown
by its count (§7.43.8).

```
error[E0310] the invariant `unitsMatch` of `Order` does not hold after `Order.addLine` when units = 0, count(lines) = 6, line.quantity = 0, line.price = 1
```

7.46.5 **Not yet.** (A change of an entity that works a value out of the
entity's own data, `line.price := line.price * factor`, is §7.12.13 since
E8, 2026-12-14; the worked example of docs/VERIFICATION.md §3.3 is
proved with no hint.) The
list functions with a lambda in an action's `requires` (`E0249` there);
sums of `var`s of other types (`Money` with its own `+`); sums inside
a sum that is not at least
0 because its terms are (only counts are bounded). The hints of
docs/VERIFICATION.md §4 (`fact`, `lemma`, `using`) are not built: no case
needs one yet.

7.46.6 **Counts inside rules "for every item" (2026-12-19).** Niklas,
2026-12-19, on "each key once" for lists nobody knows when the program is
built: "yes i want that too ... it is important that it is fast!". Nothing
new is written. A count (or a sum) inside `all`, `any` or another reading
"for every position" of §7.43.5 is read exactly, as §7.46.1 reads it
anywhere else: it is a sum that depends on the outer position too. So a
rule that says every item comes once is proved for a list a function is
given, a list a function builds, and an aggregate's list through its
actions:

```entia
aggregate Tags {
    identity code: String
    tags: List<String>

    invariants {
        once: tags |> all(lambda tag => tags |> count(lambda other => other = tag) = 1)
    }
}

action Tags.add(tag: String) {
    requires {
        fresh: not (tags |> contains(tag))
    }

    tags := tags |> append(tag)
}
```

`Tags.add` is proved: an old tag is counted once as before (the new one
is another), and the new tag once (no old one is it). Without `fresh`:

```
error[E0310] the invariant `once` of `Tags` does not hold after `Tags.add` when count(tags) = 1, tag = "text 0"; this run gets there: `let tags := Tags.create("text 0")`, `tags.add("text 0")`, `tags.add("text 0")`
```

A function that keeps each item once, written in Entia, promises it with
an invariant of its loop:

```entia
function distinct(items: List<String>): List<String> {
    ensures {
        once: result |> all(lambda x => result |> count(lambda y => y = x) = 1)
    }

    var kept: List<String> := []
    for each position in 0 to count(items) - 1 {
        invariants {
            once: kept |> all(lambda x => kept |> count(lambda y => y = x) = 1)
        }

        let item := items |> at(position)
        if not (kept |> contains(item)) {
            kept := kept |> append(item)
        }
    }
    return kept
}
```

How the proofs read it (`crates/entia_prove/src/sums.rs`), each fact
proved in `proofs/Entia/Core/Sums.lean`:

- The function `P` of a sum (§7.46.2) takes the outer positions its term
  reads before its own number, `P(x, t)`, and its steps are stated for
  every `x`: such a `P` exists, one prefix sum for each `x`
  (`prefix_step_every`). The same term read for another position is the
  same `P`.
- A term that reads whether the round is the last one (the item an
  `append` put at the end) is the sum of the rounds before it plus the
  last round on its own (`sumRange_last`): so the count after an `append`
  is the count before it plus the new item.
- A range whose end is one of two (a list an `if` may have appended to)
  is a sum of its own for each, with the term as that `if` decides it.
- A count that reads no outer position is, up to any number of its
  range, what it was before the range unless some round up to there
  counts (`steps_stay`): so a count of items equal to one that no item is
  is 0.

Rules read this way are proved in about a tenth of a second (release
build): the `Tags` program above 0.1 s, `distinct` 0.12 s, the same as
or quicker than the `E0311` they gave before. With `--certify` Lean
re-checks them (§7.48.1), from the assertions the solver needed: 1 s and
4 s.

A count of 0s and 1s is at least 1 when a round of its range counts
(`steps_point`, Y2c): `items |> all(lambda x => items |> count(lambda y
=> y = x) >= 1)` is proved ("every item at least once", case
`functions/counts-at-least-once-proved`). The fact is stated for every
outer position and every round, and the solver uses it only for a count
the formula reads and a round whose item it already names, so it makes
no new counts. **[Lean: `Entia.Sums.steps_point`.]** `countBy` over a
list nobody knows is §7.46.7.

Not yet: a count that reads an outer position is not known to be 0 when
nothing counts (only the sum of its steps is known). That a first round
that counts exists is stated only where a rule's counterexample names a
position (§7.46.8): stated for every outer position, the solver would
make a new count for every round it finds, without end.

7.46.7 **Lists a loop appends to (Y2c, 2026-12-20).** Niklas,
2026-12-19: "countBy over input lists and 'every item at least once'
still can't be proved". Nothing new is written. A loop with no
invariants of its own whose rounds only append to one list declared
before it, at most one item a round, where neither the item nor whether
it is appended reads that list, is read exactly (as a loop that only
adds is, §7.46.1):

```entia
function positives(items: List<Int>): List<Int> {
    ensures {
        allPositive: result |> all(lambda item => item >= 1)
        notLonger: count(result) <= count(items)
    }

    var kept: List<Int> := []
    for each position in 0 to count(items) - 1 {
        let item := items |> at(position)
        if item >= 1 {
            kept := kept |> append(item)
        }
    }
    return kept
}
```

After the loop the list has, after the items it had, one item for each
round that appends: at least none and at most one for each round (one
for every round when each appends). The proofs name two functions:
`rank(j)`, the round that appended the item at place `j` of them (places
from 0, as positions), and `place(p)`, the place of the item round `p`
appended; they state that the rounds that append and the places 0 to
that count less one are one to one, and that the
item at place `j` is what round `rank(j)` appends. They do not state in
which order (no proof has needed it), so two calls on the same
arguments are taken to give one result (§7.43.5). A loop with
invariants of its own keeps what they say and is read as before.
**[Lean: `Entia.Sums.picked_ranks` proves that such `rank` and `place`
exist for every condition, `place` being the count of the rounds that
append before a round; that the prover writes these facts is trusted,
§7.19.4.]**

`countBy` (§7.41.5) is written so: its loop appends, for each item that
is the first with its key, that key and the count of the items with it;
an item is the first when the count of the items before it with its key
is 0 (a loop that adds, §7.46.1). So the `Tags` invariant of §7.46.6
written with `countBy`, `tags |> countBy(lambda tag => tag) |>
all(lambda counted => counted.count = 1)`, is proved through `Tags.add`
(requires that the tag is new) in 0.1 s (release build), and is
`E0311` without that requirement (case
`standard/count-by-unknown-list-broken`). A sum over the rounds before
a round leaves out an item appended at the end when the round is at
most the old count: the proofs drop such a term when the range's end is
known from the guards (`x - 1 < n + 1` when `x <= n + 1`).

With `--certify` Lean re-checks these proofs (§7.48) with one more set
of hints, tried first for them: for the place the goal names, the round
`rank` gives, the places the other appended lists give that round, a
case for each value the formula compares that round with, and the facts
"for every round" at that round, each with its conditions proved by
`grind` on its own (about 15 s for `Tags.add`).

That every item's key is among the keys `countBy` gives is §7.46.8.

7.46.8 **The first round that counts (Y2d, 2026-12-20).** Niklas,
2026-12-20, on what Y2c left: "why does the proof still fail?", then
"Yes queue". Nothing new is written. This is proved, for a list a
function is given:

```entia
function covered(items: List<String>): Bool {
    ensures {
        every: result
    }

    let counted := items |> countBy(lambda item => item)
    return items |> all(lambda item => counted |> any(lambda c => c.key = item))
}
```

An item need not be the first with its key; the first one is, and it
gave the key (§7.46.7). The proofs name it: for a count of 0s and 1s
that reads one outer position (here the items before an item that have
its key, for every item), `first(x)` is, when the count at `x` is at
least 1, a round of its range that counts and before which the count is
0. That is stated only for the positions a counterexample of the goal
names (the item of a rule "for every item" the goal would break), as a
condition of that rule there: it holds for every position, so the goal
means what it did. Stated there only, the solver names one first round
for each such position, not one for every round it names in turn (which
would never end, §7.46.6). **[Lean: `Entia.Sums.first_rounds` proves
that such a `first` exists for every count of 0s and 1s; that the prover
writes the fact is trusted, §7.19.4.]**

A proof is first looked for without these facts, with a tenth of the
budget (§7.44.8), and with them only when that finds none: so a proof
that does not need them is not given more to read, and Lean re-checks it
as before. `covered` is proved in 0.3 s (release build) and re-checked
by Lean in about 7 s. A rule that is false stays so (`E0311` for
"every key at least twice", case `functions/first-rounds-unproved`); a
rule that cannot be proved takes that tenth of the budget longer (about
0.3 s).

Not yet: `countBy` read inside the rule itself (`tags |> all(lambda tag
=> tags |> countBy(lambda t => t) |> any(lambda c => c.key = tag))`, an
aggregate's invariant): a loop inside a reading "for every position" is
not read exactly (§7.46.7 reads one outside it), so that rule is still
`E0311`.

7.46.9 **A command's loop and a function's loop (Y5, 2026-12-20).**
From the questionnaire app (step 3): a command asks the questions a
form's `askedWhen` picks, given the answers so far, and builds a value
whose invariants pair the answers with the questions a function picks the
same way. Niklas picked "prove today's code": nothing new is written, the
app is unchanged. This is proved:

```entia
value Filled {
    form: Form
    answers: List<Answer>

    invariants {
        followQuestions: answers
            |> allPaired(askedQuestions(form, answers), lambda answer, question =>
                answer.question = question.key)
    }
}

command fill(form: Form) {
    uses {
        Console
    }

    var answers: List<Answer> := []
    for each position in 0 to count(form.questions) - 1 {
        let question := form.questions |> at(position)
        if question.askedWhen(answers) {
            let option := ask(question)
            answers := answers |> append(Answer {
                question := question.key
                option := option
            })
        }
    }
    let filled := Filled {
        form := form
        answers := answers
    }
}
```

where `askedQuestions(form, answers)` loops over the same questions,
appends a question when its `askedWhen` holds of the answers to the
questions before it (`earlier`), and keys are once in a form (§7.46.6).
What the proofs read (mechanics):

- **The list before the round.** A loop with no invariants whose test
  reads the list it appends to (§7.46.7 read only tests that do not) is
  read the same way, with one more function: `before(p)`, the number of
  items in the list before round `p` (the items it starts with at the
  first round, one more after each round that appends, the count after
  the last round). The item a
  round appends is at `before(p) + 1`, and the list the test reads in
  round `p` is the first `before(p)` items. A list appended in every
  round as the "earlier answers" are has its first items kept the same
  way. That a list of at least one item has its last item at a round of
  the range is stated too.
- **Answers per round.** A command called in a round (`ask(question)`)
  gives one answer per round, kept by its `ensures` (§7.52), so a list
  of answers appended in some rounds is read as one.
- **Same rounds, same list.** Where two such loops run over the same
  rounds, with the same test of the same items before them (here
  `askedWhen` of the answers so far, and of the answers to the earlier
  questions, which the proofs show are the same list), a lemma is proved
  first: they append in the same rounds, the same number of items, and
  their `rank`s (§7.46.7) agree. For two lists that start empty and
  append the same item in each round, a second lemma says they hold the
  same items before every round (lists that start with items are not
  compared: their first items may differ). Only then is it used, as a
  fact, by the rule. Each part of the lemma is proved on its own, with only the facts
  about the two loops; lemmas that need others are proved after those.
- **Two rounds that count.** A count of 0s and 1s with two different
  rounds that count is at least 2. Stated for the positions the goal
  names, like `first` (§7.46.8): keys once in a form then give that two
  questions at different positions have different keys. It is given only
  when the proof is not found with the first rounds alone, so proofs that
  need only those read what they did before.
- **Retries.** When the whole proof is not found, it is tried with only
  the facts of the loops the goal reads, then the goal's parts one by one
  (`and`, `if`), each within the budget. Lean re-checks each part. A
  whole proof that takes more than half the budget (`W0310`, §7.44.8) is
  also tried these ways, and replaced when they find one with room to
  spare.
- **Quick tries first (Y6, 2026-12-21).** Where some facts are about
  loops the goal does not read, the whole proof is first tried with a
  tenth of the budget (as a lemma is, §7.46.8), then with only the facts
  of the loops the goal reads, each with the whole budget; only when
  neither finds a proof with room to spare does the whole proof get the
  whole budget, and then the parts one by one, as above. A solver given
  every fact can spend its whole budget on facts the proof does not
  need: in the questionnaire app's `answer`, the rule that pairs the
  answers with `askedQuestions` used the whole budget (1.3-2 s) before
  the facts of its own loops alone proved it in 0.03 s. What is proved
  does not change: every way tried before is still tried, a proof with
  fewer facts is a proof with all of them, and Lean re-checks the script
  that was proved (§7.48). Only which of the proofs is found first, and
  so the script Lean reads, may differ. An example (`E0310`) is still
  looked for with every fact and the whole budget.

`fill` is proved in about 6 s (release build), the questionnaire app's
`answer` command in about 1 s since Y6 (3 s before); Lean re-checks it (§7.48.6). Asking every
question instead (no `askedWhen` test) stays `E0311`. **[Lean:
`Entia.Sums.picked_before`, `picked_same_rounds` and `steps_two_points`
prove that `before` exists, that two `rank`s of the same rounds agree,
and the two-point count; that the prover writes these facts is trusted,
§7.19.4.]**

7.47 **Is the example reachable? (V4, 2026-12-13).** Niklas, 2026-12-13:
"do v4". The proof of a change action (§7.44.3) is about one action: it
assumes the invariants before it and proves them after it. An example
that breaks such a proof starts from an aggregate that keeps every
invariant, but that no run of the program may ever make: the invariant
is then true of every aggregate the program makes, only not provable one
action at a time. Nothing new is written; the proofs say which it is.
This section is about the change actions of aggregates and, since V4b,
the invariants of the entities of their owned lists (§7.47.5); the
example of a constructor has no aggregate before it (it is the
constructor's arguments) and is shown as in §7.44.4.

7.47.1 **A run that gets there.** For the example of a change action the
proofs look for a run: a constructor, then at most three change actions,
then the action, each with arguments of its parameter types that keep
its `requires`, every invariant holding after each call until the last
one breaks the invariant of the example. Shortest first, every run of
one length is looked at in one formula that picks the constructor and
the action at each place, so a run of up to five calls is found when
there is one; numbers are first looked for from 0 to 100, so that a
command can write them with literals (a run that needs one below 0 says
so). An entity given to a call is one a constructor of
its entity makes: in the states that constructor starts in, with fields
set as its parameters set them (one parameter that sets two fields makes
them equal) and that keep its `requires`. A call in which a value is not
known exactly is not picked, so that every run shown is one: what the
steps do not follow (§7.44.5), an entity no constructor makes, entities
inside a list, an option or a value given to the call (nothing says a
constructor made them); then the runs looked at are only some of them
(§7.47.3). A run that makes up a text whose contents the proofs read
(such as its `length`) is not shown either. The example of a run shows
every field (but the identity, which the constructor's call shows) and
every state of the aggregate it gets to, and the action's arguments. The run is `E0310`; its message shows the
example of §7.44.4 and the calls as a command writes them, so that they
can be pasted into one:

```
error[E0310] the invariant `closedIsEmpty` of `Account` does not hold after `Account.close` when key = "text 0", balance = 1, pending = 0, status is Frozen; this run gets there: `let account := Account.open("text 0", 1, 0)`, `account.freeze()`, `account.close()`
```

A text the run makes up is `"text N"`; an entity is made by a call of
its constructor in a `let` of its own just before the call it is given
to (`let orderLine1 := OrderLine.create("text 0", 1, 0)`, then
`order.addLine(orderLine1)`), a call of the run as well (§7.16.2); an argument without
such a literal (an entity no constructor makes, a list, a value with
fields) is written by its name and its parts follow the call (`with
line.quantity = 1, ...`). In `--format json` the run is `calls`, a list
of `{ "action", "arguments", "text" }` (§10.1). **[Lean: the run is found
by reading the actions as the proofs read them, which is trusted
(§7.19.4); the conformance tests write every run a case shows as a
command, which must be accepted, and the Lean executor (`entia-ref
--audit`) must find that invariant broken after the run's last call and
nothing broken before it (`crates/entia_cli/tests/reach_rerun.rs`).]**

7.47.2 **What rules the example out.** When there is no such run, the
proofs look for invariants that do. They are of simple forms over the
aggregate's fields (those the invariant reads first) and states, each
alone or after `dimension is State implies`:

- an `Int` field compared with a number written in the aggregate's
  invariants or actions, 0 or 1, or with another `Int` field, by `>=`,
  `<=` or `=`;
- a `Bool` field or `not` it;
- `field is none` or `not (field is none)` for an option field (V4b);
- a term the aggregate's invariants write over its fields that reads a
  list or calls a function, and the count of each list field (V4b): an
  `Int` one (`count(lines)`, `lines |> sum(lambda line => line.price)`)
  compared with such a number or with an `Int` field, a `Bool` one
  (`lines |> all(lambda line => line.price > 0)`) or `not` it;
- what the solver found when it shows that no run of any length gets to
  the example (§7.47.4), where Entia can write it.

They keep every one of those that
every constructor makes true and every change action keeps when all of
them and the aggregate's invariants hold before it (the largest such
set: what a step can make false is dropped until nothing is). When the
action is proved with them, the ones its proof needs, and those their
own proofs need, are named in an `E0311` (those of the simple forms
alone when they do; `a = b` in place of `a >= b` or `a <= b` when both
are kept), with the example: no aggregate
that keeps its invariants can be like the example. Each is proved by
every constructor and action with the others and the aggregate's own
invariants, so once those are proved too (they may have errors of their
own), adding them to the aggregate's `invariants` makes the program
prove.

```entia
aggregate Account {
    identity key: String
    balance: Int
    status: AccountStatus

    invariants {
        closedIsEmpty: status is Closed implies balance = 0
    }
}

// `freeze` requires balance = 0 and moves Open to Frozen; `close` moves
// Frozen to Closed; `deposit` requires status is Open.
```

```
error[E0311] cannot prove that the invariant `closedIsEmpty` of `Account` holds after `Account.close`: it would not hold when balance = 1, status is Frozen, but no `Account` that keeps its invariants can be like that; with the invariant `status is Frozen implies balance = 0` among them this action is proved
```

In `--format json` they are `suggested`, as Entia writes them (§10.1).
The compiler never adds an invariant itself: every invariant a program
has is written in it.

7.47.3 **Neither.** With no run and no such invariants, the example can
still be false, and it is `E0310` as in §7.44.4, the message saying that
no run of up to five calls that keeps the invariants until its last call
gets there (or, when calls were left out as §7.47.1 says, a model was not
a run, or the solver gave no answer, that the proofs found none), so that if no aggregate can
be like the example, one more invariant should say why. `calls` is then
absent. When the solver shows that a run gets there but none of up to
fourteen calls does (§7.47.4), the message says so: a longer run gets
there; when that search was not complete (a call left out, a model that
is not a run, no answer), it says instead that the proofs found none of
up to fourteen calls to show. When it shows that no run of any length gets there, the
invariant holds of every aggregate the program makes and is only not
proved one action at a time: `E0311`, saying that no run gets there and
that one more invariant should say why. The words "no run" are never
written when a search was not complete.

7.47.4 **Runs of any length (V4b, 2026-12-14).** Niklas, 2026-12-14:
"ok lets do 2". When no run of up to five calls gets to the example of a
change action, the proofs ask Z3's solver for Horn clauses (Spacer)
about runs of every length at once. The aggregates a run can make are
the least set that holds every aggregate a constructor makes and every
aggregate a change action makes from one in it that keeps the
invariants; each call is read as §7.47.1 reads it, its arguments any
that keep its `requires`, an entity given to it one its constructor
makes. The question is whether an aggregate of that set that keeps the
invariants is like the example. Nothing new is written. The answer is
one of three:

- *Some run gets there.* The search of §7.47.1 goes on with runs of up
  to fourteen calls (a constructor and up to twelve actions before the
  action), shortest first, and the first it finds is shown as there;
  when none is shown, the message says that a longer run gets there, or,
  when that search was not complete, that the proofs found none to show
  (§7.47.3).
- *No run gets there.* The solver gives a set that holds every aggregate
  a run makes and none like the example. Its parts that Entia can write
  (comparisons of sums of `Int` fields times numbers, `Bool` fields,
  options set or not, texts that are the same, tests of states written
  `dimension is State implies`) are tried as helpers with those of
  §7.47.2, and checked the same way, so a helper of any of these forms
  is named, such as `spent + reserved <= limit`:

```
error[E0311] cannot prove that the invariant `within` of `Budget` holds after `Budget.spend`: it would not hold when spent = 0, reserved = 1, limit = 0, amount = 1, but no `Budget` that keeps its invariants can be like that; with the invariant `spent + reserved <= limit` among them this action is proved
```

- *No answer within its budget*, or the aggregate has a field the solver
  for Horn clauses does not read (a list, so also a sum or a count), or a
  call was left out as §7.47.1 says: nothing more is known, and §7.47.2
  and §7.47.3 apply as before.

The budget is a fixed resource limit, the same on every machine.
**[Lean: what the solver for Horn clauses answers is not trusted for
anything that is accepted: a run it says exists is only shown once the
search of §7.47.1 finds it, and is then re-run as §7.47.1 says; a set
it gives is only offered, as helpers are.]**

7.47.5 **Runs to an entity in a list (V4b, 2026-12-14).** The example of
a change action that does not keep an invariant of an entity of an owned
list of the aggregate itself (§7.45.3) is shown with a run as §7.47.1
says, of up to five calls of the aggregate's constructors and actions: the run's last call is the action, and after
it some entity of the list breaks the invariant, every invariant (of the
aggregate and of every entity of its lists) holding after each call
before it. The run is read with the steps of the aggregate's actions
(§7.45.9), which say exactly what each does to the list, so the entity
the run breaks is one the Lean executor has too. An entity the run gives
to a call is made by a call of its own constructor first, in a `let`, as
a command writes it (§7.16.2), and counts as a call of the run:

```
error[E0310] the invariant `positiveQuantity` of `OrderLine` does not hold after `Order.changeQuantity` for an entity of `Order`; this run gets there: `let order := Order.create("text 0")`, `let orderLine1 := OrderLine.create("text 0", 1, 1)`, `order.addLine(orderLine1)`, `order.changeQuantity("text 0", 0)`
```

The search stays small: what a call leaves is named once and read by that
name in the calls after it (2026-12-23), so its size grows with the number
of calls, not by a factor with each. Only the search does this: the
script of a proof is the one Lean re-checks (§7.48).

Without a run the message is as §7.47.3 says, about the entity. Not
yet: lists inside entities (`lines.parcels`), runs longer than five
calls to an entity, and helpers for invariants of entities.

7.48 **Proofs re-checked by Lean (V5, 2026-12-13).** Niklas, 2026-12-13:
"lets do that too". Every proof of §7.19 and §7.43 to §7.46 is the
solver's answer that a formula has no counterexample, and that answer is
trusted (§7.19.4). With `--certify` it is not: Lean proves each formula
again, and Lean's kernel checks the proof. A mistake in the solver can
then not let a program through. Nothing a program says changes, and
without `--certify` nothing changes either; it is meant for release
builds, where the extra time matters less.

7.48.1 **What `--certify` does.** `entia check --certify` and `entia build
--certify` check the program as without it; when it has no errors, every
obligation the solver proved is stated as a Lean theorem: for all values
of the formula's constants and functions, its assertions together give
`False`. Lean proves each with its own decision procedures (`grind`),
helped by facts that it proves itself in the same file: each closed
`exists` of the formula is given a name, each product of two terms its
signs, and an `exists` over a few whole numbers written in the formula
its cases. A last try starts the proof from only the assertions the
solver needed (an unsat core of the formula, made small; the theorem
still states them all, so this chooses where the proof starts and is not
trusted), with Lean's matching of `forall`s a few steps deeper. Such a
proof keeps the named `exists` those assertions read, with their bodies
and cases, and none of the others: a body no kept assertion reads is
only more for Lean to search (the questionnaire's `answer` command, whose
`answersPickAnOption` Lean gave up on with the bodies of the texts'
`exists` kept, and re-checks in seconds without them; 2026-12-21). A formula
with a count read for every position of an outer reading (§7.46.6) is
tried that way first. An item of a list inside an item of a list
(§7.43.5, Y4) is a function of two positions or more; a named `exists`
over the outer position is also given its body at each outer position
the formula reads outside every quantifier (eight at most). A formula
with such items is tried first from the solver's unsat core with
matching deeper still where it has such an `exists`, and with
implications split where it has none (Y4, 2026-12-19). When the formula multiplies two unknowns (it is not linear),
Lean is also given, for every two of its comparisons (each read as it is
and as its negation), that the
product of how far each holds is at least 0 (above 0 when both are
strict comparisons of fractions): `side > 2` gives
`(side - 3) * (side - 3) >= 0`, from which Lean's arithmetic finds
`side * side > 4`. Each such product is proved in the file from its two
comparisons, so none is trusted. A product or a comparison inside a
`forall` or an `exists` (a field of every entity a loop changes,
`part.size := part.size * n`) is read the same way: its fact is stated
for every position it reads, two comparisons each at positions of their
own (2026-12-23). Twelve at most are used, a comparison
and its negation counting as two, those that read what a product reads
first; a proof that needs a
product of three (`side * side * side > 8`) is not found (V5b,
2026-12-14). A theorem Lean does not prove within its budget (400,000
heartbeats, the same on every machine) is `E0314 not-rechecked` at the
place of the obligation, with the rule it is about; so is a formula that
cannot be stated (it uses something §7.48.2 does not read). Either makes
the program rejected:

```
error[E0314] the solver proved the invariant `light` of `Crate`, after `Crate.removeBox`, but Lean could not re-check that proof within its budget
```

A theorem counts as re-checked only when Lean reports no error in it and
says it rests on no axioms but Lean's own (`propext`, `Classical.choice`,
`Quot.sound`; `#print axioms` after each). Lean that stops before the end
of a file (a crash, a kill, an exit code other than 0, or 1 with errors)
fails the whole command with exit code 2, whatever it printed. The fix
for `E0314` is a simpler invariant or `requires`, as for `E0311`. What is
not a proof is not re-checked: examples (`E0310`) are re-run instead
(§7.19.4), and the runs and helper invariants of §7.47 are only shown.

7.48.2 **How a formula reads in Lean.** Word for word: an `Int` is an
`Int`; a `Bool` is a proposition; a `Real` (a `Decimal`) is a `Rat`, a
fraction, since every `Decimal` a program has is one, and a decimal
literal is the fraction it writes (`12.50` is `25 / 2`); a function of
the formula is a function of the theorem. `+`, `-`, `*`, comparisons,
`and`, `or`, `not`, `=>`, `ite`, `=`, `distinct`, `forall` and `exists`
are Lean's. `div` and `mod` are Lean's `/` and `%` on `Int` (both
Euclidean, as SMT-LIB's), except by 0, where SMT-LIB leaves them open: by
0 they are functions of the theorem of their own.

7.48.3 **Which Lean.** The theorems are written for Lean 4.24.0, the
release `proofs/lean-toolchain` pins. The tool runs `ENTIA_LEAN` when it
is set (a command, such as a path to `lean`); otherwise that release
through elan (`elan run leanprover/lean4:v4.24.0 lean`, which installs it
the first time); otherwise `lean`. It must be that release. Without one
the command stops with exit code 2 and says how to get it. The theorems
go to Lean on standard input, one file per processor, in parallel.

7.48.4 **What stays trusted.** With `--certify`: the translation of the
program into formulas (§7.19.4, `crates/entia_prove`), the reading of a
formula as a Lean theorem (§7.48.2, `statement` in
`crates/entia_prove/src/certify.rs`, with a test) and Lean's kernel. The
rules on a constant hold when two runs agree that they do (§7.42.6.3):
the compiled code with its tests, and the Lean reference evaluator, whose
definitions are reviewed as spec text and which Lean's interpreter runs
(not its kernel); trusted there are those definitions, the reading of the
run form into them (`Entia.RunForm`, `Entia.Certify.Constants`) and Lean's
interpreter, and no longer the compiled code alone. The value of a constant
whose run was too long to check its rules is still the compiled code's
alone (§7.42.6.2). The reference that runs them may be its compiled form,
kept in the cache folder (§7.48.5), which is trusted as the Lean release
is. The solver is no longer trusted. Every build lists what it takes on faith (§7.59). **[Lean: the theorems are Lean; no theorem
about them is needed. The conformance runs check that every proof the
suite's accepted programs have is re-checked (`scripts/check.sh
certify`); every constant of an accepted program in the suite whose
run checks its rules is run again by Lean in the same runs.]**

7.48.5 **What is kept between runs (2026-12-19).** `--certify` keeps two
things in a cache folder, to save time, and neither changes what is
re-checked: `ENTIA_CACHE` when it is set, otherwise `%LOCALAPPDATA%\entia`
on Windows, `~/Library/Caches/entia` on macOS and `$XDG_CACHE_HOME/entia`
or `~/.cache/entia` elsewhere. Without one (it cannot be created) nothing
is kept and everything is done as the first time.

- The Lean reference of §7.42.6.3, compiled (`lean-reference-<release>-<hash>`,
  the hash of its sources, so a new release or a changed reference is
  compiled again).
- For each obligation Lean proved with a tactic other than the first one
  of the list it tries (§7.48.1), which one proved it
  (`lean-tactics-<release>/<hash of the release, the tool's version, the
  budget, the file's preamble and the formula>`). The next time, that obligation is tried with that tactic
  first. Every try has a budget of its own, so the order of the tries does
  not change which obligations are proved; it only saves the tries that
  fail before the one that works, which are most of the time of a slow
  proof. The theorem is proved and checked by Lean every time, as without
  the folder: a tactic kept there that does not prove it (or a file that
  names none of the list) costs one try, and the obligation is then tried
  with the whole list as without it; so does a remembered try that cannot
  be stated or that stops Lean.

The tactic files carry no trust: nothing in them can make an obligation
re-checked. The compiled reference does: it is what runs the constants
again, so it is trusted as the Lean release is (it is Lean's own form of
the same files, §7.48.4), and a folder someone else may write to is no
more a place for it than for the release itself. A compiled reference
Lean cannot load (another build of the release, a damaged file) is not
used: the sources are read instead, and the compiled one is removed and
compiled again next time. Nothing in the folder is ever removed
otherwise; it can be deleted at any time, and the next run then works as
the first. Measured on the conformance suite (4 processors, release
build): a run with an empty folder took 5 minutes, and a run after it 2
minutes 14 seconds (11 minutes before the reference was kept compiled).

7.48.6 **The solver's instances as hints (Y5, 2026-12-20).** A formula
about items a loop picks (`rank`, §7.46.7, §7.46.9) is also tried a way
that starts from the solver's own proof. Its assertions are first taken
apart in Lean as the solver reads them (`and`, `not` of `or`, `=>` or
`forall` (which names a position), `exists`, `if` with `true`/`false`
branches), each step proved in the file. The formula's `forall`s are
named, and the solver proves it again with its proof kept. The values at
which that proof uses each `forall` are read from it (each step of the
proof once; it is not printed whole, which is too slow for large proofs).
Each becomes a step `have := <assertion> <values>` in Lean, after which
the `forall`s are set aside and `grind` (with implications split) does
the rest. The steps are only hints: each is the assertion applied to its
values, which Lean checks, so none is trusted. A value the solver named
itself, inside its proof, has no Lean name and is left out. With these
hints, Lean re-checks the small copy of the questionnaire's `fill`
(§7.46.9) in under half a minute.

7.48.7 **Tries in order, each once (2026-12-20).** A formula about
items a loop picks (`rank`) is tried first as in §7.48.6 and, if that
does not prove it, from the solver's unsat core with matching a few
steps deeper (§7.48.1), each in a pass of its own, before the rest of
the list in order: where such a formula also relates the lists of two
loops (a command's loop and a function's, §7.46.9) the core is what
proves it, and without it the formula went through every try of the
list first. A try that did not prove a formula in those first passes
is not run again when the list reaches it: with the same theorem and
the same budget Lean gives the same answer. Neither changes what is
re-checked; both only save tries that fail. With §7.43.5's same call
read once, the questionnaire app (local example, console included)
re-checks in 1 minute 9 seconds with an empty cache folder and 42
seconds with a full one (6 minutes 52 seconds before, 4 processors,
release build), and the 28 conformance cases with `"certify": true` in
5 minutes instead of 11 with an empty folder.

7.49 **Values with type parameters (decided 2026-12-15, X19).** Niklas,
2026-12-15, picked three steps toward `countBy`; this is the first. A
value can take type parameters as a function does (§7.22): each use
says what they stand for.

```entia
value Counted<Key: Value> {
    key: Key
    count: Int
}
```

`Counted<String>` is a value with the fields `key: String` and `count:
Int`; `List<Counted<String>>` is a list of them, and `Counted<Int>` is
another value.
Since L5 this `Counted` is a value of the standard library, the one
`countBy` gives (§7.41.5); a program's own value with type parameters
takes another name.

7.49.1 **Declaring them.** The type parameters stand between `<` and `>`
after the name of the value, each as `Name: Limit`, as for a function
(§7.22.1): the limit is always written (`E0100` without it), and a name
is declared once and is not the name of a type, a limit or a declaration
of the program (`E0200`). The limits are `Type` and `Value`. A value holds
only values, so `Entity` and `Aggregate` are `E0900`, construct
`type parameter limited to an entity`; a shape is `E0900`, construct
`type parameter of a value limited by a shape`; any other limit is `E0257`.
Each type parameter must be in the type of at least one field, so that a
value of it says what the type parameter stands for: otherwise `E0258`, at
the name. Only a value with fields has type parameters so far: on a
refinement, a choice or a combination they are `E0900`, construct `type
parameters on a refinement, a choice or a combination`, at the first one.
All of these are reported at the declaration, and a declaration with any
of them is not checked further.

7.49.2 **Checked for every type.** The fields and rules of the value are
checked once, with each type parameter known only by its limit, as the
body of a generic function is (§7.22.3): a field of a type parameter
limited to `Value` can be compared with `=` and `/=` in a rule, one
limited to `Type` cannot (`E0226`). What is wrong is reported there,
once, and nowhere else. The rules are proved where a value of each type
is made, as for any value (§7.19.1).

7.49.3 **A use.** Wherever a type is written, `Counted<String>` names the
value for those types; the types may themselves be any type a field can
have, `List<Int>`, `Option<Money>`, another `Counted<Int>`. `Counted`
without types, or with another number of them, is `E0209`. A type given
for a type parameter limited to `Value` must be compared with `=`, so a
type parameter limited to `Type` of a generic function is `E0226` there.
The import names the value as declared: `value Counted` (§1.5).

7.49.4 **Making one.** `Counted { key := "a"  count := 1 }` is a
`Counted<String>`: the field values say what each type parameter stands
for, as the arguments of a generic function do (§7.22.4), first a value
whose type is known without help, then a number, a text or a list read as
on its own. Two field values that give a type parameter two types are
`E0226`, at the later one; when nothing says what a type parameter stands
for (`Box { items := [] }`) it is `E0249`, at the name, unless the place
asks for one value made from it (`let box: Box<Int> := Box { items := [] }`).
A field whose type is another value with type parameters says them
too: in `value Outer<Item: Type> { inner: Box<Item> }`, `Outer { inner :=
box }` with a `Box<Int>` is an `Outer<Int>`. When a field that would say
what a type parameter stands for is missing, that is reported (`E0223`)
instead of `E0249`. The types may also be written, in an expression of a
function: `Counted<String> { key := "a"  count := 1 }`, `Pair<String,
List<Int>> { ... }`.
Then the field values are checked against those types as for any value.
A value made this way is an ordinary value: its fields are read, it is
copied with `with { }`, compared with `=` and given to functions as any
value is.

7.49.5 **In generic functions.** A type in a generic function may name a
value with the function's own type parameters: `function countOf<Key:
Value>(items: List<Key>): List<Counted<Key>>`. The body is checked for
every type with `Counted<Key>` a value whose field `key` is the type
parameter, and each use with the value for its own types
(`countOf<String>` returns a `List<Counted<String>>`, §7.22.5). A
proof of such a function is made with `String` for each type parameter
(§7.22.6), so a diagnostic of a proof about a value made inside it names
that value with `String` (`Counted<String>`), at the place in the
function.

7.49.6 **What is made.** For each list of types a program uses a value
with type parameters with, it has one value, named with them
(`Counted<String>`, `Counted<List<Int>>`), whose fields have those types,
as if it had been declared with that name in the same file. Those values
follow the value they are made from in the order of §7.17 (path order),
in the order first needed; the value with type parameters itself is not a
value of Core or of the run form. Core, the code generator, the proofs
and the reference executor see only those values. **[Lean: nothing new
reaches Core]** A program that makes more than 1000 values this way, or one for a
type with more than 32 types inside one another, is `E0900`, construct
`more than 1000 uses of a generic value`, at the value with type
parameters that would make another.

7.49.7 **Values that contain themselves.** §5.3 holds for values with
type parameters: one that contains a value made from itself directly,
whatever the types (`value Wrap<Item: Type> { inner: Wrap<Item> }`), is
`E0208` at its name; and so is a value that contains itself through a
value made for it (`value Tree { box: Box<Tree> }` with `value
Box<Item: Type> { item: Item }`). A value that holds itself with other
types than its own type parameters, in their order, would make ever
bigger types of itself (`value Grow<Item: Type> { inner:
Option<Grow<List<Item>>> }`): `E0900`, construct `value that holds
itself with other types`, at that use of its name, and nothing is made
from it.

7.50 **Functions kept in fields of values (decided 2026-12-19, L7).**
Niklas, 2026-12-19 (the questionnaire app): scoring is always a function
kept in the definition, and the rule for when a question is asked is a
lambda on the question. A field of a value may have a function type
(§7.39.1); it keeps a lambda or a function, and `value.field(args)` calls
what it keeps. The rest of this section is Claude's choices (mechanics):
nothing new for Core, the code generator or Lean, and no intrinsic.

```
/// OptionsQuestion.value.entia
value OptionsQuestion {
    key: DefinitionKey
    options: List<QuestionOption>
    askedWhen: function(List<QuestionAnswer>): Bool
}

/// in a constant
score := lambda answers => answers |> sum(lambda answer => answer.value)

/// in a function
if question.askedWhen(answers) {
    ...
}
```

7.50.1 **The field.** A field of a value (also one made from a value
with type parameters, §7.49) may have the type `function(Types): Type`,
written as for a parameter (§7.39.1). Its types are checked as there; a
function type inside it is `E0900`, construct `function type`. A field
of an aggregate, an entity, a state or a shape still may not (`E0900`,
construct `function type`, §7.39.1).

7.50.2 **What a field is given.** Where a value is made (`Name { }`) or
copied (`with { }`), a field that keeps a function is given one of:

- a lambda (§7.39.2), with as many names as the type has parameters
  (`E0230`, at `=>`); it reads the parameters and lets around it as
  §7.39.2 says, **as they are when the value is made**;
- the name of a function of the program, as §7.39.3 says for an
  argument (no type parameters, no `requires`, not of the standard
  library); like a call, it is a use of that function, imported as
  §1.5.4 says;
- a parameter of the function it is written in that takes a function
  (§7.39.1);
- an expression whose type is that function type: a field of another
  value that keeps one (`askedWhen := other.askedWhen`).

Anything else is `E0226` at it. A lambda that reads a value which keeps
a function itself is `E0900`, construct `kept function that reads a
value keeping a function`, at the lambda.

7.50.3 **Calling it.** `value.field(arguments)`, where `value.field` is a
field read (§7.17.3: of a name, a constant, a field, a call, ...), calls
the function that field keeps: an expression whose type is the function
type's result. It has as many arguments as the type has parameters
(`E0230`, at the `)`), each of its parameter's type (§7.17.5). A field of
another type before `(` is `E0226`, at the field's name. In a value's own
`invariants`, where its fields are named alone (§7.19.1), the call is
written `field(arguments)`. A field that keeps a function may also be
given, as it is, where a parameter takes a function of the same type
(§7.39.1): `lines |> select(rule.score)`.

7.50.4 **Only in values inside the program.** A function is kept only in
a field: a `let` or `var` whose value is a function type (or a list or
option of one) is `E0900`, construct `function kept in a let`, at the
value; a result, a list item and an argument other than one for a
parameter that takes a function never have a function type (`E0226`). A
value that keeps a function somewhere in it (in a field, a field of a
field, the items of a list field, a case of a choice) is compared as
§7.50.8 says, and so stands for a type parameter limited to `Value`
(`contains`, `Counted<...>`; §7.22.3, §7.49). It does not cross
the edge of the program: it is not a field of an aggregate or an entity,
nor a parameter of an action or a constructor (`E0900`, construct `value
keeping a function as ...`, at the type), and a command
takes only the parameters of §7.26.6. Data from outside (a command's
arguments, a store, `Console.ask`) so never holds a function: every
function a value keeps is one written in the program.

7.50.5 **In the run form.** There are no functions as values (§7.39.5).
Each function type that a field keeps, as the checker has it (with its
refinements), is a **choice** of the run form (§7.29.8), named by the
type as written (`function(List<QuestionAnswer>): Bool`), listed after
the program's own choices. Each function kept in such a field somewhere
in the program (a lambda of the run form, a function of the program, or
what a use of a generic function was given, §7.39.5) is one **case** of
it, in the order the checker meets them: a value of the run form, named
as that function is (`Step.twice.lambda1`, `double`), listed after the
shapes, whose fields are what the function reads of where it was
written (its captures, §7.39.5, by name and type). A field given a
function holds that case with the values its captures had (`Case
(choice, case, Record (...))`); a field given another field holds what
that one holds. For each such type the run form has one function, named
by the type, whose parameters are the type's parameters (`argument1`,
...) and then the value of the choice (`function`); its body is a `when`
(§7.29.5) with one block per case, which returns the call of that case's
function with the arguments and then the captures read from the case.
`value.field(args)` is a call of that function with the arguments and
then `value.field`; a field given where a parameter takes a function
gives that function, with the field's value as what its calls get after
their own arguments (§7.39.5). A type that no function is ever kept in
has no cases, so no value of it is ever made: its function's `when` has
no blocks, which the code generator compiles as a trap and the proofs
read as some value of the result. Core, the code generator, the proofs
and the reference executor see only choices, values and calls. `entia
run` writes a kept function as the choice it is:
`{"above.lambda2":{"limit":3}}`. **[Lean: nothing new reaches Core]**

7.50.6 **Proofs and ending.** The proofs read a call of a field as the
call of the function of §7.50.5. Where the function kept is known (on a
constant, §7.42.6, or a value made where the proof sees it), the call is
read through that function, exactly. Where it is not (a parameter, an
item of a list), the call gives some valid value of the field type's
result, with its refinements, and nothing else is known of it but that
the same function kept, called with the same arguments, gives the same
result, and each part of that result is its own (an argument that is a
list counts as the same where it is the same list, or a known list of the
same items) (so `checks |> where(lambda check => check.keep(n))` keeps its
promise that every item it gives passes `keep`): what a
proof of the engine knows does not depend on which functions the
program keeps elsewhere, so adding a questionnaire definition cannot
break it, and its size does not grow with them. This holds also before
any function is kept in a field: an engine may read and call the fields
of a value no definition has made yet, and its proofs know just as
little. A field type states what
every function kept in it promises (`next: function(Positive):
Positive`), and each function is proved to keep that promise where it is
written: the expression of a lambda is proved as the body of its
function, for every value of its names and of what it reads (§7.39.6). A
rule that needs more of an unknown kept function is `E0311`. Evaluation
still always ends (§7.17.6): a cycle of calls through the function of a
kept type (a kept function that may call, through others, a function
kept in a field of its own type, as `lambda other => other.go(other)` in
a field `go: function(Loop): Int` does) is `E0248`, at the function or
constant the kept function is written in.

7.50.7 **Not yet.** A function type inside a function type; a function in
a field of an aggregate, an entity, a shape or a state; a kept function
that reads a value keeping a function; chaining into a kept function
(`value |> rule.score()`); returning a function or keeping one in a
`let` or a list; comparing a parameter that takes a function (§7.50.8).

7.50.8 **Comparing kept functions (decided 2026-12-21, L9).** Niklas,
2026-12-21 (the questionnaire app, where the texts of a questionnaire
should name the definition they belong to, `texts.definition =
definition`, not its name as a string): two kept functions are equal
when they are **the same written function**. It is never "the same
results for every input", which cannot be checked: `sumOfValues =
total` is false even where both bodies are the same, and a lambda
written out twice is two functions. The rest is Claude's choices
(mechanics); nothing new for Core, the code generator or Lean, and no
intrinsic.

```entia
value QuestionnaireTexts {
    definition: QuestionnaireDefinition
    title: String
}

function textsOf(catalog: List<QuestionnaireTexts>, definition: QuestionnaireDefinition): List<QuestionnaireTexts> {
    return catalog |> where(lambda texts => texts.definition = definition)
}
```

- `=` and `/=` (§7.17.5) take two values that keep functions, as any
  two values of the same type: equal when every field is equal, where
  two fields that keep functions are equal when they keep the same
  function. So a value keeping a function is compared, is found by
  `contains`, and stands for a type parameter limited to `Value`.
- Two kept functions are the same function when they are the same
  function of the program (given by its name, §7.50.2), or the same
  lambda, written once, **and** what it read where it was written
  (§7.50.2) was equal then. `lambda answer => answer > limit` made by
  `above(3)` and by `above(5)` is one written lambda that keeps
  different limits, so they are not equal: they may give different
  results. Made by `above(3)` twice, they are equal. A lambda written
  in a generic function (§7.22) is one function for each type its
  type parameters stand for, as the run form has it (§7.39.5): with
  `box<Item: Value>(x: Item)` keeping `lambda answer => answer`,
  `box(1) = box(2)` is true and `box(1) = box("a")` is false. A field given
  another field (`askedWhen := other.askedWhen`) keeps the same
  function as that field.
- Two fields that keep functions of the same type may also be
  compared themselves: `rule.score = other.score`. One side may be the
  name of a function of the program, as it may be given to such a field
  (§7.50.2): `rule.score = double`. A lambda written as a side is
  `E0226`, at the lambda ("a lambda written here is a function of its
  own, so it is never equal to another"), and so is a parameter that
  takes a function (§7.39.1), which is not kept (§7.50.7).
- **In the run form** a kept function is a case of a choice with the
  values its function read (§7.50.5), so `=` there is the `=` of
  choices, unchanged: the same case, and equal values.
- **Proofs.** Where a kept function is known (a constant, a value made
  where the proof sees it), `=` reads it exactly. Where it is not (a
  parameter, an item of a list; §7.50.6), equal kept functions are one
  function, so they give the same result on the same arguments; and
  nothing else is known of them: neither that two unknown ones differ,
  nor that an unknown one differs from the functions written in the
  program (adding a definition cannot break a proof of the engine). A
  value is always equal to itself. An unknown kept function found equal
  to a written one (`question.score = double`) is not read through that
  function: a rule that needs what it gives is `E0311`.
- **Values with lists, in proofs.** This holds for every `=` on values
  with lists, kept functions or not: where the items of a list are not
  all known to the proof (a parameter's list, a list inside an item of a
  list, also in a reading "for every position"), the proof reads `=` on
  it the same way each time: a list is equal to itself, equal lists
  have as many items, two lists of no items are equal, two lists the
  proof tells apart only by which lists they are are equal when they are
  the same as a kept function's calls read them (§7.50.6: so equal
  values give their kept functions the same arguments), and a list of
  known items is equal to another or not as a function of their counts,
  items and which list the other is. That two lists are equal item by
  item (`allPaired`) is not read as their `=`. A run found through such a
  comparison, or through `=` on unknown kept functions, is not shown as
  `E0310`, since it may not be one (it may need a function the program
  does not keep). So a test read twice (`where` keeps the items its test
  gives true for, and its promise `allKept` reads that test again) is
  one answer, and `catalog |> where(lambda texts => texts.definition =
  definition)` keeps its promises.

7.51 **`repeat`: asking until an answer is valid (decided 2026-12-20, M1).**
A command often has to ask again until what a person types is valid. Decided
by Niklas, 2026-12-20, in the thread "Ask until valid in commands": a loop
without a bound is allowed in commands only, never in functions (functions
still always end, §7.17.6); its form is `repeat { }`, a loop with no
condition that only a `return` ends (rejected: a one-line `... until
condition`, which hides a loop; a `while` that writes the question twice;
`until condition { } else { }`; and words that leave the loop and carry on,
`leave` and `break`, which are parked); what a round must do is said by the
kind words of §7.32.1, never by the names of operations ("Console.ask is too
narrow"): **every round waits for something from outside**. The details
below are Claude's choices.

```entia
command askAge() {
    uses {
        Console
    }

    Console.write("Welcome.")
    repeat {
        let text := Console.ask("Your age?")
        if isInt(text) {
            let age := toInt(text)
            if not (age < 0 or age > 150) {
                Console.write("Thank you, {text} it is.")
                return
            }
        }
        Console.write("Please type a whole number from 0 to 150.")
    }
}
```

7.51.1 **The statement.** `repeat { block }` is a statement of the body of a
command (§7.26.4). `repeat` is a word only at the start of a
statement and before `{` (§2): elsewhere it is a name. The block is a block of
§7.17.2 in the command; its lets are in scope in it only. Running it runs the
block again and again, each round with the `var`s as the round before left
them, until a `return` ends the command, or the command fails (`EndOfInput`
when an ask finds no line, §7.26.5). Nothing else ends the rounds, so a
`repeat` is a statement that returns (§7.17.2): a statement after it in its
block is `E0100`, at that statement ("nothing can follow a `repeat`: only a
`return` ends its rounds"). The formatter lays it out as it lays out `for
each`.

7.51.2 **Every round waits.** A command that has a `repeat` is no longer
proved to end: it ends when a person (or later another outside source) gives
an answer that leads to a `return`. So that the only thing it can wait for is
the outside, **every path through the block** must call an `immediate`
operation that gives a value (§7.32.1; today `Console.ask`), or end the
command, before the block ends. Precisely, a block waits when one of its
statements waits, and a statement waits when it is

- a `let`, `var` or assignment whose whole expression is a call of an
  operation whose word is `immediate` and that has a result type;
- a call of a command (§7.52.3) that always waits before it ends: every
  run through its body, to its end or to a `return`, passes a statement
  that waits in this sense first; its own `return` does not count, since
  it ends only the called command (a command whose body is a `repeat` that
  asks before each `return` qualifies, one that may return before it asks
  does not; commands that call each other in a circle are `E0248`, so this
  is well defined);
- `return`, or another `repeat`;
- an `if` with an `else` whose blocks both wait, or a `when` whose blocks
  all wait.

A `for each` waits never (it may run no round), nor does a call of a `read`
operation (what it reads does not change while the command runs: §7.28.5),
an `atomic` one (it changes only the command's own pending changes), an
`immediate` one without a value, or a `defer`red one (§7.32.3). A `repeat`
whose block does not wait is `E0312 may-not-end`, at `repeat`. `repeat` in
the body of a function or an operator is `E0312` too, at `repeat`: a
function always ends.

7.51.3 **Proofs.** The proofs (§7.19.3) read the block once, for some
round: every slot the block assigns (a `var` it changes, an answer) holds
some valid value of its type, about which nothing else is known, and what
the block does not change is what it was before the loop. An obligation that
is not proved there is `E0311`. In a test, what holds on its path holds as
for any `if` (§7.27.4): `toInt(text)` inside `if isInt(text)` is proved for
every round.

7.51.4 **Running, the run form and Lean.** In the compiled module a
`repeat` is a loop that only a `return` or a failure leaves. The run form
(§11.3) has the statement `{ "repeat": { "body": [ ... ] } }`; the Lean
executor runs it as `Entia.Effects.cmdBlock` says (`repeatS`, `cmdRepeat`),
round after round, with 2^64 rounds as the bound of its recursion (a run
reads a line in every round, §7.51.2, so no run gets near it). Proved there,
without `sorry`: effect soundness with `repeat` (`run_effects`, through
`sound_repeat`: the rounds add only events of effects the `uses` block
names). `repeat` in a function's block is never evaluated (`evalBlock`
answers `stuck`, and the typing of §7.17 has no rule for it).

7.51.5 **Not yet.** Leaving a `repeat` and carrying on in the same command
(`break`, possibly with a value; parked by Niklas, 2026-12-20); a proof
in Lean that every round of an accepted `repeat` reads a line. Commands
used from other commands, which give a value and promise it with
`ensures`, are §7.52 (M2).

7.52 **Commands used from other commands (decided 2026-12-20, M2).**
Asking until an answer is valid is written once and used by many commands.
Decided by Niklas, 2026-12-20, in the thread "Ask until valid in commands":
a reusable asking step is a command that gives a value and promises what
holds of it, called from another command (`command askOption(question:
Question): String { uses { Console } ensures { ... } repeat { ... } }`,
called as `let text := askOption(question)`). The details below are
Claude's choices.

```entia
command askOption(question: Question): String {
    uses {
        Console
    }

    ensures {
        valid: isOptionNumber(result, question)
    }

    repeat {
        let text := Console.ask(question.text)
        if isOptionNumber(text, question) {
            return text
        }
        let options := question.options
        Console.write("Please type a number from 1 to {options}.")
    }
}

command survey() {
    uses {
        Console
    }

    greet("Ann")
    let often := Question { text := "How often (1-5)?", options := 5 }
    let first := askOption(often)
    let number := toInt(first)
    Console.write("You picked {number}.")
}
```

7.52.1 **Parameters of a called command.** A command that
another command calls may take a parameter of any type whose values can be
handed over: any type but an aggregate, an entity, a function, or a list or
`Option` of one of them (those are `E0900`, at the type). A parameter of a
type that an argument from outside cannot be read as (§7.26.4) is allowed
only when some command of the program calls the command; when none does it
is `E0900` as §7.26.4 says. Such a command is not run from outside: the
compiled module does not export it, and `entia run` of it is a usage error
(exit 2, "`askOption` takes `question`, which no argument from outside can
give; it runs when another command calls it"). A command whose parameters
can all be read runs from outside as before, and may be called too.

7.52.2 **Giving a value.** `command name(params): Type { ... }` gives a
value of `Type` (a type of §7.52.1): its body ends with `return value` (the
last statement, or a `repeat` or an `if` whose every path ends so; otherwise
`E0100`, "expected `return expression` at the end of a command that gives a
value"), and every `return` in it has a value of the type (`E0226`). A
command without `: Type` gives nothing and its `return` has no value, as in
§7.26.4. An `ensures` block may follow the `uses` block, written as a
function's (§7.43) with `result` the value given: each promise is an
obligation at every `return` (`E0311`, "cannot prove that the promise ... of
`askOption` holds of what the command returns"), proved as §7.19.3 and
§7.51.3 say. A command has no `requires`.

7.52.3 **Calling a command.** A command calls another one
in two places only: as a statement of its own (`greet("Ann")`), and as the
whole value of a `let`, a `var` or an assignment (`let first :=
askOption(often)`). Its arguments are checked as a function's (count
`E0230`, types `E0226`). Giving a `let` the call of a command that gives no
value is `E0226` ("the command `greet` gives no value; call it as a
statement of its own"), and calling a command that gives a value as a
statement of its own is `E0226` too, at the call ("the command `ask` gives
a value; name it: `let x := ask(...)`"): the value is never dropped. Anywhere else in an expression it is `E0247` ("`ask`
is a command, not a function: call it as a statement of its own, or as the
whole value of a `let`, a `var` or an assignment"); in a function or an
operator it is `E0277` ("functions are pure: call it from a command"). A
command without a `uses` block calls no command.

7.52.4 **Effects and circles.** The effects of a called command are its
`uses` block: the caller's `uses` block names each of them (`E0276`, at the
call), and a `uses` entry used only through a called command counts as
used (§7.26.3). A command that calls itself, directly or through others, is
`E0248`, at the call that closes the circle, for each command on it.

7.52.5 **Proofs.** After a call, the value given is some valid value of
its type about which the caller knows the callee's `ensures`, with the
arguments in place of the parameters, and nothing else. The callee's body
is proved once, for any valid arguments; its parameters are known valid
for their types (§7.23.5), as a function's are.

7.52.6 **Running, the run form and Lean.** A call runs the callee's body
with the argument values, then the caller goes on, with the value given in
the slot of its `let`, `var` or assignment. A failure in the callee fails
the caller, as a failure of an operation does (§7.26.6); the callee's
deferred calls (§7.32.3) wait with the caller's for the end of the whole
run, and run only when it ended well. In the compiled module a called
command is a function of the module; it is exported (§12.5) only when all
its parameters can be read from outside. The run form (§11.3) has the
statement `{ "command": { "slot": k, "command": "askOption", "args": [ ...
] } }` (no `slot` for a call as a statement), and a parameter that cannot be
read from outside has no `base`. The Lean executor runs it as
`Entia.Effects.cmdBlock` says (`Block.command`, `cmdAt`; `return` with a
value ends a command that gives one): the depth of nested calls is bounded
by the number of commands, which no run reaches since circles are `E0248`.
Proved there, without `sorry`: effect soundness with calls (`cmdAt_effects`:
a called command adds only events of effects its `uses` block names, hence
of the caller's; `run_effects`, for every program whose commands meet
`E0276` as §7.52.4 says, `WellUsed`).

7.52.7 **Not yet.** A command calling itself; calling commands from a
command without a `uses` block (one that creates aggregates or calls
actions, §7.16); `requires` on a command; a Lean proof of the `ensures`
promises (they are proved by the checker's prover, §7.19.3, as a
function's).

7.53 **Enumerations (decided 2026-12-20, N8).** Niklas, 2026-12-20, in the
thread "Design several declarations in one file": the questionnaire keeps
its keys (the ten AUDIT questions, the answer options) as one constant per
file, and a list of keys a program knows in full is "a refinement with a
closed amount of constants". He picked the word `enumeration` ("enumeration
it is"; not `enum`, which "doesn't sound like an Entia concept", and not
`choice`, which stays the docs' word for `is A or B`, §7.29), its own
concept in its own file, and that an enumeration always refines a base
("yes it has to refine something"): a choice whose cases carry nothing
(`value TooLow`) stays as it is. The rest of this section is Claude's
mechanics, told to Niklas on 2026-12-20 without objection.

```entia
/// AuditOption.enumeration.entia
enumeration AuditOption refines DefinitionKey {
    never := "never"
    monthly := "monthly"
    weekly := "weekly"
    daily := "daily"
}

/// somewhere else
let answer := AuditOption.weekly
let key: DefinitionKey := answer

when answer {
    is AuditOption.never {
        return 0
    }
    is AuditOption.monthly {
        return 1
    }
    is AuditOption.weekly {
        return 2
    }
    is AuditOption.daily {
        return 4
    }
}
```

7.53.1 **Declaring.** `enumeration Name refines Base { case := literal
... }`, one per file, in `Name.enumeration.entia` (§1.3.1; another name
is `E0213`). `enumeration` is a word with this meaning only at the start
of a file and as the concept of an import entry (§7.53.6); elsewhere it is
a name. The header is that of a refinement (§7.23.1): `refines` and one
base, which must be written (`enumeration Hint { ... }` is `E0100`,
expecting `refines`); `refines A and B` is `E0100` too. The base is
`Int`, `String`, or a refinement whose base is one of them, at any
depth (`DefinitionKey refines String`). A base that is a `List`, an
`Option`, a shape, an entity or an aggregate is `E0260
invalid-refinement`, as for a refinement; any other value (`Bool`,
`Decimal`, `Date`, `Instant`, a value with fields, a choice, a combination)
is reserved (`E0900`, construct `enumeration of T`, at the base). An
unknown base is `E0201`.

The body holds the **cases**, one per line, in the order they are written:
`name := literal`, a `lowerName` and a literal of the base's built-in type
(a text for `String`, a number for `Int`, `-` before a number included).
Any other member (a field, `invariants`) is `E0100`. It is `E0297
invalid-enumeration`:

- an enumeration without cases (at its name);
- two cases with the same value (at the second value, naming the first
  case).

A case named twice is `E0200`, at the second. A literal of another type
than the base's (`question1 := 1` with a `String` base) is `E0226`, at the
literal. A value that is not a literal (another constant, an operator, a
call) is reserved (`E0900`, construct `enumeration case that is not a
literal`, at the value). The base's own rules must hold of every case:
each case is a constant of the enumeration (§7.53.3), worked out and
checked as any constant (§7.42.6.2), so `empty := ""` of a base that
must not be empty is `E0310` at the case.

7.53.2 **An enumeration is a refinement.** `enumeration AuditOption refines
DefinitionKey { never := "never" daily := "daily" }` means exactly the
refinement

```entia
value AuditOption refines DefinitionKey {
    invariants {
        isCase: value = "never" or value = "daily"
    }
}
```

with one constant per case (§7.53.3). Its one rule is named **`isCase`**,
the name messages use. So everything of §7.23 holds of it, and nothing in
the proofs, Core, the run form or Lean is new:

- a value of the enumeration fits wherever its base fits, also inside a
  `List` or an `Option` (`key := AuditOption.never` in a field `key:
  DefinitionKey`);
- a value of the base where the enumeration is expected is an obligation of
  `isCase` (§7.23.3): proved when the program is built, `E0310` when it can
  be false (`the invariant isCase of AuditOption does not hold here when
  key = ""`), `E0311` when neither;
- two enumerations of one base, and an enumeration and another refinement
  of its base, are siblings (§7.23.3) and do not mix;
- in the proofs, a value of the enumeration is one of its cases (§7.23.5);
- when the program runs it is its base (§7.23.6): `entia run` writes
  `AuditOption.never` as `"never"`;
- text from outside is checked against it as against any refinement: a
  command's parameter (§7.26.6) whose argument is no case fails with
  `BrokenInvariant`, `"invariant": "isCase"`.

An enumeration declares no rules of its own beyond `isCase` (not yet,
§7.53.8).

7.53.3 **Cases are constants.** Each case is a constant that belongs to the
enumeration and is of it (§7.42): `AuditOption.never` is written and used
as any constant (§7.42.3), its value is its literal, and the proofs know
it exactly (§7.42.6). A constant file `AuditOption.never.constant.entia`
beside the case is `E0200`. Other constants may belong to an enumeration
(`constant AuditOption.first := AuditOption.never`, `constant
AuditOption.count := 4`); they are not cases.

7.53.4 **Every case: `constantsOf()`.** Where its place asks for a
`List` of an enumeration (§7.42.9), `constantsOf()` gives the enumeration's
cases, all of them and only them, **in the order they are written** (not by
name, so `question2` comes before `question10`); a constant of the
enumeration that is not a case is not in it.

7.53.5 **`when` on an enumeration.** `when` (§7.29.5) branches on a value of
an enumeration as on a choice. Each `is` names a case the way it is
written everywhere else, `is AuditOption.never` (decided by Niklas,
2026-12-21, over the short `is never`); every case must be named
(`E0284 missing-case` at `when`, listing the missing cases in the order
written), each once (`E0283 not-a-case` for a case named again, for a case
of another type and for an `is` without the enumeration's name, whose
message names the cases); there is no `else`. What §7.29.5 says of the
subject (a parameter, a `let` or a loop's name; a `var` or an expression
reserved), of the order of the blocks, and of a `when` that returns holds
here too. Inside a block the name keeps the enumeration's type. A `when`
on a choice with `is AuditOption.never`, or on an enumeration with `is
TooLow`, is `E0283`; one on any other refinement or type is `E0282
when-needs-a-choice`, whose message says it takes a choice or an
enumeration.

The checker writes the `when` as `if`s that compare the value with the
cases' values in the order the blocks are written, the last block as the
`else`: `if answer = "never" { ... } else if answer = "monthly" { ... }
else { ... }`. The last block runs when the value is none of the other
cases, which for a valid value (its rule `isCase`, §7.53.2) is exactly when
it is the last case; the proofs know that rule (§7.23.5), so they read the
same. Nothing new reaches the run form, Core or Lean. **[Lean: the `if`
chain is Core; `Entia.Core.Enumeration.when_picks_case` proves that, for
distinct case values and a value among them, the chain runs the block of
the case equal to it.]**

7.53.6 **Imports.** An enumeration of another folder or of a library is
imported as `enumeration AuditOption` (§1.5.1); the entry brings the type
and all its cases, which have no entries of their own (`constant
AuditOption.never` is `E0264 unknown-import`, naming `enumeration
AuditOption`). A file of the same folder needs nothing.

```entia
import questionnaire.audit {
    enumeration AuditOption
}
```

7.53.7 **Formatting.** `entia format` writes the header on one line and
one case per line, `name := literal`, in the order written; it does not
sort them.

7.53.8 **Not yet.** A case whose value is not a literal; a base whose
values are not `Int` or `String`; rules of an enumeration's own beyond
`isCase`, and fields; a test of one case as an expression (`if answer is
AuditOption.never`; `answer = AuditOption.never` works today). An
enumeration without a base is not planned (Niklas, 2026-12-20): a choice
of values without fields is written as in §7.29.

7.54 **Entities made in a command (2026-12-22, X1b).** Part
of PLAN X1b, expressions inside actions and commands. A command
makes an entity with a constructor of the entity, as it makes an aggregate
(§7.28.2), with expressions for the arguments. A constructor of an entity
may work values out, as an aggregate's does (§7.25.1).

```entia
constructor OrderLine.create(lineId: Identity<OrderLine>, quantity: Int) {
    requires {
        positive: quantity > 0
    }

    let doubled := quantity * 2
    return OrderLine {
        lineId := lineId
        quantity := doubled + 1
        status: Open
    }
}

command placeOrder(count: Int) {
    uses {
        FileDb
    }

    let first := OrderLine.create("L1", count)
    let second := OrderLine.create("L2", count + 1)
    let order := Order.create("A-1", [first, second], ["web"], none)
    FileDb.insert(order)
}
```

7.54.1 **The constructor of an entity** has the members of an aggregate's
(§7.25.1): `requires`, `let`s, and any expression after `:=` for a field
or a field of a start state. The values are checked, typed and proved as an
aggregate's. Before X1b a constructor of an entity set its fields from its
parameters only (`E0900`, constructs `expression in constructor` and
`data in entity constructor`); both are gone.

7.54.2 **Making an entity.** In the body of a command, `let x
:= Entity.name(args)` runs the constructor `name` of the entity: `Entity`
must be an entity of the program and `name` one of its constructors
(`E0228`, with a `fix`; a deletion is `E0243`). The arguments are
expressions, checked against the parameters as for a function call
(§7.17.5, `E0230`, `E0226`, refinement obligations of §7.23.3). The let's
type is the entity. As for an aggregate, the call is the whole value of a
`let`: elsewhere it is `E0900`, construct `constructor outside a let`; a
`var` is `E0900`, construct `a var of an entity`; in a function, which has
no entities (§7.17.1), it is `E0900`, construct `entities in a function`.

7.54.3 **Using it.** An expression whose type is an entity, or a list of
entities, is given as an argument for a parameter of its type (of a
constructor or an action of an aggregate, or of another entity's
constructor), held in a `let` or a `var` of its type (`var lines:
List<OrderLine> := [first]`, `lines := lines |> append(line)`), and its
fields are read (`x.field`; a dimension is not a field, `E0224`). It is
not a value: `=` and `/=` on it are `E0226` ("an entity is not compared,
compare its identity or fields"), and so is text made from it.

7.54.4 **Running** (§12.3). The constructor runs as an aggregate's does
(§7.25.1): every rule is read on the arguments; when one is false the
command fails `NotEnabled` with every broken rule in `broken`; then the
values are worked out in order, a failure there (`Overflow`) ending the
command; then the entity is made, each dimension in the start state the
constructor names. Then, when what a constructor makes holds entities (an
entity's owned lists, or an aggregate's, so an aggregate's constructor
too), every identity is checked unique in it for each entity type at every
depth (§7.14.1): the entities are visited depth first, the lists in field
order and each list in order, and the first whose identity an earlier
entity of its type has fails the command `DuplicateKey { key }` (§12.3,
step 4), before anything is stored. The same entity given twice is two
entities with one identity.

7.54.5 **Proofs.** Every constructor of an entity with invariants that
read data has its step (§7.45.3), now with its `let`s and values worked
out as an aggregate constructor's step (§7.44.3): the rules are known and
the invariants must hold of the entity it makes (`E0310` with the
arguments as the example, `E0311`). In the command, the entity a `let`
holds has the fields its constructor set from the arguments and the start
states it names (§7.16.4). The Lean audit makes every step
again from the run form (`Entia.Verify.createStep`, as for an aggregate).

7.54.6 **Every command** makes its entities this way (§7.16). The older
commands of literals made them when they were checked and could not use a
constructor that works values out (`E0900`); that kind is gone.

7.54.7 **Run form** (§11.3). The constructors of entities are the
program's constructors of entities, each as an aggregate's `creates`
(`lets`, `data`, `guards`; in the JSON those of entities with invariants
that read data are in `entityRules`, §7.45.3); `FnStmt::Make { slot,
entity, create, args }` is the statement. The run form carries the
constructors of entities as `entityCreates`, and the Lean reference runs
it (`Entia.Run.makeEntity`, §7.28.8).

7.54.8 **Not yet.** Making an entity in an action (`lines.append(...)`
takes an entity given as a parameter). (`if` inside constructors: §7.57.)

7.55 **Functions that read entities (2026-12-22, X1b).** Part of PLAN
X1b. A parameter of a function may be an entity, also inside any
nesting of `List` and `Option` (2026-12-23, §7.58.1): the function reads
it.

```entia
function lineTotal(line: OrderLine): Int {
    return line.price + line.quantity
}

aggregate Order {
    identity number: String
    lines: List<OrderLine>

    invariants {
        worthIt: lines |> all(lambda line => lineTotal(line) >= 2)
    }
}
```

7.55.1 **What it reads.** `line.field` reads a field of the entity (a
dimension is not a field, `E0224`). An entity is not a value: it is not
compared (`E0226`, §7.54.3). It may be the result of a function too
(2026-12-23, §7.58.1; `E0232` before). A parameter of an operator stays
`E0232`, and so do fields of values. The
file is named by the types as for any function:
`lineTotal.function.OrderLine.entia`.

7.55.2 **Where it is called.** Wherever an expression has an entity to give
it: in a lambda over an owned list in an invariant (§7.45.8); in an action,
on an entity it is given, both in its `requires` (`big: lineTotal(line) >=
7`, read when the action runs, a false one failing it `NotEnabled`) and in
the values it works out (`last := lineTotal(line)`, §7.12.11); and in a
command on an entity it made (§7.54) or a list read from an
aggregate (`orderTotal(order.lines)`).

7.55.3 **Proofs.** The entity a function is given keeps its type's
invariants, as every entity of an owned list does (§7.45.8); nothing else
is known of it. So `lineTotal(line) >= 2` is proved from `quantity >= 1`
and `price >= quantity`, and is `E0310` without the first.

7.55.4 **Not yet.** `Entity` and `Aggregate` as limits of type
parameters (§7.22.1). (An aggregate as a parameter: §7.58.)

7.56 **Conditions on data inside `for each` (2026-12-22, X1b).** Inside
`for each`, an `if` may test data (§7.14.6): its condition is an
expression of `Bool` (`E0226`) that reads what a value of the loop reads
(§7.12.13), the loop's entity included. Under it go values
(`line.field := expression`, `line.field := parameter`), moves of the
loop's entity (`slot.status: Open to Empty`) and edits of its list fields
(`slot.notes.append(n)`), and `if`s of either kind (2026-12-22, X1b-3), and nested `for each`
(2026-12-22, X1b). In a `for each` nested at any depth an `if` may test
the data of its entity and of the entities of the loops around it the
same way (`if parcel.weight > limit`), and a nested `for each` may sit
under it. A condition may test states and data both (`slot.status is
Open and slot.count < 3`, 2026-12-22, §7.7), and `where c` is `if c`.

```entia
action Shelf.level(target: Int) {
    requires {
        nonNegative: target >= 0
    }

    for each slot in slots {
        if slot.count > target {
            slot.count := target
        } else {
            slot.count := slot.count + 1
        }
    }
}
```

```entia
action Shelf.markEmpty() {
    for each slot in slots {
        if slot.count = 0 {
            slot.status: Open to Empty
        }
    }
}
```

7.56.1 **Meaning.** As §7.12.13 says for tests of states: the condition
and the values are read on the entity before the step, for every entity
of the list in list order, at the place of the loop among the action's
values, before any change. A condition is worked out for an entity only
when the conditions on the way to it let the entity through, and a value
only when all of them do; an entity a value does not reach keeps the
field. So a value whose condition is false for an entity can never make
the action fail for it (`Overflow`). Each entity takes the branch its own
condition picks: a move or a list edit under it changes the entities whose
condition is true (a move, as everywhere in `for each`, only those in one
of its source states, §7.14.4), and the members of `else` the others.

7.56.2 **Proofs.** As §7.12.13: a refinement of the field, and the
invariants of the entity and of the aggregate, are proved for every
entity, with each condition on the way to a value known true (or false,
in `else`). `E0310` gives a run that gets there. A move under the
condition is proved with the condition known for that entity: with `if
slot.count = 0`, `slot.status: Open to Empty` keeps `status is Empty
implies count = 0`.

The state check (§7.6, §11.2) does not see data: for each entity a
condition on data may be true or false, so entities of one tag may split
between the branches, as with a condition on the loop entity's own lists
(§7.14.10). An invariant of states must hold for every such split.

7.56.3 **Run form** (§11.3). Each condition on data is itself a value of
the loop: a `Bool` worked out per entity, `Choose (conditions, condition,
false)` with the conditions on the way to it. In the loop's body it is
`If (Data (list, slot), then, else)`: the branch is picked by the value of
that slot for the entity (Lean `atomOf`). In Core (§11) the condition is
the atom `Data (list, k)`, the `k`-th condition on data of the loop in
source order (in a nested loop, `list` is the loop's number, §7.12.13), which the state check lowers like `Sub` (§11.2) and a level
check (§7.14.10) takes as unknown. A proof step (§7.44) reads it as the
condition's value worked out for the entity, `= true`. Each value of the
loop is `Choose (conditions, value, before)`, where `conditions` joins the tests
of states and the conditions on data on the way with `and` (a condition
of an `else` negated), and `before` is what the earlier values of the
loop left the field as (the field itself when none gave it). The members
of both branches are the loop's changes, in order; each sets the field to
its value, so the last one to give a field holds the value of every way.

7.57 **`if` in constructors (2026-12-22, X1b-2).** Part of PLAN X1b. A
constructor of an aggregate or of an entity may branch with `if`, as a
function does (§7.17.2): `if condition { ... }`, `else if condition {
... }` and `else { ... }`, and each branch ends with its own `return Type
{ ... }`. What follows an `if` without `else` is its other way. The
returns may start the dimensions in different start states.

```entia
constructor Order.place(key: Identity<Order>, quantity: Int, express: Bool) {
    requires {
        some: quantity > 0
    }

    let total := quantity * 10
    if express {
        return Order {
            key := key
            total := total + 5
            lifecycle: Rush
        }
    }
    return Order {
        key := key
        total := total
        lifecycle: Open
    }
}
```

- The condition is an expression of `Bool` (`E0226`) of the parameters
  and the `let`s before it (§7.25.1: a constructor reads no states); a
  condition that is exactly `name is none` tells the other way, and what
  follows an `if` whose branch returns, that the option holds something
  (§7.27.4). There the option parameter, written alone as a field's or a
  state field's value (`day := day`), is what it holds.
- A branch holds `let`s, `if`s and one `return`, last; its `let`s are
  seen inside it only, so two branches may use one name. The `requires`
  block comes first in the body, never in a branch (`E0100`).
- Every return follows §7.25.1: every field once, one start state per
  dimension (`E0223`, `E0291`), and all of them `Type { ... }` or all
  `Unidentified<Type> { ... }` (§7.34.2; `E0267` for a mix).
- `E0267 constructor-return`: a branch of an `if` that does not end with
  a return on every way through it (at the `if`), or a body that does not
  (at the constructor's name: the last `if` needs an `else`, or a `return`
  after it). Anything after a member that returns on every way is `E0100`,
  as in a function.

7.57.1 **Running** (§12.3). The rules are read first, all of them
(`NotEnabled`, §7.25.1). Then the values are worked out in the order
written, along the way the conditions pick: a `let`, a condition, and the
values of the return reached. A value on a way not taken is never worked
out, so it never makes the constructor fail (`Overflow`).

7.57.2 **Proofs.** Each return is proved on its own: the refinements of
its values (§7.19) and the invariants of what it makes that read data
(§7.44.3, §7.45) hold with the rules and every condition on the way to it
known (true, or false for an `else` and for what follows an `if` without
`else`). The state check (§7.6) starts from the start states of every
return: each return is a create of its own in Core, under the
constructor's name, so a run that breaks an invariant of states may start
in any of them (`E0300`).

7.57.3 **Run form** (§11.3). Each return is an `RCreate` of its own, with
its own let slots: in order, the `let`s and conditions on the way to it,
for a condition whose `else` it is in also the condition's opposite (`not`
of its slot), and its values. `path` lists the let slots that are `true`
on the way to it. A command calls the constructor's first return, at the
constructor's place among the creates; the others come after every
constructor's first, and the first lists them in `next`. Running the
constructor reads the rules of the first, then tries the returns in turn,
the first first: their values are worked out in order and a return is left
as soon as a slot of its `path` is not `true`; the first return whose
values are all worked out is made (Lean `workWay`, `pickCreate`). A
failure while working a value out ends the constructor. A constructor
without `if` runs the same way: it is one return, with no `path` and no
`next`, whose way always holds (one form, Lean `runStepD`, the wasm
code). The Lean executor reads the rules again with the return picked
(they are the constructor's), so what the step of that return assumes is
what was read (`runStepD_create` gives `create_sound` its hypotheses). The step of a
return (§7.44.3) holds where its way does: its `ok` slot is the
conjunction of its `path` (`true` for none, Lean `wayExpr`). The prover
proves the refinements in the constructor's body read once, as one
function whose branches return.

7.57.4 **Every command** uses a constructor with `if`, of an aggregate or
an entity (§7.16): the limit of the older commands of literals, which
used only constructors of entities that work nothing out, is gone with
them.

7.58 **A type name means the whole thing (2026-12-23, PLAN "Now and
next" step 3).** Decided by Niklas 2026-12-22 (CONTEXT "A type name
means the whole thing"). The rule: the name of an aggregate or an entity
used as a type, `Order` or `OrderLine`, always means the whole aggregate
or entity, everywhere it is written. A reference to an aggregate is
always written `Identity<Order>` (§7.33.2), as the identity of an entity
is `Identity<OrderLine>` (§7.14.9).

```entia
aggregate Invoice {
    identity number: String
    order: Identity<Order>
    reminders: List<Identity<Reminder>>
    paidBy: Option<Identity<Customer>>
}

function lineCount(order: Order): Int {
    return order.lines |> count()
}

command describe(number: String) {
    uses { Console, FileDb }

    let order := FileDb.get(Identity<Order> { value := number })
    let n := lineCount(order)
    Console.write("{n} lines")
}
```

7.58.1 **Where a whole aggregate stands.** Where a whole entity may
(§7.14.1, §7.55), by one rule for both: as a parameter or the result of
a function (not of an operator), and in the types of a function a
parameter takes (`check: function(Order): Bool`), each itself or inside
any nesting of `List` and `Option` (`totals(orders: List<Order>)`,
`quantityOf(order: Option<Order>)`, `biggest(order: Order): OrderLine`,
`List<List<OrderLine>>`); in the body of a function, as any value
(§7.58.2); and in a command, where
`let`s hold aggregates (§7.28.2) and a command another command calls
takes them as parameters (§7.52.1). Anywhere else, the name of an
aggregate is `E0298 misplaced-aggregate`, at the name, with a `fix` that
writes the reference `Identity<Order>` in its place: a field of an
aggregate, an entity, a value, a state case or a shape (also inside
`List`, `Option` or a value with type parameters, `Counted<Order>`), a
parameter of a constructor or an action, a parameter of an operator, a
function kept in a field of a value (`function(Order): Bool` there).
(An entity in those places is `E0232`.) Nothing reads the older
form (no migrations, Niklas 2026-12-09).

7.58.2 **A function reads it.** A function never loads an aggregate: the
command loads it (`FileDb.get`) or makes it (a constructor) and passes
it in, and the function only reads it (Niklas 2026-12-22, "functions
don't load, it is passed in from the command"). In the function,
`order.field` reads a field (its identity as an `Identity<Order>`, an
owned list as a list of its entities, which may be given to a function
that reads entities, §7.55), and `order.status is Placed` tests a
dimension (§7.7). A whole aggregate is not compared (`E0226`). In a function it
is a value like any other, since nothing there changes it: a `let` may
hold it (`let o := order`; in a command only a constructor or a store
gives a `let` an aggregate, §7.28.2), and the functions of `standard`
and functions with type parameters take and give it (`orders |>
where(...)`, `orderBy`, `at`, `first`, `firstOrNone`, giving an
`Option<Order>`, `same(order)`), and so do the functions of the
program: one may give it back (`biggest(order: Order): OrderLine`, a
whole entity) and take a function over it (`countWhere(orders,
check: function(Order): Bool)`, called with a lambda). An
`Option<Order>` is read after `is none` as an order (§7.27.4). A function with such a
parameter is called wherever an expression has the aggregate to give: in
a command, on a `let` that holds one (`lineCount(order)`) or on a list
of them (`totals(FileDb.all())` kept in a `let` first), and in another
function, on its own parameter. Its file is named by the types as for
any function: `lineCount.function.Order.entia`.

7.58.3 **Proofs.** The aggregate a function is given keeps every
invariant of its type (those that test its states too), the invariants
of the entities of its owned lists included, also inside a `List` or an
`Option`, as an aggregate a command loaded does (§7.37); nothing else is
known of it. So `lineCount(order) >= 1` is proved when `Order` has the
invariant `hasLines: lines |> count() >= 1`, and is `E0310` without it.

7.58.4 **Running.** The function is given the aggregate as it is, its
fields and its states (Core, the run form, the code generator and the
Lean reference: an aggregate is a record of its fields and the states of
its dimensions, read with `AggregateField`, §11.3). A function does not
change it. Where a function with a type parameter gives an entity or an
aggregate and fails before its `return` (`Overflow`), the code generator
gives back a placeholder of it that nothing reads (its fields'
placeholders, each dimension in its first state).

7.58.5 **Not yet.** A whole aggregate as a parameter of an action or a
constructor (an action that reads another aggregate): `E0298` today,
with the reference as the fix. An action, a constructor or an invariant
of an aggregate cannot give the aggregate itself to a function (there is
no name for it), so `lineCount` is called only from commands and
functions. A function kept in a field of a value over a whole entity or
aggregate (a value would then hold a function over one; §7.50.4).

7.59 **What a build takes on faith (2026-12-23, PLAN "Now and next"
step 10).** Queued by Niklas 2026-12-23, who noted that proving the
compiler may take some of it off. The rule: a program's rules are
proved, but "the rules hold when the program runs" rests on a chain of
links, and every link that no Lean proof checked for this program is
**taken on faith**. The check of an accepted program finds each such
link from what it did for this program, never from a list of names kept
by hand, so a link that gets a proof leaves the list by itself.

7.59.1 **Where it shows.** `entia build` prints the list after the check
and before `wrote <file>`; `entia check` does not print it (it runs all
the time, and the same lines would soon go unread), and `entia run` does
not either, so its output stays the command's result. The report of
`entia check --format json` has it as `takenOnFaith`, one object per
entry in the order below, each with `link` (`solver`, `fact`,
`constants`, `modelChecker`, `compiler`, `code` or `host`), `what`
(plain words), `names` where the entry is about declarations, and
`until` (what would take it off). A rejected program has none. For
`examples/users`:

```
Taken on faith, not proved for this program:
  Z3's answers to 7 proofs (goes with --certify, which has Lean re-prove each)
  the length, trim and whole number of texts written in the program, as the compiler works them out (goes when Lean works them out)
  the built-in model checker: the states it finds every action can reach, which the proofs assume (goes with --model-checker and the Lean reference's checker)
  the compiler: reading the program into its run form, the proof steps it makes, and the formulas it gives the solver (goes when the compiler is proved)
  the compiled code of the whole program, tested against the Lean reference, with the intrinsics it uses (goes when the code generator is proved)
    function length(String), function trim(String), operator "*"(Int, Int),
    operator "+"(Int, Int), operator "<="(Int, Int), operator "="(Item, Item),
    operator ">"(Int, Int), operator "or"(Bool, Bool)
  Wasmtime and the entia host, which run the compiled module (stays, like Lean's own kernel)
wrote users.wasm: 4290 bytes, 0 command(s)
```

7.59.2 **The links.** In this order, each only when it is there:

1. `solver`: the answers of Z3 to the obligations it proved (§7.19.4)
   that the program relies on, with their number: those of its own
   declarations and of the standard library's declarations it reaches
   (§7.59.3); the standard library's others are proved too, but do not
   count. Not with `--certify`, which has Lean prove each
   again (§7.48).
2. `fact`: every assertion about an intrinsic that the formula of an
   obligation counted in 1 makes and Lean does not check:
   - a fact for every value (that a text's length is never negative,
     §7.23.7; the two facts of `trim`, §7.23.8) that names no Lean
     theorem. Every such fact names the theorem of `proofs/` that proves
     it, and a test has Lean check that each named theorem is there and
     rests on no `sorry`; today all three do (`Entia.Text.length_nonneg`,
     `trim_trim`, `trim_shorter`), so none is listed. Sums add no fact:
     what they use is proved in `proofs/Entia/Core/Sums.lean` (§7.46);
   - what the compiler works out of the texts written in the program:
     their length and trim (§7.23.7, §7.23.8), whether they say a whole
     number and which (§7.27.2), stated in the formula or put in place of
     the call. The compiler computes them as the runtime does; with
     `--certify` they are hypotheses of the Lean theorem, so this stays.
     The formula says so in its first line, which is how the check
     finds it.
3. `constants`: the constants whose rules were checked by running them
   (§7.42.6.2), by name. With `--certify` they are run again by the Lean
   reference (§7.42.6.3), which is a second run and not a proof, so they
   stay, worded so.
4. `modelChecker`: the states the built-in model checker finds (§7.8,
   §7.9), which every step of the proofs assumes (§7.44.3), when it
   checked an aggregate or a level. Not with `--model-checker` and the
   Lean reference's checker, which is proved (`Check.lean`).
5. `compiler`: reading the program into its run form, the proof steps
   the compiler makes from it and the formulas it gives the solver
   (§7.19.4, §7.48.4); Lean re-makes the steps only in the conformance
   runs (§12.7).
6. `code`: the compiled code of the whole program (§12.5), always: the
   code generator is tested against the Lean reference, not proved.
   `names` are the intrinsics it uses (§7.59.3).
7. `host`: Wasmtime and the `entia` host (its stores and terminal) that
   run the compiled module. It stays when the rest is proved, as Lean's
   kernel and the reference's definitions do: those are what "proved"
   means, and they are not listed.

7.59.3 **The intrinsics a program uses** (the `names` of `code`). The declarations of the
standard library marked `intrinsic` that do something when a program
runs (functions, operators, and the operations of effects), found in the
program's run form: in what its own files declare, and in every
declaration of the standard library that it reaches, by a call or by a
type whose rules the proofs read. So a use reached through a generic
function counts (`numbers |> sum(lambda n => n)` on `Int` items runs
`Int`'s `+`, and the loop of `sum` runs `count`, `at` and `-`), and the
standard library's own declarations the program does not reach do not.
The values of constants count, since the compiled code works them out.
Each is named as an `import` names it (§1.5.1): `function trim(String)`,
`operator "+"(Int, Int)`, `operator "="(Item, Item)`; an operation of an
effect, which has no import entry of its own, the same way with the
word `operation`: `operation Console.ask(String)`,
`operation FileDb.insert(Unidentified)`. A test checks that every name
the run form can give is an intrinsic declaration of the standard
library, and that every such declaration is given by some part of the
run form (except `constantsOf()`, which the compiler writes out before
the run form, §7.42.9). **[Lean: the facts' theorems are in
`proofs/Entia/Text/Trim.lean`; the list itself claims nothing and needs
no theorem.]**

## 8. Formatting

8.1 `entia format [<path>...]` rewrites each `.entia` file (directories are
walked; no path is the current folder) into the single canonical layout;
`--check` changes nothing and lists the files that are not canonical. A file
with lexical or syntax diagnostics is not formatted: its diagnostics are
printed instead. There are no layout options: the layout is the
language's (§8.2). Exit code 0 when every file is (now) canonical, 1 when
`--check` found a file to change or a file has errors, 2 on usage or I/O
errors.

8.2 Layout rules:

- `import` lines come first, one blank line before the declaration. The
  entries of one folder are merged into one block `import folder {` with one
  entry per line and `}`, also for a single entry. Folders are sorted by
  their characters; entries
  by concept (`type`, `value`, `shape`, `state`, `entity`, `aggregate`, `function`,
  `operator`), then by name and parameter types; each entry once, its
  parameter types written `(A, B)`. Blocks are separated by a blank
  line. Comments between `import` lines move before the declaration
  (X13, §1.5).
- Four-space indentation per brace level; `\n` line endings; no trailing
  whitespace; the file ends with exactly one newline.
- Multi-line constructs: a declaration with a body (an action's header
  includes its parameters and marker), a state dimension, a
  state (`Placed {`, its fields, `}`), an `invariants` block
  (`invariants {`, one rule `name: expression` per line, `}`),
  an `if` or `for each` block, and a move or start state that
  supplies fields (`lifecycle: Placed to Confirmed {`, `confirmedBy := by`,
  `}`) open `{` at the end of their header line, put each member on its own
  line with nothing after it, and close with `}` on its own line. An empty body is written open, the
  same way with no members (`Draft {` then `}`), so that adding the first
  member only inserts lines.
  (Every member on its own line, and every `{ }` open, keep diffs to the
  lines that changed: all code is AI-written, and diffs are what people
  read.)
- One-line constructs: a field, a type, a transition, a move or start state without supplied fields, a
  field edit, a tag expression, a command member with its arguments, and a
  `let`, `var`, assignment or `return` member of a function with its expression are written on
  one line, except for the `Name { }` and `with { }` in them (next rule)
  and for parameter and argument lists that are too wide (the rule after
  it). A header (with its parameters and result type) is one
  line ending with `{`, under the same width rule. A `requires` block is a multi-line construct
  (`requires {`, one rule `name: expression` per line, `}`) and one
  blank line follows it; an `ensures` block (§7.43.1) is laid out the
  same. An `if` and a `for each` in a function are
  multi-line constructs like those of an action; the `invariants` block
  of a loop comes first in its block and one blank line follows it. The
  `invariants` block of a value comes after the fields, with one blank
  line between, as in an aggregate. A body has one `invariants` block:
  the formatter joins several, in source order.
- A `Name { }` literal and a `with { }`, in a command member, an action
  member, a function, a constant, an `if` or `else if` header and a rule
  of an `invariants`, `requires` or `ensures` block, are written open
  (2026-12-19: before, an action member and a
  header kept them on one line, which did not parse again): `{` ends the line, each field is on its own
  line, one level deeper than the line the `{` is on, and
  `}` starts the next line at the level of the line the `{` is on; what
  follows the `}` continues on that line:

  ```
  let fee := price with {
      amount := 12.50
  }
  order.addLine(OrderLine {
      lineId := "L3"
      quantity := 2
  })
  ```
  In a header, the block's `{` follows the literal's `}`
  (`if owner = Person {`, `name := "y"`, `} {`).
- Parameter and argument lists are laid out by width (Niklas, 2026-12-10).
  A line, indentation included and a trailing comment not, of at most
  100 characters stays on one line, also when the source spread it over
  several. A wider line has its first parameter or argument list (a
  declaration's `( )`, a call's `( )`, a list's `[ ]`; not a `( )`
  that groups an expression, not `< >`, not the `[ ]` of `lines[key]`)
  that is the cause written one item
  per line: `(` ends the line, each item is on its own line one level
  deeper with `,` after every item but the last, and `)` starts the next
  line at the level of the `(` line, followed by the rest of the line
  (`) {`, `): Money {`). A list is the cause when the line fits once the
  list's items are taken out; the first such list outside any brackets is
  chosen, and each item is laid out the same way, one level deeper. A
  line that is too wide for another reason (a long expression) is left as
  it is. Inside a `Name { }` or `with { }`, each line between the braces
  is laid out this way on its own.

  ```
  constructor User.create(externalId: ExternalId, name: UserName) {
  constructor Order.place(
      customer: Identity<Customer>,
      shipping: Address,
      billing: Address,
      lines: List<NewLine>
  ) {
  let order := Order.create(
      "A-1001",
      [firstLine, secondLine, thirdLine, fourthLine],
      ["web", "phone"],
      none
  )
  ```
  (The width rule keeps short lists like `add(a, b)` on one line; a list
  that grows past the width changes layout, and so its diff, once.)
- A `[ ]` list is laid out like an argument list (Niklas, 2026-12-14):
  by width, as above, and always one item per line when an item holds a
  `{` (a `Name { }` or `with { }` written open). Then `[` ends its line,
  each item starts a line of its own one level deeper, `,` follows every
  item but the last (after the item's closing `}`), and `]` starts the
  next line at the level of the `[` line, followed by the rest of that
  line:

  ```
  questions := [
      OptionQuestion {
          key := "1"
          options := AuditOptions.drinkingFrequency
      },
      OptionQuestion {
          key := "2"
          options := AuditOptions.drinksPerDay
      }
  ]
  ```
  (An item never shares a line with the end of the item before it, so
  adding, removing or moving an item only touches its own lines.)
  A `[ ]` list that holds a comment between its items is written one
  item per line in the same way, so that the comment stays where it is
  (§8.3; a comment after an item's `,` stays at the end of its line).
- A chain (§7.38) of at most 100 characters stays on its line. In a wider
  line that has `|>` outside brackets, every such `|>` starts a line of
  its own, one level deeper than the line the chain starts on; each of
  these lines is then laid out by the rule above. `|>` has a space on
  both sides.
- A lambda (§7.39.2) that is the last argument of a call, in a line that
  is wider than 100 characters and ends with that call (only closing
  brackets after its `)`), breaks after its `=>` (Niklas, 2026-12-14):
  the line up to and including `=>` stays one line, the lambda's body
  starts the next line one level deeper, and the `)` that close it follow
  the body on its last line. The body line is laid out by these rules
  again, so nested lambdas step in one level each. This comes before the
  chain rule and the list rule, except that a chain of two or more steps
  that is the whole line (not an operand) is first cut by step; a step
  that is still too wide then breaks after its lambda's `=>`. It applies
  only when the line up to `=>` fits. In the header of an `if` or an
  `else if`, the `{` of the block follows the closing `)`.

  ```
  optionsHaveTexts: questionnaire.questions |> all(lambda question =>
      question.options |> all(lambda option =>
          translation.texts |> any(lambda entry => entry.key = option.textKey)))
  return lines
      |> where(lambda line => line.quantity > 0)
      |> sum(lambda line =>
          line.price * line.quantity * line.discountFactor + line.shippingShare)
  ```
  (`=>` ends the line as in C#: the head of the line says what is being
  tested, and each nested lambda adds one level.)
- Spacing inside a line: one space between tokens, except none before `,`
  `:` `)` `<` `>` `.`, none after `(` `<` `.`, none before a `(` that follows
  a name or the quoted operator of a declaration (`Order.confirm(by: User)`,
  `lines.append(line)`, `operator "+"(a: Money, b: Money)`), unless that `(`
  groups an expression: then the name is a marker word used as a keyword
  and keeps its space, as `not` does (`not (a is B)`, `if (xs |> at(p)) = 3 {`,
  `a else (b + 1)`, `1 to (n)`), and none inside `()`; `:=` has a space on both sides
  (`note := note`), and so has every binary operator of
  §7.17.3; a `-` that negates has no space after it; a `[` has no space
  before it except after a `,`, `:=`, an operator or a keyword. The trailing comma of a parameter list, of an
  argument list and of a `[ ]` list is dropped (§3.2.1, §7.16.3).
- Aggregate members are ordered fields, state dimensions, invariants
  (§3.1), keeping source order within each group, with one blank
  line between non-empty groups. There are no other blank lines.
- Parentheses in tag expressions and in expressions are kept as written.

8.3 Comments are kept. A comment on its own line stays before the member that
follows it and moves with it; at the end of a body it stays at the end. A
comment after a member's `,`, or after a header's `{`, on the same line stays
there. Inside a member or a constant that is written over several lines
(§8.2: an open `Name { }`, `with { }` or `[ ]` list), a comment on its
own line stays there, before the line that follows it (a field, a list
item, the closing `}`), and a comment after the end of a line stays at the
end of that line. A comment anywhere else inside a one-line construct (in
the middle of a line), or inside a header before its `{`, is moved to its
own line before that construct.

8.4 Formatting is idempotent, and the formatted file parses to the same
declaration, members (up to the reordering of §8.2), and comments. These are
tested properties (PLAN.md: parser and formatter are tested, not proved).

## 9. Not yet supported

Any declaration of a reserved concept (`query`, `job`,
`event`, `screen`, `component`, `permission`; `command` without `()`,
§7.16.1), and any aggregate clause `in`,
`rule`, `scope` or `audit`, is reported as `E0900 not-yet-supported` with the
construct's name, at its keyword. (`audit` is not a keyword, §2.4: a member
starting with `audit` is the clause only when no `:` follows, so `audit:
Int` is a field.) The parser skips the construct and
continues: a reserved-concept declaration up to its closing `}`; an aggregate
clause up to the next `,` or `}` at the same depth. (Before A1 an action
clause after the parameter list was `E0900`; since A1 anything between the
parameters and the body's `{` is `E0100`, §7.12.1.) `private constructor` and `private
deletion` (at the marker), a call in a constructor (at its name), and any
other statement in a constructor are `E0900` as well (§7.13.1, §7.13.2,
§7.25.1); they are not checked. (D1 reserved `start state of an entity`;
since 2026-12-12 an entity may start in any `start` state, §7.1.)
E5 reserves, with these construct names: `assign key` and `assign owned list` (§7.14.3), `more than 8 entity tags`
(§7.14.7), `call in if`, and `statement in a constructor` (§7.25.1); the
condition on data it reserved (`expression`) is allowed since A2 (§7.12.11),
which reserves `expression in constructor`, `expression in entity change`,
`data condition in for each` (since X1b only a nested `for each` under
it, §7.56; a condition on states and data both is allowed since
2026-12-22, §7.7) and `data in private action`. W1 reserves `command parameters` (§7.16.1).
E7 reserves `more than 8 entity classes in for each` (§7.14.10).
X3 reserves `value with invariants in a command` (§7.19.5). X10 reserves
`refinement in a command` (§7.23.9). X1 reserves `ordering` (`<`, `<=`, `>`, `>=` on `String`, `Date` and
`Instant`, §7.17.5). X6 reserves `operator on a list or an option`
(§7.20.3). X8 reserves `type parameter limited to an entity`, `generic
operator` and `call of itself with other types` (§7.22). B1 reserves
`deployable kind server`, `deployable kind client` and `deployable kind
migration` (§13.2). U1 reserves `effect declared by a program`
(§7.26.1), `operation inside an expression`, `aggregates in a command with
effects` and `command parameter of type T` (§7.26.4); `command parameters`
now means parameters of a command without a `uses` block. U2 reserved
`is none on a var` and `is none on an expression` (§7.27.3), C1 `when on a
var` and `when on an expression` (§7.29.5); all four are allowed since
2026-12-22. C1 reserves and `choice in an
aggregate` (§7.29.3). X19 reserves `type parameter of a value limited by
a shape`, `type parameters on a refinement, a choice or a combination`,
`value with type parameters of an aggregate or a function`, `value that
holds itself with other types` and `more than 1000 uses of a generic
value` (§7.49). L7 reserves `function type` inside a function type of a
field, `function kept in a let`, `kept function that reads a value keeping
a function` and `value keeping a function as` a field of an aggregate or
an entity, or a parameter of an action or a constructor (§7.50).
Names
declared by reserved concepts are not reported as unknown when used.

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
      "file": "Order.aggregate.entia",
      "span": { "start": { "line": 3, "column": 15 }, "end": { "line": 3, "column": 23 } },
      "expected": "a built-in type, value, entity, or aggregate",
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
- An accepted program's report also has `takenOnFaith`: what its proofs
  take on faith (§7.59.1).
- `file` is relative to `<dir>`, using `/` separators.
- `expected`, `found`, `fix`, `related`, `path`, `rule`, `example` are
  optional. `path` is the
  counterexample for `E0300`: a list of steps `{ "action", "moves": [ {
  "dimension", "from", "to", "via" } ] }` (§7.8.1; `from` is absent in the
  moves of a constructor; `via` is present only on a move a
  private action wrote, §7.13.5). A change of an owned list has `list` and
  `entities` as well, and an `E0300` through owned lists has
  `"approximate": true` (§7.14.7).
- `rule` is present on `E0310` and `E0311` (§7.19.3): `{ "kind", "name",
  "of" }`, where `kind` is `"invariant"` (`of` is the value, or the
  aggregate for an invariant that reads data, §7.44.4) or
  `"requires"` (`of` is the function called) or `"loop-invariant"` (`of` is
  the function that holds the loop) or `"ensures"` (`of` is the function
  that promises, §7.43.3). `example` is present on an
  `E0310` whose rule fails only for some inputs: a list of `{ "name",
  "value" }`, the inputs that break the rule in the order of `found`,
  each `value` a string in Entia notation (`"0.0"`, `"\"SEK\""`,
  `"true"`). `found` and the message keep the same example as text.
  `calls` is present on an `E0310` of an action when a run gets to its
  example (§7.47.1, §7.47.4; of an invariant of an entity, §7.47.5): a list of `{ "action", "arguments", "text" }`, the
  aggregate's constructor first and the action last (an entity's
  constructor call just before the call it is given to), `action` the dotted name,
  `arguments` a list of `{ "name", "value" }` as in `example`, `text` the
  call as a command writes it. `suggested` is present on an `E0311` that
  names invariants that would prove it (§7.47.2): a list of Entia
  expressions.
- `fix` is `{ "title", "edits": [ { "span", "text" } ] }`: replacing each
  span (in the diagnostic's file) by its text applies the fix. Fixes are
  suggestions for editors and readers; the `entia` tool applies none
  (`entia fix` was removed on 2026-12-09).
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
| E0006 | invalid-name-in-text | 2.5, 7.30.1 | U3 |
| E0100 | unexpected-token | 3.3 | E1 |
| E0101 | missing-trailing-comma | 3 | retired 2026-12-09 |
| E0102 | old-invariant-form | — | retired 2026-12-09 |
| E0103 | comma-after-member | — | retired 2026-12-09 |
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
| E0211 | invalid-unique | 5.4 | retired 2026-12-11 |
| E0212 | one-declaration-per-file | 1.3 | E1 |
| E0213 | file-name-mismatch | 1.3.1 | E1 |
| E0214 | duplicate-transitions-block | 3.2 | retired in E3 |
| E0215 | reserved-field-name | 4.3 | retired 2026-12-11 (I8) |
| E0216 | duplicate-invariant | 6.1 | E1 |
| E0217 | empty-dimension | 7.1 | E1 |
| E0218 | unknown-aggregate | 7.12.9 | E3 |
| E0219 | action-not-beside-aggregate | 7.12.9 | E3 |
| E0220 | transitions-removed | — | retired 2026-12-09 |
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
| E0232 | misplaced-entity | 7.14.1 | E5 |
| E0233 | invalid-key | 7.14.1, 7.33.1 | E5 |
| E0234 | several-entities-addressed | 7.14.3 | E5 |
| E0235 | not-allowed-in-for-each | 7.14.4 | E5 |
| E0236 | reserved-failure-name | — | retired 2026-12-11 (A1) |
| E0237 | failure-shape-mismatch | — | retired 2026-12-11 (A1) |
| E0238 | undeclared-failure | — | retired 2026-12-11 (A1) |
| E0239 | state-in-value | 7.14.1 | E5 |
| E0240 | unknown-name | 7.16.2 | W1 |
| E0241 | duplicate-let | 7.16.2 | W1 |
| E0242 | calls-private-action | 7.16.2 | W1 |
| E0243 | action-form-mismatch | 7.16.2 | W1 |
| E0244 | used-after-delete | 7.16.2 | W1 |
| E0245 | invalid-literal | 7.16.3 | W1 |
| E0246 | duplicate-key | 7.16.4 | W1 |
| E0247 | unknown-function | 7.17.4, 7.52.3 | X1 |
| E0248 | recursive-function | 7.17.4, 7.52.4 | X1 |
| E0249 | type-not-known | 7.17.5 | X1 |
| E0250 | misplaced-shape | 7.18.2 | X2 |
| E0251 | requires-without-parameters | 7.19.2 | X3 |
| E0252 | not-a-var | 7.17.2 | X5 |
| E0253 | unknown-operator | 7.20.1 | X6 |
| E0254 | operator-parameters | 7.20.3 | X6 |
| E0255 | operator-not-declared | 7.20.4 | X6 |
| E0256 | intrinsic-outside-standard | 7.21.2 | X7 |
| E0257 | unknown-limit | 7.22.1 | X8 |
| E0258 | type-parameter-not-in-parameters | 7.22.2 | X8 |
| E0260 | invalid-refinement | 7.23.1 | X10 |
| E0261 | without-type-parameter | 7.24.1 | X12 |
| E0262 | not-imported | 1.5.4 | X13 |
| E0263 | unused-import | 1.5.4 | X13 |
| E0264 | unknown-import | 1.5.4 | X13 |
| E0265 | duplicate-import | 1.5.3, 1.5.4 | X13 |
| E0266 | library-problem | 1.5.5 | X13 |
| E0267 | constructor-return | 7.25.1 | D1 |
| E0268 | entity-literal | 7.16.3 | D1 |
| E0269 | remove-needs-deletion | 7.14.3 | D1 |
| E0270 | unknown-kind | 13.2 | B1 |
| E0271 | unknown-setting | 13.1 | B1 |
| E0272 | missing-setting | 13.1 | B1 |
| E0273 | duplicate-setting | 13.1 | B1 |
| E0274 | start-not-a-command | 13.2 | B1 |
| E0275 | effect-not-supported | 13.4 | B1 |
| E0276 | effect-not-in-uses | 7.26.4, 7.52.4 | U1 |
| E0277 | effect-in-function | 7.26.4, 7.52.3 | U1 |
| E0278 | answer-not-readable | 7.26.4 | retired in U2 |
| E0279 | duplicate-effect | 7.26.3 | U1 |
| E0280 | unused-effect | 7.26.3 | U1 |
| E0281 | invalid-choice | 7.29.2 | C1 |
| E0282 | when-needs-a-choice | 7.29.5, 7.53.5 | C1 |
| E0283 | not-a-case | 7.29.5, 7.53.5 | C1 |
| E0284 | missing-case | 7.29.5, 7.53.5 | C1 |
| E0285 | parameter-names-a-field | 7.12.1 | A1 |
| E0286 | not-stored | 7.28.2 | retired 2026-12-11 (I8) |
| E0287 | invalid-combination | 7.31 | X18 |
| E0288 | defer-not-immediate | 7.32.3 | K1 |
| E0289 | inserted-already | 7.34.4 | I5 |
| E0290 | no-start-state | 7.1 | A2 |
| E0291 | not-a-start-state | 7.12.4 | A2 |
| E0292 | misplaced-state | 7.1 | A2 |
| E0293 | missing-transitions | 7.1.1 | A2 |
| E0294 | transition-not-allowed | 7.1.1 | A2 |
| E0295 | unknown-constant | 7.42.3, 7.42.5 | N1 |
| E0296 | constant-fails | 7.42.6 | N1 |
| E0297 | invalid-enumeration | 7.53.1 | N8 |
| E0298 | misplaced-aggregate | 7.58.1 | step 3 (2026-12-23) |
| E0299 | store-deletion | 7.16.2, 7.28.3 | 2026-12-23 |
| E0300 | invariant-violated | 7.8 | E2 |
| E0310 | rule-broken | 7.19.3 | X3 |
| E0311 | cannot-prove | 7.19.3 | X3 |
| E0312 | may-not-end | 7.19.6, 7.51.2 | X4 |
| E0314 | not-rechecked | 7.48.1 | V5 |
| W0301 | unreachable-state | 7.9 | E2 |
| W0302 | dead-action | 7.9 | E2 (transitions until E3) |
| W0303 | unused-private-action | 7.13.5 | E4 |
| W0310 | fragile-proof | 7.44.8 | V1c |
| W0304 | unused-failure | — | retired 2026-12-11 (A1) |
| E0900 | not-yet-supported | 9 | E1 |
| E0999 | not-yet-implemented | — | retired in E1 |

`E0999` was a placeholder emitted by the E0 implementation after lexing
succeeded. It was retired in E1 and is never reused. `E0236`, `E0237`,
`E0238` and `W0304` were retired in A1 with `fail` and `fails` (§7.15.2).
`E0211` was retired on 2026-12-11 with `unique` (§5.4). `E0214` was retired in
E3 with the `transitions` block. `E0278 answer-not-readable` was retired in
U2, when `Console.ask` started to give text (§7.27.1). `E0101 missing-trailing-comma` was retired
on 2026-12-09, when a member started to end at the end of its line (§3).
`E0102 old-invariant-form`, `E0103 comma-after-member` and `E0220
transitions-removed` reported forms of earlier versions with fixes that
`entia format` and `entia fix` applied; they were retired on 2026-12-09
together with `entia fix`, and those forms are now ordinary syntax errors
(`E0100`, §3.4). `E0207` and `W0302` kept their meaning
(a guard may not constrain what the step moves; a step that can never fire)
and were renamed when actions replaced transitions.

## 11. Entia Core IR v3 (aggregates fragment)

The surface language elaborates into Core; proofs and the Lean reference
interpreter target Core, so they survive surface churn. Core contains only
what the aggregates track needs. It is defined identically in `proofs/Entia/Core/`
(Lean) and serialized as JSON by the Rust front end (E2). Core v1 (E3)
replaced v0's transitions with actions and added creations; Core v2 (E4)
added `private` and `calls` to actions; Core v3 (E5) added entities and
owned lists, replaced an action's `moves` and `calls` by a `body` of
statements, and added the quantifiers. E6 added `Each` (still v3: a program
without entity invariants has the same Core as before).

```
Type      ::= Bool | Int | Decimal | String | Date | Instant
            | List Type | Option Type | ValueRef Name | EntityRef Name
            | AggregateRef Name
Field     ::= (name : Name, type : Type)
ValueDecl ::= (name : Name, fields : [Field])
EntityDecl::= (name : Name, fields : [Field], key : FieldIndex, dims : [Dimension],
               starts : [[StateIndex]])  -- per dimension, its `start` states
State     ::= (name : Name, fields : [Field])
Dimension ::= (name : Name, states : [State])          -- states nonempty; head is the default start
TagExpr   ::= Is DimIndex [StateIndex] | Not TagExpr | And TagExpr TagExpr
            | Or TagExpr TagExpr | Lit Bool
            | All ListIndex DimIndex [StateIndex]      -- dimension of the list's entity
            | Any ListIndex DimIndex [StateIndex]
            | Each ListIndex TagExpr                   -- every entity of the list; the inner
                                                       -- expression has only Is / Not / And / Or /
                                                       -- Lit, on the entity's dimensions (§7.14.8)
            | Line DimIndex [StateIndex]               -- the loop's entity, inside ForEach
            | Sub (all : Bool, list : ListIndex, dim : DimIndex, [StateIndex])
                                                       -- inside ForEach: all (or, all false, any)
                                                       -- entity of the loop entity's own list
                                                       -- `list` (its list index in the entity) is
                                                       -- in one of the states (§7.14.10)
            | Data (list : ListIndex, k : Nat)         -- inside ForEach: the loop's k-th condition
                                                       -- on data (§7.56), either way per entity
Move      ::= (dim : DimIndex, sources : [StateIndex], target : StateIndex)
Stmt      ::= Move Move                                -- inside ForEach: of the loop's entity, a filter
            | Call ActionIndex
            | Line (list : ListIndex, dim : DimIndex, sources : [StateIndex], target : StateIndex)
            | Touch ListIndex                          -- list[key].field := param
            | Append ListIndex | Remove ListIndex
            | ForEach (list : ListIndex, body : [Stmt])
            | If (cond : TagExpr, then : [Stmt], else : [Stmt])
Action    ::= (name : Name, delete : Bool, private : Bool, guard : TagExpr
               body : [Stmt])                          -- as written
Create    ::= (name : Name, start : [StateIndex])      -- one start state per dimension
OwnedList ::= (name : Name, entity : Name, dims : [Dimension], starts : [[StateIndex]])
AggregateDecl::= (name : Name, fields : [Field], dims : [Dimension]
               lists : [OwnedList], creates : [Create], actions : [Action]
               invariants : [(Name, TagExpr)])
Program   ::= (values : [ValueDecl], entities : [EntityDecl]
               aggregates : [AggregateDecl])
```

Elaboration: `implies` becomes `Or (Not a) b`; `no` becomes `Not (Any ..)`;
a missing `requires` block becomes `Lit true`, and its rules become
nested `And`s in order; `where c` becomes an `If` around the
body of its `ForEach`; `else if` is an `else` that holds one `If`; names in
tag expressions, moves and start states are resolved to indices; a
`List<E>` of an aggregate type `E` becomes `List (AggregateRef E)`.
`creates` holds the aggregate's constructors and `actions` its actions and
deletions (`delete` true), each in action order (§7.12.8), named
without the aggregate prefix. A `Create`'s `start` gives every dimension its
start state (§7.12.4). `lists` holds the owned lists in field order, each
with a copy of its entity's dimensions. A body keeps source order; a `Call`
names a private action by its index in `actions` (§7.13.2). Field edits of
the aggregate, supplied fields, parameters and identities are
checked by the front end and are not part of Core v3; they join Core with
expressions. `Touch` stands for a field set or a list field edited by key,
because the entity must exist. An invariant of an entity (§7.14.8) becomes
one invariant per owned list of that entity, after the aggregate's own, in
list order: `(list.name, Each list expr)`. The initial abstract states (§7.6) are the `start`s of `creates`, or
the all-zero state when `creates` is empty, extended as §11.2 says.

11.1 **JSON form.** `entia core <dir>` prints the Core program of an
accepted program (exit 0), or the diagnostics as text (exit 1). Objects use
the field names above (`Field.type` for its type); a `Type` is one of the
strings `"bool" "int" "decimal" "string" "date" "instant"` or an object
`{"list": T}`, `{"option": T}`, `{"valueRef": name}`, `{"entityRef": name}`,
`{"aggregateRef": name}`; a `TagExpr` is `{"is": [d, [s, ...]]}`, `{"not":
e}`, `{"and": [a, b]}`, `{"or": [a, b]}`, `{"lit": b}`, `{"all": [l, d, [s,
...]]}`, `{"any": [l, d, [s, ...]]}`, `{"each": [l, e]}`, `{"line": [d,
[s, ...]]}`, `{"sub": [all, l, d, [s, ...]]}`, `{"data": [l, k]}`, or (run
form only) `{"value": k}`. A `Stmt`
is `{"move": Move}`, `{"call": k}`, `{"line": {"list", "dim", "sources",
"target"}}`, `{"touch": l}`, `{"append": l}`, `{"remove": l}`, `{"forEach":
{"list", "body"}}`, `{"if": {"cond", "then", "else"}}`, or `{"fail":
name}`. An action is `{"name", "delete", "private", "guard", "body"}`.
Indices are 0-based. Values, entities and aggregates appear in file path
order.

An external model checker (`entia --model-checker "<command>" check ...`)
reads this JSON on stdin and prints a JSON array with one object per aggregate,
in order: `{"violations": [{"invariant": i, "start": c, "path": [[k, j],
...]}], "unreachable": [[d, s], ...], "unreachableEntities": [[l, d, s],
...], "dead": [k, ...]}`. `c` indexes the initial states of the lowered
aggregate (§11.2). A path element `[k, j]` is step `j` of action `k` (an
index into `actions` as written). `unreachable` lists the aggregate's own
dimensions only; `unreachableEntities` lists the states `s` of dimension `d`
of the entity of list `l` that no entity is in, in any reachable state;
`dead` lists the public actions none of whose steps is enabled in a
reachable state. `entia` validates the result (indices in range, no private
action, each path a run of enabled steps from the named initial state
ending in a violating state) and renders the diagnostics of §7.8–§7.9 from
it, so both implementations produce identical reports. `proofs/Main.lean`
(`entia-ref`) is the Lean reference implementation of this interface.

11.2 **Lowering.** The step relation, reachability and the model checker
(§7.5–§7.9) are defined on the **lowered aggregate**: an aggregate with
dimensions and flat actions only (a guard and moves), so that the checker
and its proofs need nothing new. Both implementations lower in exactly the
same way (`crates/entia_check/src/lower.rs`; `LAggregate.lower` in
`proofs/Entia/Core/Lines.lean`), and the order below is part of the
definition, because results name steps by number.

*Dimensions.* The aggregate's dimensions come first. Then, per owned list in
order and per tag of its entity, one **count dimension** with the states 0
(none), 1 (one), 2 (many). Tags are numbered with the entity's first
dimension as the most significant digit. A list's **start tags** are the
tags whose state in every dimension is one of the dimension's `start`
states (`OwnedList.starts`, per dimension), in increasing order.

*Expressions.* `All l d S` becomes the conjunction, over the tags whose
state of `d` is not in `S`, of "this count is 0"; `Any l d S` the
disjunction, over the tags whose state is in `S`, of "this count is 1 or
2"; `Each l e` the conjunction, over the tags on which `e` is false, of
"this count is 0"; `Line` outside a `ForEach` reads as false.

*Initial states.* Per constructor, in order, one initial state for every
combination of counts of the lists' start tags (none, one, many; the last
list and, within a list, the last start tag varies fastest), every other
count 0. Without constructors, the one
all-zero state.

*Steps.* A private action has no step; a deletion has one, with its
lowered guard. A public change action has, in order:

1. Its **branch paths**. A top-level `Call` is replaced by the callee's
   guard as a requirement followed by the callee's body, repeatedly
   (§7.13.3). Then one path per way through the `If`s: the `then` branch
   with the condition as a requirement, then the `else` branch with its
   negation; a path that reaches `Fail` is dropped. Earlier members vary
   slowest. Each path starts with the action's own guard.
2. Per path, its **pieces**: one alternative per member, the first member
   varying slowest. A requirement adds a guard; a `Move` a move. `Append`
   has two alternatives per start tag, in tag order, for that tag's count:
   0 becomes 1, or 1 or 2 becomes 2. `Remove` has three per tag, in tag order: the count goes
   from 1 to 0, from 2 to 1, or from 2 to 2. The `Line` and `Touch`
   members of one list are taken together where the first stands: for
   every tag all their sources allow, in tag order, with `t` that tag with
   the targets set, either the requirement "count is 1 or 2" when `t` is
   the same tag, or the three ways to leave the tag (as for `Remove`) times
   the two ways to arrive at `t` (as for `Append`). A `ForEach` has, per
   truth value of the aggregate-level atoms (`Is`, `All`, `Any`, `Each`) in its
   conditions (the first atom varies slowest, true first; the atoms as
   assumed become requirements), per tag its **outcomes**: the tag its
   body gives an entity of that tag, or `Fail`, once for every truth value
   of the `Sub` and `Data` atoms of its conditions (each entity answers
   those on its own lists and data; the assignments in increasing order of
   their bits, the first atom the lowest bit), repeats dropped. Without
   such atoms every tag has
   one outcome. Then the requirement that the count of every tag whose
   outcomes are all `Fail` is 0, and one alternative per combination of
   counts (lexicographic, 0 first) of the **classes**: every outcome of
   every tag that entities move from or to, in tag order and per tag in
   outcome order. A combination where a `Fail` class of a tag that also
   has another outcome has a count above 0 is left out (the action would
   fail). An alternative sets every such tag from the capped sum of its
   classes to the capped sum of the classes that end in it (a `Fail`
   class ends in its own tag).
3. Each piece is one step: its moves in order, and its guard the
   conjunction of its requirements in order. Steps are numbered per action
   from 0.

Owned entities (§7.14), proved in `proofs/Entia/Core/OwnedLines.lean` for
the operations one at a time: `alpha_append`, `LineOp.sim` and `alpha_map`
(append, remove, a move by key and `for each` on real lists are matched by
the operation on capped counts; `for each` exactly), `all_iff` and `any_iff`
(the quantifiers read the counts exactly), `reach_sim` and `safe_transfer`
(a simulation carries safety from the counts to the real lists). Because
the lowered aggregate is an ordinary `AggregateDecl`, `check_sound`,
`check_complete` and `counterexample_valid` apply to it once it is
well-formed. Proved for whole actions in
`proofs/Entia/Core/Lowering.lean` (W1b): the lowered aggregate is
well-formed (`lower_wf`), and it simulates whole actions on real lists of
entity tags, the semantics `TStep` of `proofs/Entia/Core/Tags.lean`: every
constructor gives a lowered initial state (`lower_init`), a lowered
expression reads the counts as the expression reads the lists
(`lower_expr`), and a successful action is a lowered step (`lower_steps`).
The lowering is also tested: against an independent executor of §7.14.7 on
1,500 random aggregates (`crates/entia_check/tests/differential.rs`), Rust
against Lean on the same aggregates and on every conformance case, and by
the audit of §12.7 on every aggregate that a conformance run case or a
random command produces.

Private actions (§7.13), proved in `proofs/Entia/Core/Private.lean` for
bodies of moves and calls (Core v2's `PAction`):
- `fire_perm`, `moves_all_perm`: without a dimension moved twice, the order
  of moves (and so of calls) does not change the step.
- `expand_stable`, `expand_total`: without call cycles, expansion is finite.
- `step_iff`: every step of the flattened aggregate is the expansion of a
  public change action.

Theorem statements (all proved; see `proofs/Entia/Core/StateGraph.lean` and
`proofs/Entia/Core/Check.lean`):
- `step_preserves_wf`: a step from a well-formed abstract state yields a
  well-formed abstract state; `initial_wf`: so is every initial state.
- `check_complete`: an invariant the checker does not report holds in every
  reachable abstract state.
- `check_sound`: if the checker accepts an aggregate, every invariant holds in
  every reachable abstract state.
- `counterexample_valid`: every counterexample the checker returns starts in
  an initial state and is a path of enabled change actions ending in a state
  that violates the named invariant, and no path of declared change actions
  from any initial state reaches a violating state in fewer steps.

11.3 **Run form (W1).** Core v3 leaves out the data that only execution
needs. The **run form** adds it: `entia core <dir> --run` prints, for an
accepted program, `{ "values", "choices", "entities", "aggregates",
"functions", "commands", "invariants", "entityCreates", "entityRules" }`
(`choices`, `commands`, `invariants`, `entityCreates` and `entityRules`
only when there are any) with
`values` and `entities` as in Core, and the shapes (§7.18) listed after
the values, in path order, so that a ValueIndex can name one. It is what the code generator compiles
(§12.5) and what the reference executor reads (§12.7). It is defined
identically in `crates/entia_check/src/run.rs` (Rust, which serializes it)
and `proofs/Entia/Core/Run.lean` (Lean, which gives it its meaning;
since A1 the Lean side still has a `Fail` statement and its `Payload`,
which Rust no longer produces, and the Core v3 lowering keeps `Fail`
likewise; removing them is cleanup); in short:

```
Val      ::= Param ParamIndex | Some ParamIndex         -- Some: wrapped into an Option field
           | Appended ParamIndex | Removed ParamIndex   -- a list field of an entity, edited (§7.14.3)
           | Let LetIndex                               -- A2, §7.12.11: a value the action worked out
           | Each LetIndex                              -- E8, §7.12.13: inside ForEach, the value worked out for the loop's entity
Fill     ::= Param ParamIndex | Carry | CarryOption     -- per field of a move's target state (§7.12.3, §7.12.3.1)
           | Let LetIndex                               -- A2
           | CarryElse LetIndex                         -- A2, §7.12.3.2: the field carried, else the fallback in the slot
           | Each LetIndex | CarryElseEach LetIndex     -- X1b, §7.12.13: inside ForEach, what the loop's option for the entity holds
RStmt    ::= Move (dim, sources, target, fill : [Fill]) -- inside ForEach: of the loop's entity, a filter
           | Set (field, value : Val)                   -- inside ForEach / At: a field of the entity
           | Append (field, param) | Remove (field, param)      -- a list that is not owned
           | Add (list, param) | Drop (list, key : ParamIndex, guard : TagExpr, deletion, rules : [Guard])  -- an owned list; guard: the
                                                        -- entity's deletion, rules one by one; a rule read on the entity is Value slot (§7.25.2)
           | At (list, key : ParamIndex, change : RStmt)        -- change is a Move or a Set
           | ForEach (list, body : [RStmt], values? : [(slot : LetIndex, value : Expr)], loop : Nat)  -- values: E8, §7.12.13; per entity of the list before the step, Param 0 the entity; loop: the loop's number at any depth, its list for a loop over an owned list of the aggregate (X1b)
           | If (cond : TagExpr, then : [RStmt], else : [RStmt])  -- the one `if` (§7.7.1): with data, its tests of states beside its
                                                        -- part on data, Value slot outside a loop, Data (list, slot) inside ForEach (§7.56.3)
           | Let (slot : LetIndex, value : Expr)        -- A2, §7.12.11: worked out before any change
RAction  ::= (name, params : [Field], delete : Bool, guards : [Guard], rules? : [Expr], body : [RStmt], reads? : [StateRead], checks? : [MoveCheck])
StateRead ::= (dim : DimIndex, states : [(FieldIndex, isOption : Bool)?], unwrap : Bool)   -- A2, §7.12.12: per state of the dimension
MoveCheck ::= (dim : DimIndex, sources : [StateIndex], target : StateIndex)                -- A2, §7.12.12: checked after the guards, before the values
Guard    ::= (name, action?, cond : TagExpr)  -- the one kind of rule (§7.7.1): a rule on states is its tests; a rule that
                                             -- reads data is Value k, the Bool that rules[k] of the action or
                                             -- constructor comes to before the step (§12.3 step 1)
RCreate  ::= (name, params : [Field], fields : [Val], start : [(state, fields : [ParamIndex])],
              guards? : [Guard], rules? : [Expr], lets? : [Expr],  -- D2, §7.25.1: each guard is Value k; let k is
                                                     -- Val Let k, and ParamIndex params + k in start
              path? : [LetIndex], next? : [CreateIndex])  -- X1b-2, §7.57: a return of a constructor with `if`
RAggregate ::= (name, fields, dims, lists : [FieldIndex], creates : [RCreate], actions : [RAction],
                rules : [DataRule], steps : [ProofStep],                                   -- V1, §7.44
                reachable? : [[StateIndex]])     -- V1b: the reachable own-state tuples, one per dims
EntityRules ::= (entity : EntityIndex, rules : [DataRule], creates : [RCreate], steps : [ProofStep])  -- V2a, §7.45:
                                                 -- creates have guards only; Param k of a rule: field k of the entity
DataRule ::= (name, tests : [TagExpr], expr : Expr)       -- Param k: field k; after the fields, one Bool per test
RuleAt   ::= (rule : RuleIndex, args : [Expr])
ProofStep ::= (action : name, create : Bool, params : [Field], requires : [Expr], holds : [RuleAt],
               letTypes : [Ty], body : [FnStmt], ok : LetIndex, goals : [RuleAt],          -- V1, §7.44.3
               entityHolds? : [EntityRuleAt], entityGoals? : [EntityRuleAt])               -- §7.45.3, PLAN step 4
EntityRuleAt ::= (entity : EntityIndex, rule : RuleIndex, path : [ListIndex], list : Expr)   -- the rule for
                                                 -- every entity of `list` (the first list of `path`) and down the rest of `path`
Expr     ::= Bool b | Int n | Text s                    -- X1, §7.17; Text: String, Date, Instant
           | Dec s                                      -- a Decimal, digits as written
           | None (of : Ty) | Some Expr                 -- of: the option's inner type
           | List (element : Ty, items : [Expr])
           | Record (value : ValueIndex, fields : [Expr])              -- in declaration order
           | With (base : Expr, fields : [(FieldIndex, Expr)])
           | Field (of : Expr, field : FieldIndex)
           | AggregateField (of : Expr, aggregate, field : FieldIndex)   -- §7.28.2, A2: a field of an aggregate
           | At (site, of : Expr)                       -- X3, §7.19.3: means `of`; a place with obligations
           | Shape (of : Expr, shape : ValueIndex, fields : [FieldIndex])  -- X2, §7.18.5: `of`'s fields, as the shape
           | Param ParamIndex | Let LetIndex
           | Call (function : FunctionIndex, args : [Expr])
           | Neg (dec : Bool, of : Expr)
           | Arith (op : add | sub | mul, dec : Bool, left, right : Expr)
           | Order (op : lt | le | gt | ge, dec : Bool, left, right : Expr)
           | Equal (ty : Ty, left, right : Expr) | Not Expr
           | And (left, right) | Or (left, right) | Implies (left, right)
           | Remainder (left, right)                    -- U1, §7.26.7; called only with right > 0
           | IsInt Expr | ToInt Expr                    -- U2, §7.27.2; ToInt only where IsInt holds
           | IsNone Expr | Held Expr                    -- U2, §7.27.3-4; Held: what the option holds
           | Case (choice : ChoiceIndex, case : CaseIndex, of : Expr)  -- C1, §7.29.4: the choice holding `of`
           | CaseOf (of : Expr, case : CaseIndex)       -- C1, §7.29.5: what the choice holds, inside `is Case`
           | EntityField (of : Expr, entity, field : FieldIndex)        -- V2b, §7.45.8: a field of an entity
           | EntityState (of : Expr, entity, dim)       -- V2b, §7.45.9, steps and loop values (§7.12.13): the state the entity is in
           | EntityWith (of : Expr, entity, fields : [(FieldIndex, Expr)])   -- steps only; Param 0 inside is the entity before the step
           | EntityMove (of : Expr, entity, dim, target)   -- steps only: into a state without fields
           | ListFind (of : Expr, element : Ty, field : FieldIndex | null, key : Expr)   -- steps and the rules of a drop (§7.25.2): position from 0 of the first item whose `field` (null: the item itself) is key, -1 when none
           | ListUpdate (of : Expr, position : Expr, item : Expr)   -- steps only; Param 0 in item is the old item, the others one further on
           | ListRemoveAt (of : Expr, position : Expr) | ListMap (of : Expr, item : Expr)   -- steps only; Param 0 in item is the item
           | ListAll (element : Ty, of : Expr, item : Expr)   -- steps only: item true for every item; Param 0 in item is the item
           | Choose (cond, then, otherwise : Expr)      -- steps and loop values (§7.12.13)
Function ::= (name, params : [Field], result : Ty, requires : [(name, expr : Expr)], letTypes : [Ty], body : [FnStmt], commits : [Name])   -- commits: K1, §7.32.2, only for a command, omitted when empty
FnStmt   ::= Let (slot : LetIndex, value : Expr)            -- X4, §7.17.2; slots are numbered in the order the lets, vars and loops are written; an assignment is a Let on the var's slot
           | For (slot : LetIndex, from, to : Expr, invariants : [(name, expr : Expr)], body : [FnStmt])   -- X5; invariants omitted when empty, not run; a loop over a list's items (L8, §7.17.2) is a For from 0 to the count less one whose body starts with a Let of ListAt
           | If (cond : Expr, then : [FnStmt], otherwise : [FnStmt])   -- `otherwise` is empty without an `else`
           | Return Expr
           | Write Expr | Ask (slot : LetIndex, question : Expr) | Stop   -- U1/U2, §7.26.4: only in a command; Stop is `return` without a value
           | Match (of : Expr, arms : [[FnStmt]])          -- C1, §7.29.5: one block per case, in the order of the choice's declaration
           | Defer FnStmt                                 -- K1, §7.32.3: a Write whose text is computed here and written after the command ended well
           | Create (slot : LetIndex, aggregate, create, args : [Expr])   -- §7.16.2: a constructor of an aggregate
           | Make (slot : LetIndex, entity, create, args : [Expr])        -- §7.54.2: a constructor of an entity, in entityCreates
           | Act (slot : LetIndex, aggregate, action, args : [Expr])      -- §7.16.2: an action or a deletion on the aggregate in slot
Choice   ::= (name, cases : [Ty])                       -- C1, §7.29.8: listed in `choices`, in path order; a Ty may be { "choice": name }
Command  ::= (name, params : [BoundaryParam], uses : [Name], letTypes : [Ty], body : [FnStmt])   -- §7.16, §7.26: every command the run form carries (§7.28.8)
BoundaryParam ::= (name, typeName, base : int | string | bool, rules : [(name, expr : Expr)])   -- §7.26.6: rules base-most refinement first; Param 0 is the value
Invariant::= (value : ValueIndex, name, expr : Expr)   -- X3, §7.19.1; Param k is the value's field k
```

An `Expr` is what the checker made of an expression (§7.17.5): every
literal has its type, a value given for an option is wrapped in `Some`,
names are indices, `/=` is `Not (Equal ...)`, and `dec` says that an
operator works on `Decimal`. `Let k` is the value of the function's let
`k`; `lets[k]` may use the parameters and the lets before it. In an
action's `Expr` (A2, §7.12.11), `Param 0` is the aggregate before the step,
`Param k+1` the action's parameter `k`, the parameters after those the
fields of states it reads (`reads`, §7.12.12), and `AggregateField (of, aggregate,
field)` reads a field of it; a `Val` or `Fill` `Param k` stays the
parameter `k`.

`actions` holds only the public actions and deletions, each as its
**expansion** (§7.13.3): calls are replaced by their callees' bodies with
the callee's parameters replaced by the caller's, and `guards` lists the
`when` of the action and of every callee, in expansion order. A `Lit` is
typed by the parameter it is given for: `Text` is a `String`, `Decimal`,
`Date` or `Instant`; `Record` gives the fields of a value or entity in
declaration order; a literal for an `Option<T>` parameter is `None` or
`Some`.

**Proof steps (V1, §7.44.3).** An aggregate with invariants that read
data has them as `rules` and has one `ProofStep` per constructor, then
per constructor that leaves the identity out, then per change action.
A step is read like a function without a result: for all values of
`params` for which every expression of `requires` is true and every
rule of `holds` is true of its arguments, after `body` either let slot
`ok` is false or every rule of `goals` is true of its arguments.

- *Constructor:* `params` are the constructor's (then the identity, for
  one that leaves it out); `body` sets `ok`; the arguments of `goals` are
  the parameters the fields are set from, and each test is read with the
  start states as literals.
- *Change action:* `params` are those of the action's values (the
  aggregate before the step, the action's parameters, its tests of
  states and the fields of states it reads, §7.12.11), then per
  dimension an `Int`, the state it is in before the step, then
  parameters of which nothing is known (`#unknown`). `requires`: each
  dimension is in one of its states; each test of states the action
  reads equals the test on those `Int`s; every guard as an expression,
  its tests of states on those `Int`s and its part on data `Value k` the
  expression `rules[k]`; every invariant over the aggregate's own
  states; last (V1b), when the aggregate has `reachable`, the test that
  the `Int`s are one of its tuples (an `or` of `and`s of `d is s`, in
  the listed order). `reachable` is written by `entia build` and
  `entia check` after the model checker, sorted and without repeats; the
  Lean audit checks that every tuple it reaches itself is listed.
  `holds`: every rule on the fields before the step. `body`:
  `ok := true`; one slot per field and one per dimension (after the
  action's own let slots and `ok`) set to what they are before the step;
  then the action's body, where a `Let` is itself, an `If` tests the
  `Int`s and reads its part on data `Value k` as `let k = true`, a `Move` is `ok := ok and <the dimension is
  in a source>` and its slot set to the target, a `Set` and an `Append`
  on a list of values set the field's slot, a change of an owned list
  sets it as §7.45.9 says, and every other change sets the slot of the
  field it changes to an `#unknown` parameter. `goals`:
  every rule on the slots. In a condition each test over an owned list
  (`all`, `any`, `each`) is one more `#unknown` `Bool`, the first of equal
  tests standing for all; a condition the step cannot otherwise say is
  one `#unknown` `Bool`.

11.4 **Levels** (E7a, §7.14.10). `Program` gets `levels : [AggregateDecl]`,
one per entity that owns lists of entities, in file path order, written
only when there is one. A level's `dims` are the entity's, its `lists` the
entity's owned lists, its `creates` the entity's constructors (with their
start states; without constructors, the first `start` states as for an
aggregate), and its `invariants` the entity's invariants that read its own
lists (with `All` / `Any` on them). Its `actions` are, in the order of the
aggregates and their actions (§7.12.8), and per data variant, branch path
of the action outside the entity, and place that reaches one entity of
this type: by identity, the moves of the entity (`Move`, a requirement),
`Line` / `Touch` / `Append` / `Remove` on its lists; in a `for each` on
it, its body with each move `m` as `If (Is m.dim m.sources) [Move m]`,
its nested `for each` as `ForEach`, and every atom that reads outside the
entity replaced by `Lit` once per way of choosing them. Each is named
`Aggregate.action`, with guard `Lit true`, not private and not a
deletion. The aggregate's own Core is unchanged except that a member by
identity that changes something below the entity is `Touch` of its list,
and a nested `for each` is left out. An external model checker answers one
result per aggregate, then one per level. With the run form (§11.3) of the
program's aggregates as `run` next to `levels`, the reference checker first checks
that each level **covers** the program (E7c): every body Lean works out
from the run form (by identity: the group of members along one chain of
`list[key]` steps per branch path; in a `for each`: the body on one
entity, per way of choosing what it reads outside the entity) is the body
of one of the level's actions. A level that misses one is reported on
stderr and exits 3.

## 12. Running a command (W1)

12.1 **Commands of the tool.** `entia run [<dir>] [<command>] [--trace]
[--compact]` checks the program as `entia check` does; when it is rejected
it prints the diagnostics and exits with 1. Otherwise it compiles the
program (§12.5), runs the named command and prints its **result** (§12.4)
as JSON, indented unless `--compact`. Exit code 0 when the command's result
is `ok`, 1 when it is `failed`, 2 on usage errors, I/O errors and a command
name the program does not have. With one argument, it is the folder when it
names a folder, otherwise a command of the program in the current folder.
Without a command, an accepted program's commands are listed and the exit
code is 2. `entia build [<dir>] [-o <file>]` writes the compiled module
(default `<name>.wasm` in the current folder, `<name>` being the program's
folder name) for an accepted program; any host with WebAssembly GC can run
it (§12.5); before `wrote <file>` it prints what the build takes on
faith (§7.59). `entia build` and `entia run` on a folder with no `.entia`
files exit with 2. A program that declares deployables is built and run
as §13.3 says.

12.1.1 **What the tool is doing** (2026-12-21). While `entia check`,
`entia build` and `entia run` work, they show on stderr one line saying
what they do and how long they have worked so far, written over as the
work goes on: `Checking`, `Checking the states`, `Working out the
constants`, `Proving 12 of 40` (the declarations whose proofs are done,
of all), `Re-checking the proofs with Lean` (`--certify`), `Compiling`,
each followed by `... 2.4 s`. The time keeps counting while one long step
works. The line is taken away before anything else is printed: the
diagnostics, the report, the result, `wrote <file>`, or the first thing a
command writes or asks; so what the tool prints is the same
with or without it. The line is shown only when stderr is a terminal;
`ENTIA_PROGRESS=always` shows it anyway, `ENTIA_PROGRESS=never` never
does. Ctrl+C stops the tool at once at any point, proofs included: the
solver does not catch it.

The proofs of the declarations run on up to eight processors at once,
each with a solver of its own and its budget of steps (§7.19.4), so what
is proved, the diagnostics and their order are the same as one at a time;
only the backstop on time (far above what a proof within its budget
takes) could be reached sooner on a busy machine. `entia build` and `entia run` compile the program as the
check left it (its constants worked out once, §7.42.6.2), not again.

12.2 **A command run.** A run starts with no aggregates and the
command's arguments (§7.26.6). The body runs in order (§7.16, §7.26.4);
its calls of constructors, actions and deletions (§7.16.2) run so:

- `let x := Aggregate.name(args)` works the arguments out and runs the
  constructor (§7.25.1): its rules, then its values, then the aggregate is
  made with every field, the identity among them, and every dimension in
  the start state the constructor names; then every identity of the
  entities it holds is checked unique for each entity type (§7.54.4). A
  failure ends the command. `let x := Entity.name(args)` makes an entity
  the same way.
- `x.name(args)` runs the action on the aggregate `x` holds (§12.3). When
  it succeeds, its result replaces the aggregate, or, for a deletion,
  the aggregate is gone.

Each call of a constructor, an action or a deletion, of the command or of
a command it calls (§7.52), is a **step**, numbered from 1 in the order
the steps run. When a step fails, the command ends at once, its result is
`failed`, and **nothing is kept**: a command is all or nothing; nothing
is stored and no deferred call runs (§7.32.3).

12.3 **Running an action** (refines §7.12.5, §7.14, §7.15). An action runs
on an aggregate `a`, the state before the step, with its arguments. Every
condition, every source of a move and every carried field is read from
`a`; the changes build the result. The action's expansion (§7.13.3) is
followed in order, and the first thing that fails decides the failure:

1. The guards of the expansion: the parts on data of its rules (`rules`,
   §7.7.1, §7.12.11) are worked out first, each a `Bool`; a failure while
   working one out (`Overflow`, `TooDeep`, §12.8) is the action's failure.
   Then each rule is read, its `Value k` the `Bool` of `rules[k]`; when
   one is false, `NotEnabled`, listing every false rule (§7.15.1).
2. The values (A2, §7.12.11): first the moves of a dimension whose state's
   fields the values read (§7.12.12), each `NotEnabled` when the dimension
   is not in its sources; then every `let` and every expression after `:=`
   along the way the conditions choose, in the order written, each read on
   `a`; an `if` takes its branch by its condition, its part on data the
   value worked out before it; a drop works out each rule of its deletion
   that is read on the entity, on the entity its keys name in `a`
   (§7.25.2). A
   `for each` with values (§7.12.13) works each of them out for every
   entity of `a`'s list that the loop's `where` and the tests of states
   on the way to the value let through, in list order, where the loop is
   written. A failure while working one out is the action's failure.
3. Each member of the expanded body, in order:
   - `d: S to T { ... }`: when `a`'s state of `d` is not in `S`,
     `NotEnabled`. Otherwise `d` becomes `T`, its fields taken from the
     arguments, or carried from `a`'s state of `d` (§7.12.3), as an
     option where §7.12.3.1 says so.
   - `f := p` sets the field (to the value worked out in step 2 for an
     expression); when `f` is an `Option<T>` and `p` a `T`, the
     option holds `p`. `f.append(p)` adds `p` at the end of the list.
     `f.remove(p)` removes the first element equal to `p` (§12.3.1); when
     no element is equal, the list stays as it is.
   - `list[k]...`: when `a`'s list has no entity with key `k`, `NotFound {
     key }`. Through an entity's own list (`lines[l].parcels[p]...`,
     §7.14.10) this repeats one level down, on the entity as it was in
     `a`; `append`, `drop` and `for each` on an entity's own list work as
     on the aggregate's. A move of that entity fails with `NotEnabled` like a move of
     the aggregate; a field of it is set, and a list field of it is edited
     with `append` or `remove`, like a field of the aggregate.
   - `list.append(e)`: when `a`'s list has an entity with `e`'s key,
     `DuplicateKey { key }`; otherwise `e` is added at the end.
     `list.remove(list[k].d())`: `NotFound { key }`; `NotEnabled` when
     the deletion `d`'s rules do not hold for that entity; otherwise the
     entity is removed and the others keep their order.
   - `for each x in list`: the entities of `a`'s list in list order, each
     with the loop's members in order. A move is a filter (§7.14.4): an
     entity whose state is not in the sources is left alone. A list edit
     reads the entity's list in `a`. A field given an expression gets the
     value step 2 worked out for that entity (§7.12.13).
   - `if`: the branch of the first condition that holds on `a` (and on the
     loop's entity), or the `else`; for an `if` on data, the branch step 2
     took.
4. When nothing failed and an owned list of the result has an entity
   whose identity an entity of an earlier owned list of the same entity
   type has too (§7.14.1), `DuplicateKey { key }`: the lists in field
   order, for each the earlier lists of its type in field order, then its
   entities in list order; the first such identity is the key. So two
   appends to two lists with one identity fail, and an entity removed from
   one list may have its identity appended to another in the same action.
   Then, when an entity owns entities (§7.14.10), every entity of the
   result is visited depth first (the lists in field order, each list in
   order, an entity before the entities it owns); the first whose identity
   an earlier visited entity of its type has is `DuplicateKey { key }`.
   Otherwise, the result replaces `a`. A deletion has only
   step 1.

A failed action changes nothing (§7.15). Which failure is reported when
several would apply follows from the order above.

This section is `exec` in `proofs/Entia/Core/Run.lean`, the reference
executor (§12.7), with steps 1 and 2 for data in `prepare` of
`proofs/Entia/Core/ActionData.lean`: it turns an action that works values
out into a plain one whose rules have their parts on data filled in with
the `Bool`s they came to and
whose values are extra arguments, so what is proved of `exec` holds of
every action (`execD_plain`: an action without data runs as before). What is stated about it, in
`proofs/Entia/Core/RunProofs.lean`:

- `fail_unchanged` (proved, `proofs/Entia/Core/Commands.lean`): when a
  command's body fails, its run ends with that failure and nothing else:
  no aggregate is kept and no deferred write happens; `fail_unchanged_act`:
  an action that fails gives its failure to the statement and no let
  slots; `result_unchanged` and `resultOf_failed`: the aggregates of the
  result (§12.4, `runResult`) are none when the run did not end well.
- `exec_preserves_wf` (proved): a successful action turns a well-formed
  aggregate (every state one its declaration has, the keys of every owned
  list distinct, and no key in two owned lists of one entity type) into a
  well-formed aggregate.
- `exec_tags` (proved): a successful action does to the tags and to the
  entities of the owned lists exactly what its body as written says
  (`proofs/Entia/Core/Tags.lean`: the action on real lists of entity tags,
  without data); data decides only which entity a key names.
- `exec_abstracts` (proved): a successful action is a step of the checked
  state graph (§7.5, §11.2). `run_safe` (proved): when the checker accepts
  an aggregate, no aggregate made by a constructor and changed by
  successful actions breaks an invariant. Both follow from `exec_tags` and
  the theorems of §11.2 (`Lowering.lean`); the audit of §12.7 tests them
  again on every run of the conformance suite and of the differential
  test. Not yet stated (PLAN.md W1b): that every aggregate in the result of
  a command is such an aggregate, and that the run form with its data
  erased is the Core aggregate the checker was given; the audit checks the
  second on every run.

- `levels_safe` (proved, E7c, `proofs/Entia/Core/LevelRun.lean`): when
  the checker accepts the level of an entity type and the level covers
  every action of the program (`covers`, checked by the audit, §11.4),
  then in every aggregate made by a constructor and changed by successful
  actions, every entity of that type at any depth satisfies the level's
  invariants. One step on one entity is a step of its level
  (`loop_step`, `own_step`, `LevelSound.lean`); the changes along one
  chain of keys are one group (`bykey_good`), a loop body runs on every
  depth of nested loops (`loop_good`), and an action runs one branch path
  (`path_exists`).

The theorems assume what the front end guarantees (`RStmt.Ok`, `RunOk`,
`RAggregate.Checked`; for levels `PathOk`, `LevelOk`): `E0222` and `E0234`
along the branch path taken (at every depth for levels), owned lists that
are distinct fields and never assigned, keys that are never assigned, and
entities that are new where they are appended (for levels: made by a
constructor, so in one of the level's start states, with new entities
below).

12.3.1 **Equality.** `Bool` and `Int` are equal by value; `String`, `Date`
and `Instant` by their text; `Decimal` by numeric value (`12.50` equals
`12.5`); a value when all its fields are equal; lists element by element;
options when both are `none` or both hold equal values; references and
identities when their bases are equal. Keys are compared the same way.

12.4 **The result** is one JSON object. Members appear in the order given
here.

```json
{
  "command": "demoOrder",
  "result": "ok",
  "aggregates": [
    {
      "aggregate": "Order",
      "number": "A-1001",
      "lines": [
        { "lineId": "L1", "quantity": 3, "status": { "state": "Picked" } }
      ],
      "lifecycle": { "state": "Confirmed", "confirmedAt": "2026-11-30T10:00:00Z" }
    }
  ]
}
```

- `command` is the command's name.
- `result` is `"ok"` or `"failed"`.
- `failure`, only when failed: `{ "step", "action", "name", "fields",
  "broken" }`: for a failed call, the number of its step (§12.2) and its
  dotted name (`Order.ship`); then the failure's name and its payload
  (`fields` is absent when the failure has none; `NotFound` and
  `DuplicateKey` have `key`; `broken` lists the broken rules of
  `NotEnabled`, §7.15.1). A failure that no call gave (`Overflow` in an
  expression, `EndOfInput`, `BrokenInvariant`) has no `step` and
  `action`.
- `trace`, only with `--trace`: one object per step that ran, `{ "step",
  "action", "aggregate" }` with the aggregate as it is after the step,
  `{ "step", "action", "entity" }` with the entity an entity's constructor
  made, or `{ "step", "action", "deleted": identity }` for a deletion,
  with the identity of the aggregate that is gone. A failed command keeps
  the trace up to the failing step.
- `aggregates`: the aggregates the command holds at the end that no store
  was given: those its own `let`s got from a constructor or from
  `withIdentity`, that were not given to `insert` and not deleted, in the
  order of the lets; an `Unidentified<...>` without its identity (§7.34).
  Per `let`, that is the aggregate it holds at the end: a `let` inside a
  loop holds what its last round made, so an aggregate an earlier round
  made, and did not give to a store, is in no result (open in PLAN.md
  item 2). Empty when the command failed. **[Lean: which aggregates these
  are is `Effects.runResult` (`proofs/Entia/Core/Commands.lean`): the
  slots each constructor or action of the command that runs wrote, with
  what they hold last; `result_unchanged` and `resultOf_failed`: none
  when the command did not end well.]**

The result is printed when the command failed, when `aggregates` is not
empty, or with `--trace` (§7.26.6). A command that ended well, holds no
such aggregate and was not traced prints nothing more than its own text.

An aggregate is an object with `aggregate` (its type's name), then
its fields in declaration order (the identity among them, §7.36), then its dimensions in declaration order.
An entity and a value are objects with their fields in order, an entity
then its dimensions. A dimension is `{ "state": Name, ...the state's
fields }`. `Int` is a JSON number, `Bool` a JSON boolean, `String`, `Date`
and `Instant` JSON strings; a `Decimal` is a JSON string with the digits as
written (`"12.50"`), so that no host rounds it; `none` is `null` and an
option that holds a value is that value; a list is an array; a reference or
an identity is its base, the identity of its aggregate (`"customer1"`). So an option that
holds `none` (in an `Option<Option<T>>`) prints as `null` too. In a string,
`"` and `\` are written `\"` and `\\`, newline, tab and carriage return
`\n`, `\t` and `\r`, any other character below U+0020 `\u00XX` with
lowercase hex digits, and every other character as itself.

12.5 **The compiled module.** One WebAssembly module per program, using
the garbage collection proposal (struct and array types); it imports only
the host functions of the effects its commands use (§7.26.6). It exports
`memory` and, per command, a function with the command's name of type
`(trace: i32) -> i32`. Calling it runs the command and returns 0 when
there is nothing to print (§12.4), and otherwise the length in bytes of
the UTF-8 JSON result, which then lies in `memory` from address 0. Each
call is a fresh run.

How Entia data is represented (not normative for hosts, which see only
the JSON):

| Entia | WebAssembly |
|---|---|
| `Bool` | `i32` |
| `Int` | `i64` (a reference or an identity is its base) |
| `String`, `Decimal`, `Date`, `Instant` | `(ref $bytes)`, an `array (mut i8)` of UTF-8 text |
| a value | a struct with one immutable field per field |
| an aggregate | a struct: the fields, one reference per dimension |
| an entity | a struct: the fields, one reference per dimension |
| a dimension | an empty struct type with one final subtype per state, which holds that state's fields; `is` is `ref.test` |
| `List<T>` | an array of `T` (never changed after it is built) |
| `Option<T>` | a nullable reference to `T`; for `Bool`, `Int` and a nested option, a nullable reference to a box |

A action or deletion is a function from the aggregate and the
arguments to the new aggregate or null (a deletion: to 1 or 0); a
constructor a function from the arguments to the aggregate. Nothing is
changed in place: an action builds new structs and arrays, so a failed
action leaves no trace. The failure is left in a global. The JSON text is
written by generated code. `entia run` executes the module in Wasmtime
inside the `entia` binary; the same module runs in other engines with
WebAssembly GC (tested with Node 22).

12.6 **Limits.** Since A2, arithmetic in an action (§7.12.11) can
overflow, which fails the action with `Overflow` (§12.3, step 1 or 2). A
reference to an aggregate that a later step deletes stays as it is
(§7.12.7), also when a store's `delete` took it out (§7.28.3).

12.7 **A second executor (W1b).** `entia --executor "<command>" run <dir>
<command> [--trace] [--compact] [<argument>...]` checks the program as
§12.1 says and then runs the command with an external executor instead
of the compiled module: `<command> run <name> [--trace] [--compact]
[--arguments <argument>...]` gets, as the first line of its stdin, the
run form (§11.3) as compact JSON with one more member per aggregate,
`"invariants"` as in Core (§11.1), and the rest of its stdin is what the
command reads; it writes to stdout as the console host does (§7.26.6),
the result included, and exits with 0 when the command ended and 1 when
it failed. `entia` copies its own stdin to the executor's as it comes
and takes over its exit code. `proofs/Main.lean` (`entia-ref run`) is the
reference executor: it runs `Entia.Effects.runResult` (the command's
run, `runCommand`, and which aggregates its result names, §12.4) with the
operations on its own terminal and the statements about aggregates and
entities of `Entia.Run.aggStep` (`proofs/Entia/Core/Commands.lean`, on
top of `exec` and `execD`, §12.3). Reading JSON and printing (the trace,
and the aggregates as JSON) are not part of the verified definitions. A command the run form does not carry
(§7.28.8) is not given to an external executor. A function without
parameters runs as `<command> run <name>` (§12.8).

With `entia --audit --executor ...` the executor is started with `--audit`
before `run` and also checks the run against the model checker's state
graph (§12.3): the Lean checker accepts every aggregate as the run form has
it; every aggregate a constructor makes is an initial state of the lowered
aggregate (§11.2); every successful change action is a step of it, taken
by one of that action's own flat actions; every invariant holds on every
aggregate produced, and its lowered form reads the counts the same; every
invariant that reads data holds on every entity a constructor makes, at
any depth. A run that contradicts one of these prints what it found on
stderr and exits with 3.

The conformance suite runs every run case on both executors, with the
audit; `crates/entia_cli/tests/run_differential.rs` does the same for
random programs and commands.

12.8 **Running a function (X1).** `entia run [<dir>] <name>` also takes
the name of a function without parameters; commands and functions share
one set of names (§7.17.1). Without a name, the list that is printed names
the commands and then the functions without parameters. Naming a function
that has parameters exits with 2. The compiled module exports each
function without parameters under its name, like a command (§12.5); the
`trace` argument is ignored.

The statements of the body run in order (§7.17.2): a `let`, a `var` and
an assignment evaluate their expression, which the name then is; an `if`
evaluates its condition and runs its block when it is true, or the block
of its `else`, if any, when it is false; a `for each` evaluates `first`
and then `last`, once, and runs its block once for every integer from
`first` to `last`, both included, in order, with the loop's name being
that integer (no round when `last` is below `first`); a `return`
evaluates its expression, which is the result of the function, and
nothing more runs. Each expression is evaluated as §7.17.3 says:

- A literal is its value. An Integer read as a `Decimal` is that number
  with the digits as written.
- `Name { ... }` is the value with the given fields; `a with { ... }` is
  `a` with the named fields replaced; `a.field` reads the field; `[a, b]`
  is the list of its elements; a value given where an `Option<T>` is
  expected is the option that holds it; an argument for a shape parameter
  is the fields the shape lists (§7.18.5).
- On `Int`, `+`, `-`, `*` and negation are those of the integers; when the
  result is below -9223372036854775808 or above 9223372036854775807 the
  evaluation fails with `Overflow`. `<`, `<=`, `>`, `>=` are the order of
  the integers.
- A `Decimal` is a whole number of units of its last digit: `12.50` is
  1250 units at **scale** 2 (the number of digits after the point), and
  `-0.5` is -5 units at scale 1. `a + b` and `a - b` first bring both
  sides to the larger of the two scales (multiplying the units of the
  other by a power of ten) and then add or subtract the units; the result
  has that scale, so `1.50 + 1.5` is `3.00`. `a * b` multiplies the units
  and adds the scales, so `1.5 * 1.5` is `2.25`. Negation negates the
  units. `<`, `<=`, `>`, `>=` bring both sides to the larger scale and
  compare the units. Every number of units in these steps (of an operand,
  of an operand brought to the larger scale, of the result) must be within
  the `Int` range, otherwise the evaluation fails with `Overflow`: decimal
  arithmetic is exact for up to 18 digits. A result is written with its
  scale's digits after the point, at least one digit before it, and `-`
  in front when it is below zero (`-0.50`); zero has no sign.
- `=` is §12.3.1 and `/=` its negation.
- `a and b` is false when `a` is false, otherwise `b`; `a or b` is true
  when `a` is true, otherwise `b`; `a implies b` is true when `a` is false,
  otherwise `b`. The right side is not evaluated when the left side
  decides.
- A call evaluates its arguments and then the function's body with them.
  Calls nest at most 1000 deep, the function that is run being the
  first: a call that would be the 1001st fails with `TooDeep` (X4).

Except for the right sides just named, every part of an expression is
evaluated, and a failure anywhere is the failure of the whole run. The
order of evaluation cannot be observed otherwise.

The result is one JSON object, members in this order:

```json
{ "function": "demoMoney", "result": "ok", "value": { "amount": "112.50", "currency": "SEK" } }
```

`result` is `"ok"` or `"failed"`; `value`, only when ok, is the function's
value written as §12.4 says; `failure`, only when failed, is `{ "name":
"Overflow" }` or `{ "name": "TooDeep" }`. (The reference evaluator also
has `Unproved`, for a rule of `remainder`, `toInt` or an option's value
that does not hold, and `Stuck`, for an expression that breaks the typing
rules; the checker and the prover accept no program that reaches either.) The exit code is 0 when ok and 1 when failed.

With `--executor` (§12.7) the function is run by the external executor:
the run form has the program's functions (§11.3), and `entia-ref run
<name>` runs `Entia.Run.runFunction` of `proofs/Entia/Core/Expr.lean`. The
audit has nothing to add for a function: no aggregate is involved.

Limits of this milestone: functions are not called from actions or
commands; there is no order on text and dates, no division or rounding,
no conditional expression, no loop over a list, and no operations on
lists or options beyond building and comparing them.

**[Lean]** `proofs/Entia/Core/Expr.lean` defines the expressions of the
run form and their evaluation, and proves: `arith_exact` (an arithmetic
step on `Int` that succeeds gives the integer result, in range; one that
fails is out of range), `with_same` and `with_other` (after `a with { f := v }`,
`.f` reads `v` and every other field reads as in `a`), `with_length`
(`with` keeps the number of fields), and `and_short`, `or_short`,
`implies_short` (the right side does not matter, also when it fails, once
the left side decides). For statements (X4) it defines `Block` and
`evalBlock` and proves `if_true`, `if_false` (an `if` whose block returns
gives that value, what follows is not run), `if_skipped` (an `if` without
`else` whose condition is false goes on with what follows), `slot_read`
(a let is read back) and `call_too_deep` (no depth left is `TooDeep`);
for X5, `if_falls_through` (a block that does not return hands what it
assigned to what follows), `loop_empty` (no round when the last number is
below the first), `loop_round` and `loop_returns` (a round is followed by
the next with the next integer, and a round that returns ends the loop).
Not stated yet: that a function with a measure (§7.19.6) never reaches
`TooDeep` by running forever, which is what the measure is for (PLAN.md
X4); and that the decimal steps compute the exact product and
sum of the numbers the texts denote (PLAN.md X1).

**[Lean] Type soundness (PLAN.md 0.6).** `proofs/Entia/Core/Types.lean`
states the typing rules of §7.17.5 for the run form (§11.3): `HasTy` (a
value has a type), `ExprTy` (an expression has a type, reading a let only
where it is set on every path), `BlockTy` (a body's lets and assignments
keep their slot's type, conditions are `Bool`, loop ends are `Int`, every
`return` has the result type), `Returns` (the body returns on every path,
§7.17.2) and `ProgramTy` (every function is well-typed for its
signature). It proves **type soundness**, `type_soundness`: in a
well-typed program, a call of a function on arguments of its parameter
types, at any depth allowed for calls, either gives a value of its result
type or fails with `Overflow`, `TooDeep` or `Unproved`; it never gets
stuck (`never_stuck`; for whole runs `run_sound`; for expressions and
blocks `eval_sound` and `block_sound`). `Unproved` is the failure of a
rule that the facts of the path or the prover give, not the types:
`remainder(a, b)` with `b <= 0`, `toInt` of a text that is not a whole
number, what a `none` holds (§7.26.7, §7.27), what a choice holds as a
case it does not hold (§7.29.5, the arm of a `when`); the checker and the
prover refuse a program where it could happen (`E0311`), and that they are
right is VC soundness (VERIFICATION.md §7). Choices are covered: a choice
value holds one of its cases with a value of that case's type, and
`match` is typed through the `if` chain it is read as (`matchS`). The same file has an executable type checker for the run form,
proved to follow the rules (`checkProgram_sound`); with `--audit`,
`entia-ref run` refuses (exit 3) a run form whose functions it does not
find well-typed, so every function the conformance suite and the random
differential test run is checked to be well-typed by the Lean rules.

## 13. Deployables (decided 2026-12-10, B1)

A **deployable** says what `entia build` produces from a program and where
it starts. A folder may produce several things (later a server, the part
that runs in a browser, a database migration), so a program declares one
deployable per thing it produces. For now there is one kind, a
**console** program: it runs in a terminal and starts with a command.

```entia
// guessTheNumber.deployable.entia
deployable guessTheNumber {
    kind := console
    start := play
}
```

Decided by Niklas, 2026-12-10: the word `deployable` (not `app`, which
does not fit a library or a migration), the kind written as a setting
(`kind := console`), `:=` for a setting because it gives a value (§3.5),
and no second name: the declared name is also the name of what is built.

13.1 **Declaration.** `deployable name { settings }` is a top-level
declaration, one per file (§1.3); `name` is a lowerName and the file is
`name.deployable.entia` (§1.3.1, `E0213`). A deployable may sit in any
folder; the root folder is the usual place. Deployables, commands and
functions share one set of names in the program (`E0200`), so `entia run
name` always means one thing. A setting is `word := word`, one per line,
both lowerNames. The settings are `kind` and `start`, in any order:

- a setting with another name is `E0271 unknown-setting`, at its name,
  with `expected` naming the settings;
- a setting written twice is `E0273 duplicate-setting`, at the second one,
  with the first in `related`;
- a setting that is missing is `E0272 missing-setting`, at the
  deployable's name, with `expected` naming it.

A deployable has no imports (§1.5): what its settings name is found as
13.2 says.

13.2 **Settings.**

- `kind` says what is built. The only kind is `console`. `server`,
  `client` and `migration` are reserved for later (`E0900`, construct
  `deployable kind server`, ..., at the word). Any other word is `E0270
  unknown-kind`, with `expected` listing `console` and a `fix` to the
  closest kind when one is close.
- `start` names the command the program starts with. Commands are found
  by name in the whole program, wherever they sit (their names are unique,
  §7.16.1). A name that is not a command of the program is `E0274
  start-not-a-command`, at the name, with a `fix` to the closest command
  name when one is close; `found` says when the name is a function, a
  deployable or another declaration instead.

The whole program goes into every deployable: choosing parts of it
(`include` of groups) comes with the deployment work of PLAN 5.9.

13.3 **Building and running.**

- `entia build [<dir>] [<deployable>]` builds every deployable of the
  program, or only the named one, after checking the program as `entia
  check` does. Each deployable gets its own folder, `build/<name>/` in
  the program's root folder, holding what is deployed: for a console
  deployable, `build/<name>/<name>.wasm`. The folder is emptied first, so
  it holds only the current build. With one argument, it is the folder
  when it names one, otherwise a deployable (as for `entia run`, §12.1).
  `-o <file>` is a usage error (exit code 2) for a program with
  deployables. A program without deployables is built as §12.1 says.
- `entia run [<dir>] <name>` with the name of a console deployable runs
  its `start` command as §12.1 and §12.2 say, with the module of that
  deployable. Commands and functions without parameters can still be run
  by their own names while developing. Without a name, the list printed
  names the deployables first, then the commands and functions.
- The module of a console deployable is the module of §12.5, and it also
  exports its start command under the name `start`, so a host needs no
  name from the program. When effects arrive (PLAN 0.5), a console host
  gives the module `Console` (§7.16 then says how); until then running
  one prints its result as §12.4 says.

13.4 **Which effects a kind provides** (decided by Niklas, 2026-12-10:
"it should be declared on the effects"). Each kind of deployable runs on
a host that provides some effects and not others: nobody sits at the
terminal of a server, and a browser must not reach the database. An
effect says which kinds it supports, with a `supports` block in its
declaration, one kind per line:

```entia
// .entia/libraries/standard/console/Console.effect.entia
effect Console {
    supports {
        console
    }
    ...
}
```

The rest of an effect's declaration is the effects section's (PLAN 0.5);
this section adds only `supports`. A word in `supports` is a kind of §13.2
(`E0270` otherwise; a reserved kind is allowed there, so `standard` can say
now that `Db` will be supported by `server`). An effect without a
`supports` block supports no kind.

Every effect in the `uses` block of a deployable's start command must
support the deployable's kind. One that does not is `E0275
effect-not-supported`, at the name after `start :=`, naming the effect and
the kind, with the `uses` line of the effect in `related`. Later, the same
check covers every endpoint and job a deployable includes. Running a
command by its own name while developing (§13.3) is not checked this way.

13.5 **Not yet.** The kinds `server`, `client` and `migration`; settings
beyond `kind` and `start`; choosing groups per deployable (PLAN 5.9). A
library is not a deployable: another program copies it into
`.entia/libraries/` (§1.5.5).

