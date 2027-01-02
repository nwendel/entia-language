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
state checker with counterexample paths, **E3** actions replace
transitions, **E4** actions that call actions (§7.13), **E5** entities owned by an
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
Value>` (§7.49), **L5** `countBy` and the standard value `Counted` (§7.41.5), **G35** `areUnique`: whether each key comes once (§7.41.5), **L6** `allPaired`: two lists tested item by item (§7.41.6), **B1** deployables: what `entia build` produces and where it
starts (§13), **Y1** `ensures`: what a function promises of its result,
with loops that search and the items of lists read exactly by the proofs
(§7.43), **V3** sums and counts read exactly by the proofs (§7.46), **G36** all items pass when as many pass as there are (§7.46.23), **G37** what an invariant says of made lists is known of every item of a list (§7.46.24), **G38** what a lambda needs is proved with what is known where it is written (§7.46.25), **G39** at most one and each one once are proved however they are said, and a loop that reads what its rounds before left (§7.46.26).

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
declared name (for an action or a constant of a type its dotted name `Aggregate.name`, §7.12.9, §7.42.1;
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
workingDays.constant.entia         constant workingDays := [ ... ]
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
"+"(Decimal, Decimal)`. A use picks among the declarations its file sees
(§1.5.2); only where none of those fits does it pick among the others of
the program and of its libraries, and then it needs the import of the one it
picked (`E0262`). One of the standard library that is written once for a
shape (`operator ">"(Item, Item)`, §7.24.4) is the one picked where a
use has no operator of its own; the `<` it stands
for needs no import, as the file does not write it. An operator that a type parameter's
limit asks for needs no import (§7.24.3); the limit itself does, also
`Type`, `Value`, `Entity` and `Aggregate` (`shape Type`, §7.21.6). Literals (`1`, `2.50`, `"text"`,
`true`, `none`, `[...]`, and `-` before a number) and the words of the
language (`if`, `for each`, `is`, the limits `Type` and `Value`)
need no import. There is no renaming.

1.5.3.1 **A name is taken only where it is seen (decided 2026-12-24).** A
declaration, or a type parameter, may have the name of any declaration that
its file does not see. So what a library declares takes no name in a program that
does not import it, whatever the kind of declaration: a program declares its own
`value NotFound`, `state Done`, `aggregate Entity`, `value Date`, `value Int`,
`function trim(String)`, `operator "+"(Int, Int)`, `constant Int.zero` or
`command count`, and uses the library's in the folders that import that one. A
name means what the file sees:

```entia
value NotFound {
    order: Int
}
```

```entia
command find(order: Int) {
    fail NotFound { order := order }
}
```

- What the language itself gives keeps its type wherever it is used, whatever
  the file declares: a literal `1` is an `Int` of the standard library, a
  condition is its `Bool`, `[1, 2]` its `List`.
- A shape that a type parameter is limited to asks for an operator or a function
  of a type, and gets the same one in every file: the standard library's for its
  own types (§7.24.3). In a function `twice<Item: Addable>(a: Item): Item` that
  returns `a + a`, the `+` of an `Int` is the library's, also beside a program's
  own `operator "+"(Int, Int)`.
- A type parameter hides nothing: its name is not one that its file sees
  (§7.22.2).
- A file names one of two declarations with one name, never both: a `when` over
  a call that can fail with both (§7.60) cannot be written, so one is caught where
  it arises. The same holds of a command that gives nothing, whose `try` gives
  the standard library's `Done`, and that can fail with the program's own
  `value Done`.
- Of what a file does not see, what fits the place is meant, and its import asked
  for: an effect in a `uses`, a shape as a limit, a function or an operator for
  these arguments. What it does see goes first: with `standard`'s `>` imported,
  `"b" > "a"` is that one, whatever `operator ">"` another folder declares. An operator
  of the program is meant for operands of a built-in type that has that operator only
  where it is for that type itself, or for a refinement that they are of (§7.20.3): where the file sees an
  `operator "<"` for two options, `"a" < "b"` still is the standard library's, and its import asked for.
- A message that names both writes the program's as `` `NotFound` of the program ``.
- What a declaration must be to mean something is not about its name: a program
  declares no `=` or `/=` (§7.20.1), no effect and nothing `intrinsic`
  (§7.21.2), and its operators agree with those the standard library writes once
  for a shape (§7.24.4).

1.5.4 **Checks.**
- A file sees one declaration of a name. An import that brings what the file
  cannot tell from another it sees, one of its folder or of another import, is
  `E0200 duplicate-declaration`, at the entry, with the other as `related`, once
  for each entry and other. Two cannot be told apart when
  - their names begin with an upper case letter: values, shapes, states,
    entities, aggregates, enumerations, types and effects share one set of names;
  - they are constants of one name, of one type;
  - they are functions of one name whose parameters have the same types, as
    §1.3.1 writes them, or one of which has none (§7.24.5);
  - they are operators of one symbol whose parameters have the same types; one for a
    refinement is not one for its base (§7.20.3);
  - one is a command of the folder and the other a function of its name;
  - one is a constant on its own (§7.42.1) and the other a function, a command or a
    constant of its name.
- A use of a declaration of another folder or of a library that its file
  does not import is `E0262 not-imported`, at the name (at the operator
  for an operator), once per declaration and file. Its message names the
  exact entry to add (`operator "+"(Int, Int)`) and the others that an
  import could mean instead (`or import value NotFound of standard.failures`),
  its `expected` is the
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
`.entia/` are not files of the program. A top folder of the program with the
name of a library (`standard`) is `E0266`, at the first file in it: an `import`
could mean either. Today the one library is `standard` (§7.21): the `entia` tool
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

1.5.6 **Not yet.** The declarations of the program itself keep one name across
the whole program (§6.1): two of its folders cannot declare the same name yet,
except functions and operators of different parameter types, as §1.3.1 writes
them in the name of the file: not `describe(Date)` twice, of a `Date` of the
program and of the standard library's. Loops between folders (`a`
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
when is not and or implies let true false none import deployable ensures fail try self` and, reserved for later
concepts and clauses: `query job event screen component permission in rule
scope requires match return using may`. `where` is not reserved
(L2): it is a word only after what a `for each` goes through
(§7.17.2), and otherwise a name, as that of the function `where` of the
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
  starts an expression inside the text, `{total + 1}` (§7.30.1): the text is
  then the tokens `TextStart` (`"` ... `{`), those of the expression,
  `TextMiddle` (`}` ... `{`) before each further one, and `TextEnd` (`}` ...
  `"`). A `{` that no `}` closes on its line is `E0006 invalid-text-value`.

2.6 **Punctuation**: `{ } ( ) [ ] < > , : := . | |> => -> == = /= <= >= + - *`.
`:=` is one token (§3.5), and so are `|>` (§7.38), `=>` (§7.39.2), `->`, `==`, `/=`, `<=` and `>=`: the
longest one that fits is taken. `=`, `/=`, `<`, `<=`, `>`, `>=`, `+`, `-`
and `*` are the operators of expressions (§7.17.3); `==` is not used by
the grammar and gets a `fix` to `=` there.

2.7 Any other character is `E0001 unexpected-character`. The lexer recovers by
skipping the character and continues, so one file can report several lexical
diagnostics.

## 3. Grammar (EBNF)

One grammar for every declaration (decided 2026-12-23, Niklas: "the syntax
is the rule"). The declarations with a body, `function`, `operator`,
`command`, `action`, `constructor` and `deletion`, have one form of body,
one list of statements and one list of expressions. What a kind of
declaration may not do is said by a rule about what it means (§3.6), never
by the grammar. The tests of `entia_syntax` read the grammar below: it
takes exactly the files of the repository the parser takes, also with a word
or two of them changed at random; programs written at random from it parse,
and the formatter changes nothing in them but their layout.

**A member ends at the end of its line** (decided 2026-12-09). The members
of a `{ }` (fields, states, rules, statements, the
fields of a `Name { }` literal or of a state) are not followed by any separator: each starts
on a new line, and the last one is followed by `}`. Two members written on one
line are separated by `,` (`Shipped { a: Int, b: Int }`); the formatter writes
each member on its own line anyway (§8.2). A `,` at the start or end of a
line or before `}` is an ordinary syntax error, `E0100`, and so are two members on
one line without a `,` between them. Below, `NL` stands for this end of a member:
a line break, or `,` before another member on the same line.

Only the line break after a complete member matters. A member goes on over
a line break wherever it is not complete yet, for example after an operator
or a `,` of a list, inside `( )` and `[ ]`, and before `else` or a binary
operator (`a +` / `b` and `a` / `+ b` are both one expression). Indentation and
spaces never matter.

```ebnf
file          = { import } [ declaration ] ;
                (* a file without a declaration is an imports.entia or an
                   imports.shared.entia, §1.5 *)
import        = "import" lowerName { "." lowerName } "{" { import_entry NL } "}" ;   (* §1.5 *)
import_entry  = ( "value" | "shape" | "state" | "entity" | "aggregate" | "enumeration"
                | "type" | "effect" ) UpperName
              | "constant" [ UpperName "." ] lowerName             (* §7.42.4 *)
              | "function" lowerName parameter_types
              | "operator" String parameter_types ;                (* §1.5.1 *)
parameter_types = "(" [ parameter_type { "," parameter_type } ] ")" ;
parameter_type  = UpperName | "function" ;                         (* §7.39.1 *)

declaration   = value_decl | enumeration_decl | shape_decl | state_decl
              | entity_decl | aggregate_decl | constant_decl | deployable_decl
              | function_decl | operator_decl | command_decl
              | action_decl | constructor_decl | deletion_decl
              | intrinsic_decl ;

(* ---- what data looks like ---- *)

value_decl    = "value" UpperName [ type_parameters ]              (* §7.49.1 *)
                [ "refines" type { "and" type }                    (* §7.23, §7.31 *)
                | "is" type ( { "or" type } | { "and" type } ) ]   (* §7.29.2, §7.31 *)
                [ "{" { data_member NL } "}" ] ;                   (* §7.29.1 *)
enumeration_decl = "enumeration" UpperName "refines" type
                "{" { lowerName ":=" expression NL } "}" ;         (* §7.53.1 *)
shape_decl    = "shape" UpperName [ type_parameters ] "{" { shape_member NL } "}" ;
shape_member  = field                                              (* §7.18.1 *)
              | "operator" String params ":" type                  (* §7.24.1 *)
              | "function" lowerName params ":" type               (* §7.24.1 *)
              | "constant" UpperName "." lowerName ":" type ;      (* §7.42.5 *)
entity_decl   = "entity" UpperName "{" { data_member NL } "}" ;    (* §7.14.1 *)
aggregate_decl = "aggregate" UpperName "{" { data_member NL } "}" ;
data_member   = field | invariants ;
field         = [ "identity" ] lowerName ":" type ;                    (* §7.14.1, §7.33.1 *)
invariants    = "invariants" "{" rule NL { rule NL } "}" ;         (* §7.7, §7.19.1 *)
rule          = lowerName ":" expression ;
state_decl    = "state" UpperName "{" { state_member NL } "}" ;    (* §7.1 *)
state_member  = [ "start" ] UpperName "{" { field NL } "}"
              | "transitions" "{" { state_set "to" UpperName NL } "}" ;   (* §7.1.1 *)
state_set     = UpperName { "or" UpperName } ;
constant_decl = "constant" [ UpperName "." ] lowerName [ ":" type ] ":=" expression ;   (* §7.42.1 *)
deployable_decl = "deployable" lowerName "{" { lowerName ":=" lowerName NL } "}" ;  (* §13.1 *)

type          = UpperName [ "<" type { "," type } ">" ]
              | "function" "(" [ type { "," type } ] ")" ":" type ;   (* §7.39.1, §7.50 *)
type_parameters = "<" UpperName ":" UpperName { "," UpperName ":" UpperName } ">" ;   (* §7.22.1 *)

(* ---- what has a body: one form ---- *)

function_decl = "function" lowerName [ type_parameters ] params ":" type body ;     (* §7.17 *)
operator_decl = "operator" String [ type_parameters ] params ":" type body ;        (* §7.20 *)
command_decl  = "command" lowerName params [ ":" type ] body ;     (* §7.16, §7.52 *)
action_decl   = "action" UpperName "." lowerName params body ;       (* §7.12, §7.13 *)
constructor_decl = "constructor" UpperName "." lowerName params body ;   (* §7.25.1 *)
deletion_decl = "deletion" UpperName "." lowerName params body ;      (* §7.25.2 *)
params        = "(" [ binding_typed { "," binding_typed } [ "," ] ] ")" ;
binding_typed = lowerName ":" type ;
body          = "{" [ uses NL ] [ requires NL ] [ ensures NL ] block "}" ;
uses          = "uses" "{" UpperName NL { UpperName NL } "}" ;     (* §7.26.3 *)
requires      = "requires" "{" rule NL { rule NL } "}" ;           (* §7.19.2 *)
ensures       = "ensures" "{" rule NL { rule NL } "}" ;            (* §7.43.1 *)

(* ---- statements: one list for every body ---- *)

block         = { statement NL } ;
statement     = ( "let" | "var" ) names_set                        (* §7.17.2 *)
              | places_set                                         (* also a state, §7.12.3, §7.12.11 *)
              | call                                               (* its value is not kept *)
              | "try" negation                                     (* always E0226, §7.60.4 *)
              | if
              | "when" expression "{" { "is" patterns "{" block "}" } "}"    (* §7.61.2 *)
              | "for" "each" lowerName "in" expression [ "to" expression ]
                [ "where" expression ] "{" { invariants NL } block "}"       (* §7.17.2 *)
              | "repeat" "{" block "}"                             (* §7.51 *)
              | "return" [ expression ]
              | "fail" expression                                  (* §7.60.2 *)
              | "defer" call ;                                     (* §7.32.3 *)
names_set     = binding ":=" expression
              | binding "," names_set "," expression ;             (* a, b := x, y *)
places_set    = place ":=" expression
              | place "," places_set "," expression ;
binding       = lowerName [ ":" type ] ;
place         = ( lowerName | "self" | UpperName "." lowerName )
                { "." lowerName | index } ;                        (* self: §7.12.11; a constant is E0252 *)
if            = "if" expression "{" block "}" [ "else" ( if | "{" block "}" ) ] ;
patterns      = pattern { "or" pattern } ;                         (* §7.61.1 *)
pattern       = type                                               (* a state, a case of a choice,
                                                                      what an option holds *)
              | "none"
              | UpperName "." lowerName ;                          (* a case of an enumeration *)
call          = ( [ place "." ] lowerName | UpperName "." lowerName ) args { postfix_step } ;

(* ---- expressions: one list for every place ---- *)

expression    = or_expr [ "implies" expression ]
              | "lambda" [ binding { "," binding } ] "=>" expression ;       (* §7.39.2 *)
or_expr       = and_expr { "or" and_expr } ;
and_expr      = not_expr { "and" not_expr } ;
not_expr      = "not" not_expr | comparison ;                      (* not a test with "is": E0104, §7.61.1 *)
comparison    = fallback [ ( "=" | "/=" | "<" | "<=" | ">" | ">=" ) fallback
                         | "is" [ "not" ] patterns ] ;             (* §7.61.1 *)
fallback      = sum [ "else" fallback ] ;                          (* §7.12.3.2 *)
sum           = product { ( "+" | "-" ) product } ;
product       = negation { "*" negation } ;
negation      = "-" negation
              | "try" negation                                     (* §7.60.4 *)
              | primary { postfix_step } ;
postfix_step  = "." lowerName [ args ]                             (* a field, or a call on it, §7.50.3 *)
              | args                                               (* a call of what this gives, §7.50.3 *)
              | index
              | "|>" lowerName args                                (* §7.38 *)
              | "|>" ( lowerName | "self" | UpperName ) "." lowerName { "." lowerName } args
              | "|>" "(" expression ")" { "." lowerName } args   (* §7.50.3 *)
              | "with" "{" lowerName ":=" expression NL { lowerName ":=" expression NL } "}" ;
primary       = Integer | Decimal | String | text | "true" | "false" | "none"
              | lowerName [ args ]
              | "self"                                             (* what an action is of, §7.12.11 *)
              | UpperName "." lowerName [ args ]                   (* a constant or a call of one that is
                                                                      a function, a call of an
                                                                      operation or a constructor *)
              | UpperName [ type_arguments ] "{" { lowerName ":=" expression NL } "}"
              | UpperName                                          (* a value or a state without fields, §7.29.1 *)
              | "[" [ expression { "," expression } [ "," ] ] "]"
              | "(" expression ")" ;
text          = TextStart expression { TextMiddle expression } TextEnd ;   (* on one line, §7.30.1 *)
type_arguments = "<" type { "," type } ">" ;                       (* §7.49.4 *)
index         = "[" expression "]" ;                               (* the entity with this identity, §7.14.3 *)
args          = "(" [ expression { "," expression } [ "," ] ] ")" ;

(* ---- only in the standard library, §7.21 ---- *)

intrinsic_decl = "intrinsic" ( value_decl | shape_decl
              | "type" UpperName type_parameters "{" "}"
              | "function" lowerName [ type_parameters ] params ":" type intrinsic_body
              | "operator" String [ type_parameters ] params ":" type intrinsic_body
              | "effect" UpperName "{" { effect_member NL } "}"    (* §7.26.1 *)
              | [ "read" | "immediate" | "atomic" ] "operation" UpperName "." lowerName
                [ type_parameters ] params [ ":" type ] "{" [ fails NL ] "}" ) ;   (* §7.32.1 *)
fails         = "fails" "{" UpperName NL { UpperName NL } "}" ;    (* §7.60.3 *)
intrinsic_body = "{" [ requires NL ] "}" ;
effect_member = "supports" "{" { lowerName NL } "}" | "commit" "{" "}" ;     (* §13.4, §7.32.2 *)
```

**Read with the grammar:**
- `if`, `for`, `var`, `repeat`, `defer`, `else`, `each`, `to`, `where`,
  `with`, `lambda`, `uses`, `start`, `transitions`, `identity`,
  `constructor`, `deletion`, `operator`, `shape`,
  `enumeration`, `constant`, `deployable`, `refines`, `value`, `type`,
  `intrinsic`, `effect`, `operation`, `read`, `immediate`, `atomic`,
  `supports` and `commit` are words only where the grammar has them, and
  names everywhere else. A line is a change of a field named `if` when
  `:=`, `:` or `=` follows its place.
- `or` before the name of a state goes on with the states of the test:
  `status is Open or Picked`. Before a value that starts with an UpperName
  it is the operator: `n = 1 or Int.zero = n`.
- In front of a block, `if size = Small {`, the `{` opens the block when
  its `}` ends the line (a next line that starts with `|>` goes on with
  it), or `else {` or `else if` follows it; otherwise it
  belongs to the value (`if size = Big { grams := 3 } {`).
- The `(` of `args` and the `[` of `index` stand on the line of what they
  go on from, and so does the start of a `return`'s value; one that starts
  a line does not go on from the line before.
- A call as a line of its own is the whole line: `total(1) + 2` is `E0100`,
  since nothing would use its value.
- A lambda goes as far as its expression can. As an operand it stands in
  `( )`.
- **What returns.** A statement returns when it is a `return`, a `fail`, a
  `repeat`,
  or an `if` with an `else` or a `when` whose blocks all return. Nothing
  follows such a statement in its block (`E0100`). A function, an
  operator, and a command with a result end with one (`E0100`; a
  constructor: `E0267`), and their `return` has a value; the `return` of
  any other body has none (`E0100`).

3.0 **Dimensions.** A state dimension is written as a field whose type is a state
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
state dimension, state, transition, invariant, statement, field of a
`Name { }` literal or of a state) that contains a syntax error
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
- A `,` after a member at the start or end of a line or before `}` is `E0100`;
  parsing then continues as if it were not there. The syntax of earlier
  versions is not recognized: an old form is an ordinary syntax error like
  any other (decided by Niklas, 2026-12-09: no migrations while the language
  changes this fast).
- A name of the wrong lexical class (§6.2) is `E0100` with a `fix` that
  rewrites the name into the expected class (`money` -> `Money`,
  `AlwaysHolds` -> `alwaysHolds`). A declaration whose name is wrong is not
  declared, and uses of the file's name are not reported as unknown.

3.5 **Setting a value.** `:=` sets a value; `:` gives a type. Every place
that sets a value uses `:=`: a field set by a constructor (`number :=
number`), a field edit (`self.note := note`, also `self.lines[key].field := param`
and `line.field := param`), a state (`self.lifecycle := Placed { placedOn := day }`,
and `lifecycle := Draft` in what a constructor makes), a field of a state
(`placedOn := day`), a `let` (`let order := Order.create(...)`), and a field
of a `Name { }` literal (`OrderLine { lineId := "L1" }`). Declarations keep
`:` (`placedOn: Date`, `lifecycle: OrderLifecycle`, parameters). `=` is left
free for comparison. Where only a value can be set, a `:` or `=` in place of
`:=` is `E0100` with a `fix` that replaces it with `:=`. (Until 2026-12-28 a
state was set by a statement of its own, `self.lifecycle: Draft to Placed`,
and a start state by `lifecycle: Draft`; Niklas: "something that looks more
like an assignment".)

3.6 **What each kind of declaration may do.** Everything the grammar has
works in every body, except for these rules, each with its reason:

| | function, operator | command | action | constructor | deletion |
|---|---|---|---|---|---|
| use an effect | no (`E0277`) | those in `uses` | no (`E0277`) | no (`E0277`) | no (`E0277`) |
| change | its `var`s | its `var`s | its `var`s, its aggregate and the entities in it | its `var`s | its `var`s |
| call an action or a deletion | no (`E0243`) | on an aggregate it holds | any action of its aggregate; a deletion of its entities | no (`E0243`) | no (`E0243`) |
| call a constructor | yes | yes | yes | yes | yes |
| `requires` | yes | no (`E0243`) | yes | yes | yes |
| `ensures` | yes | with a result | not yet (`E0900`) | not yet | not yet |
| `repeat`, `defer` | no (`E0312`, `E0277`) | yes | no | no | no |
| `fail`, `try` | no (`E0277`) | yes | no (`E0277`) | no (`E0277`) | no (`E0277`) |

- *Effects:* a command is the one step, all or nothing, that talks to the
  world; everything else is proved without it.
- *Changes:* a body changes only what it owns, which an action writes
  `self.` (§7.12.11; `E0252`; in a deletion
  `E0243`: what it is of is gone after it). A command changes an aggregate
  by calling its actions, so every change passes the aggregate's rules. A
  value never changes: a `var` gets a new one (`price := price with {
  amount := 3 }`).
- *Actions and deletions* are steps in the life of an aggregate, so they
  run in a command, or in another action of the aggregate. An action gives no
  value: a call of one is a statement, and as a value it is an ordinary
  type error (`E0226`). A deletion gives a `Deleted<...>` (§7.28.3).
- *Constructors* are functions that give an aggregate or an entity: one is
  called wherever an expression has its
  type (§7.25.4).
- *Failing:* only what talks to the world meets what it cannot rule out;
  everything else is proved to work, or says in the value it gives what
  went wrong (§7.60.2).
- *`requires`:* what a command is given comes from outside, so it is
  tested with `if`.
- A call that gives a value nothing uses, `length(name)` on a line of its
  own, is `E0226`.
- *What a command calls* (an operation, a command, `withIdentity`, `try` in
  front of a call) is an expression of any body statement of a command, at any
  depth: §7.26.4 says in what order it is done. It is not part of what is
  only computed: the function a `lambda` writes, an `invariants` block of a
  loop, `ensures` (`E0277`).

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
wrong-type-arity`, at the type name).

5.3 **A value may contain itself** (since 2026-12-29; §7.65), directly or through other
values, wherever a value of it can be made: where it can end. An empty `List`, a `none`, another case of a choice
and another state of a `state` are ends. One of which no value can ever be made is `E0208
recursive-value`: `value Loop { next: Loop }`, or `value Ping { pong: Pong }` with
`value Pong { ping: Ping }`. So is one that **is** itself: a refinement whose base leads back to it,
a combination that is one of its own sides, or choices that are cases of each other
(`value Ping is Pong or Int` with `value Pong is Ping or String`, §7.65.2). Each such
group is reported once, at the name of the value in it whose file
comes first in path order (§10.1).

5.4 **No `unique` for now (2026-12-11).** `unique` was a field marker
(E1, written in front since A1) checked only for where it stood (`E0211`).
Niklas dropped it on 2026-12-11: what is unique can be more than one value
(several fields together, within what scope), so it waits for a design
discussion. `unique` is no longer a keyword; `unique number: String` is
`E0100`.

## 6. Names

6.1 Within a program, declaration names are unique (`E0200
duplicate-declaration`); a name of a library is taken only where it is imported
(§1.5.3.1). Within an aggregate or value: field names are unique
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
state declaration is the type of a value anywhere else a type is written: a
parameter, a result, a `let`, a field of a value, an element of a list
(§7.1.3).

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
state checker takes an appended entity, or one in a list a constructor is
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
block is a contract, not a mechanism: actions still set the states
(§7.12.3), and only as the block allows. Setting a state (in an action, by
identity or in a `for each`) that a transition leads to from none of the
states the dimension can be in there is `E0294 transition-not-allowed`, at
the state (`found` "Draft to Draft", `expected` the transitions there are to
it, or "no transition to `Draft`"). That the dimension is in a state with a
transition to the new one, where it can be in others too, is proved (§7.15.1). A
listed transition that no action makes is allowed. `transitions` is a word
with this meaning only here, before `{`, and so is `to` between the states;
`->` is no form (`E0100`). The formatter writes the block after the states, after a
blank line.

7.1.3 **A state as a value (2026-12-25, part 3b-2).** The state a dimension is in
is a value like any other: `order.status` where a value is expected is the
state the order is in, with the fields that state has. Its type is the state
declaration, which may be written wherever a type of a value may be:

```
action Order.confirm() {
    let before := self.status
    self.status := Confirmed
    self.history.append(Seen { was := before, now := self.status })
}

value Seen {
    was: OrderStatus
    now: OrderStatus
}
```

- **It is one of a few**: `is` and `when` ask it as they ask the dimension
  (§7.61), and its fields are read where it is known which state it is
  (`before.by`), as those of the aggregate are (§7.12.12). To ask it again where
  that is known already is allowed, as it is of the dimension. Its type is the
  `state`, also where it is known which state it is: a state is no type of its
  own. A copy (`before with { by := 4 }`) is of a state that is known, and is that
  state again.
- **It is a copy.** Setting the state of the aggregate later does not change it.
- **Written out** it is the name of a state with its fields, `Held { by := 3 }`,
  or `Open` for one without fields, where a value of that `state` is expected
  (a typed `let`, an argument, a field, a list or an `Option` of it, the other
  side of `=`). It is known then which one it is (`let next: OrderStatus := Held {
  by := 3 }`, then `next.by`). A parameter, a `let` or a `var` of that name comes
  first. Where the place does not say the `state` (`let next := Open`) it is
  `E0249`.
  Any state may be written, also one that is no `start`: `transitions` say what a
  dimension may be set to, not what a value may be.
- **A dimension is set to it** (`self.status := before`, §7.12.3), where the
  `transitions` allow that, and an aggregate or entity starts in it (§7.12.4).
- `=` and `/=` compare two states of one declaration: the same state with equal
  fields.
- A field of an aggregate or an entity whose type is the state declaration
  itself is a dimension (§7.1); in `Option<OrderStatus>` or `List<OrderStatus>`,
  and in a value, a shape or a state, it is a value.
- `entia run` and a store write it as they write the dimension:
  `{"state":"Held","by":3}`.
- In the run form it is a choice (§7.29.8) of the values `OrderStatus.Open`,
  `OrderStatus.Held`, ..., which no source can name; they are there only in a
  program that uses a state as a value. `order.status` is `Case` of the state's
  value, picked by `EntityState` and filled by `StateField`.

7.2 Each state carries its own fields. A state's fields exist only while the
aggregate is in that state; reading them requires matching the state (enforced
when expressions arrive). What a state that is set gets in them is §7.12.3 and
§7.12.4.

7.3 An `is` atom in a guard or an invariant names a dimension of the aggregate
(`E0205 unknown-dimension`) and states of that dimension (`E0206
unknown-state`). `E0205` and `E0206` are reported at the unknown name, with a
`fix` to the closest name as in §5.2; the states of an unknown dimension are
not checked. A state that is set (§7.12.3, §7.12.4) and is none of the
dimension's is `E0206` too.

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

- a dimension of the aggregate or the entity: `self.d` in its actions and
  deletions (§7.12.11), `d` in the invariants of its declaration; or
- `e.d`, where `e` is an expression whose type is an entity (the loop's
  entity, a lambda's name over an owned list, ...) or an aggregate a
  command holds (`order.status is Placed`), and `d` one of its
  dimensions.

`d` and the states follow §7.3 (`E0205`, `E0206`). The same `is` asks which
case a choice or an enumeration is of and whether an option holds something
(§7.61.1); on anything else it is `E0226`. A constructor has no states before
it, so a dimension there is unknown (`E0205`).

```
invariants {
    pickedOrPaid: lines |> all(lambda line => line.status is Picked) or total > 0
}

action Order.confirm() {
    requires {
        readyLines: self.lines |> all(lambda line => line.status is Picked and line.quantity > 0)
    }

    let draft := self.lifecycle is Draft
    ...
}

action Order.pickAll() {
    for each line in self.lines where line.quantity > 0 and line.status is Open {
        line.status := Picked
    }
}

deletion Order.purge() {
    requires {
        bigDraft: self.lifecycle is Draft and self.total > 4
    }
}
```

**What runs.** A condition is worked out like any expression, on the
aggregate as it is where the condition stands (§12.3). A test of states
reads the dimension's state then: of the aggregate, of the entity `e`
(§7.45.9), or, `order.status is Placed` in a command (§7.16), of the
aggregate it holds. **[Lean]**

**What the state checker reads (one reading).** The state checker (§7.6,
§11.2) reads every condition the same way, on the states it knows: `d is
S`, `line.d is S` for the loop's entity, `all` / `any` over an owned list
whose lambda tests the entity's states (§7.14.5), and `not`, `and`, `or`,
`implies`, `true`, `false` of those. This part is called a **tag
expression**. Every other part is **data**, which for the state checker may
be true or false (§7.7.1) unless it can work it out. A
rule with no test of states is a rule on data (§7.12.11).

Tag expressions are evaluated over an abstract state: `d is S` holds
when σ(d) ∈ S; `not`, `and`, `or`, `implies` have their classical meaning.
**[Lean]**

A `let` whose value tests states is read where its name is used as its
own value: `let picked := self.lines |> all(lambda line => line.status
is Picked)` then `if picked and self.total > 3 { ... }` is read as `if
self.lines |> all(...) and self.total > 3`, alone, under `not` or mixed, in an `if`
or another `let` (a `let` naming an earlier one is read through it), as
long as no line between them changes a state the `let` read; after such a
line its value is data. A test of states inside the lambda of `all` / `any` that is not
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

**Flagged (compiler knowledge).** The state checker cannot run `all` and
`any` from their Entia bodies over lists of any length, so it knows that
`all` / `any` with a one-test lambda mean the quantifiers of §7.14.5;
every other `all` / `any` is a call of `standard`'s function like any
other. They are imported like any function of `standard` (`function
all(List, function)`, `E0262` otherwise), and the operators `not`, `and`, `or`, `implies` like any
operator; the state checker recognizes the function by its body, so a program's own `all`
(§1.5.3.1) means what its body says. Nothing is accepted or refused on this
reading (§7.8).

7.7.1 **Conditions with data in the state checker.** A condition with
data is read as the **weakest** state condition it allows: each data part
replaced by "may be true or false", so it may hold in a state when some
choice of the data parts makes it true.

- A `requires` rule with data (of an action or an aggregate's deletion)
  allows the step in a state when it may hold there. That it holds is
  proved where the call is written (§7.15.1), by the prover, not here.
- An `if` or a `where` with data takes `then` where it may hold and
  `else` where it may be false (its negation read the same way), for the
  aggregate or, inside `for each`, for each entity on its own (§7.56);
  where both may, either. At run time its value picks the branch. So
  `if self.lines |> all(lambda line => line.status is Picked) and
  self.total > 3 { self.lifecycle := Confirmed }` confirms only where every line is
  picked, as the same `requires` would.
- An invariant with data (of an aggregate, §7.44, or of an entity, §7.45)
  is not followed. It is proved for every constructor and action, as every
  invariant is.

```
action Account.withdraw(amount: Int) {
    requires {
        positive: amount > 0
        canPay: self.status is Open and self.balance >= amount
    }

    self.balance := self.balance - amount
}

action Account.review() {
    if self.status is Open and self.balance > 1000 {
        self.status := Frozen
    } else {
        self.reviews := self.reviews + 1
    }
}
```

7.8 **Invariants.** Every invariant is **proved**: for each constructor
and each change action, from the invariants before it (§7.44.3; decided by
Niklas 2026-12-25). An invariant on states is one like the others: the same
proof, and nothing is assumed before an action but the invariants that are
written. What a store gives is checked against the same ones (§7.37.1), so
what the proofs know is true of every aggregate a command works with, also
one that an earlier version of the program, or a hand, wrote.

The state checker (§11.2) proves nothing, and refuses only what is too much for it to follow
(§7.9). It follows
the states of a program from the constructors and gives two things: the warnings of
§7.9, and, for an invariant on states that is not proved, runs to try. It knows
states only, so whether there are arguments with which such a run is one is worked out
with the solver, in the order found, as every other run is (§7.47.1), which looks
for a run by itself when none of them is.

An invariant on states that a run breaks is `E0300 invariant-violated`, reported at the
part of the last constructor or action of the run that breaks it (§10.4), with the invariant in `related`
as `the invariant is here` (where there is no constructor yet and it is broken from the start, at the invariant's name), and with that run as its **counterexample**: the constructor
the aggregate starts with (when it has constructors), change actions, and the
state they end in. Every run shown is a run of the program, with the calls that make it
(§7.47.1), whatever lists it goes through. When there is none, the error
is that of the proof (`E0310` or `E0311`, §7.44.4), which names the missing
rule when it finds one (§7.47.2).

The counterexample is deterministic, the shortest one first: runs with one entity in each owned list,
then with two, each by breadth-first search from the initial states in the order of
their constructors, trying the change actions in action order
(§7.12.8); where the rule takes more entities, or more runs than are looked at, a run that need
not be the shortest. When no arguments make a run one, the shortest start of it that no arguments make one is
left out, and the next way is tried, up to 24, and fewer when they are long: no other is begun once 300
calls have been read (`states/first-way-not-real`). A run is shown once for the constructor or
action it ends in, also when it does so in several lists or aggregates. It says
nothing of another constructor or action that is not proved: that one has a run or an error
of its own (`entities/broken-once`, `invariants/broken-by-another-step`). **[Lean:
every run a conformance case shows is run again by the Lean executor, which must
find that invariant broken after its last call and nothing before
(`crates/entia_cli/tests/reach_rerun.rs`), and so is every run shown of random programs
(`state_differential.rs`); that the
proofs are sound is the open obligation of §7.44.7.]**

7.8.1 The checks of §7.8 and §7.9 run only on a program for which the
earlier checks (§1–§7.3, §7.12) report no error. Warnings are reported
whether or not an invariant is violated. An `E0300` diagnostic has the
counterexample in `path`, its calls in `calls` (as an `E0310` has them, §7.47.1), the
invariant in `rule`, the violating state in `found` (`dimension is
State`, joined by `, `; "the initial state" for an aggregate without
dimensions), and `expected` "holds in every reachable state". Each element
of `path` is a step `{ "action", "moves" }`: `action` is the dotted action
name (`Order.confirm`), `moves` lists `{ "dimension", "from", "to" }` for
each move that changed a state on this path, in the order they ran. The
first step is the constructor when the aggregate has any; its moves
list every dimension with its start state, in dimension order, and have no
`from`. A path is empty when the aggregate has no constructor and the default
start state violates the invariant.

7.9 Warnings (do not reject): a state that no run gets to
(`W0301 unreachable-state`, at the state's name); a change or delete
action that ends well from no state a run gets to (`W0302 dead-action`,
at the action's name after the dot, in the action's file). An action that
another one calls runs where that one does, whatever it could do on its
own: it has a `W0302` only when none of its callers ever runs either.
One whose own rules can never all be true is an error instead (`E0306`,
§7.64), and so is one with a line that never has what it needs (`E0310`,
§7.64.6). Constructors have no `W0302`.

What can always be said, for any number of states (Niklas, 2026-12-25: "if there is no
action to move to a state or a constructor which sets it then the state is
unused?"): a state that no constructor sets and no action moves to is
`W0301`. For a program that the state checker finishes, which is nearly every one, the
same warning is also given for a state that is set or moved to somewhere, but where no
run gets. An entity in no owned list, which only commands make, is
in the states its constructors set (`states/unused-in-no-list`).

Whether a state is reached and whether an action ever ends well is always answered: a program where the
state checker cannot tell (§7.14.7) is refused, with `E0304 too-complex` at the action's name or at the first such
state of the dimension, which names the state fields and owned lists it depends on (Niklas, 2026-12-25: "i prefer if the
build fails rather than not detect unreachable"; "it is ok if i have unwritable programs for now";
`states/too-complex`). What is seen of a part of it still counts: a state no run gets to when only its own
dimension is followed is `W0301`, and one that was found before the checker gave up is reached.

7.10 A condition on data (§7.12.11) that the states do not decide is taken as
"may be true, may be false" by the state checker, so it finds every state a run can get to and perhaps
some that none does: a warning is never wrong, and one may be missing.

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
first in `related`) and parameter types follow §5.2. A parameter may have the
name of a field or a state dimension of the aggregate: those are written
`self.note` (§7.12.11), so `self.note := note` sets the field to the
parameter. (Until 2026-12-24 it was `E0285 parameter-names-a-field`; the code
is retired.) Wherever an action body uses a lowerName as a value, it names a
parameter or a `let` written before it (`E0225 unknown-parameter`, with a
`fix`: `self.note` where the aggregate has a `note`, or else the closest
parameter or let name as in §5.2).

Nothing comes between the parameters and the body's `{` (`E0100`). An action's **rules** are an
optional `requires` block, the first member of its body, as in a function
(§7.19.2) and a deletion (§7.25.2):

```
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

Each rule is `name: expression` of type `Bool` (§3, §7.12.11), with names
unique within the block, and is read on its own (§7.19.9); the conjunction of the rules is the action's **guard** (§7.3).
A `requires` block after a change is `E0100`. That the rules hold is proved
where a command calls the action (§7.15.1), so an action never refuses when
it runs. An action has no `fail` (only a command fails, §7.60.2).

7.12.2 **Field edits** (change actions). `self.f := p` sets the top-level
field `f` to parameter `p` (since A2 any expression, §7.12.11);
`self.f.append(p)` adds `p` to the list field `f`; `self.f.remove(p)`
removes it. The field must be a top-level field of the aggregate
(`E0224 unknown-field`, at the field name, with a closest-name `fix`; a
dimension is set to a state the same way, §7.12.3). A
list edit names `append` or `remove` (`E0227 unknown-operation`, at the
operation) and needs a field of type `List<T>`. The parameter's type must be
the field's type, or, for a field `Option<T>`, `T`; for a list edit it must
be the element type `T` (`E0226 type-mismatch`, at the parameter, with the
required type in `expected` and the parameter's type in `found`). Types are
compared by name and arguments.

7.12.3 **Setting a state** (change actions; written this way since
2026-12-28, Niklas). `self.d := C { field := e }` sets dimension `d` to the
state `C`. It is an assignment as `self.f := p` is (§7.12.2), on every place
that has a state (§7.12.11): the aggregate, an entity by its identity, the
entity of a loop, at any depth, and as one of several at once. The change from
the state before to the new one is called a **move** below.

```entia
action Order.cancel(reason: String) {
    requires {
        isOpen: self.lifecycle is Draft or Confirmed
    }

    self.lifecycle := Cancelled {
        reason := reason
        confirmedAt := self.confirmedAt
    }
    for each line in self.lines {
        if line.status is Open {
            line.status := Cancelled
        }
    }
}
```

- **Every field is written out**, as in anything else that is made. One left out is `E0223
  missing-field` (at the state's name, listing the missing fields in
  `expected`), also where the state before has it: nothing is taken along
  by itself (until 2026-12-28 a field of the same name was). A name
  that is not a field of the state is `E0224`, one given twice `E0222`, and a
  value of another type `E0226`. The braces are left out for a state without
  fields.
- **What the state before holds** is read in the braces as anywhere, since they
  are worked out before the state is set: `self.f`, or `self.d.f` where the
  aggregate or another dimension has a field `f` too (§7.12.12).
  Where only some of the states before have `f`, or it is an option
  there, it reads as an `Option`: `Cancelled` above keeps the `confirmedAt` of
  a confirmed order and has none for a draft.
- **Which states it may be set from** is what the `transitions` say (§7.1.1). When no
  state it can be in here has a transition to `C`, it is `E0294`; when only some
  have, a `requires` or an `if` tests it, or it is proved at the call
  (§7.15.1). It holds in a loop as everywhere: a line that may be set only
  when it is `Open` is asked first. To set a state to itself needs a
  transition from it to itself.
- A dimension may be set more than once, each time from the state the line
  before left it in (2026-12-23). A `requires` rule may test a dimension the
  action sets: it is read when the action is called.
- **Any expression that gives a state** may stand after `:=` (2026-12-28), as
  after that of a field: one that was kept (`self.lifecycle := before`), a parameter,
  a field of a value, what a function gives, another dimension of the same
  `state`, a copy (`before with { by := 4 }`). Its type is the `state` of the
  dimension (`E0226`). The same rule holds: from the state the dimension is in there is a transition to
  the one the value is. What is known of both counts, so
  `if to is Open or Paused { self.life := to }` asks only for those two; where no
  state it can be in has a transition to one that the value can be, it is `E0294`, at the
  value. Its fields come with it, and which state the dimension is in
  after that is known as far as it was of the value.
- A name after `:=` that a state of the dimension has is that state, also
  where a value has the same name (§7.12.11).

```entia
action Order.tryOut() {
    requires {
        paused: self.life is Paused
    }

    let before := self.life
    self.life := Open {
        by := "x"
    }
    self.life := before
}
```

7.12.3.1 Retired 2026-12-28: a field of the state before was taken along
by itself, and as an option where only some had it. Every field is written now (§7.12.3).

7.12.3.2 **`field := self.field else fallback`** (decided 2026-12-12, A2,
Niklas). Where the state before holds none or may have no `f`,
`else` (§7.27.8) says what to take. So with `Draft { owner: Option<String> }`,
`self.lifecycle := Open { owner := self.owner else fallback }` keeps the
draft's owner in `Open { owner: String }` and takes `fallback` when it has
none. This is no form of its own: each part of it stands wherever an
expression does.

7.12.4 **Creation** (D1, 2026-12-09). A constructor (§7.25.1) constructs
an aggregate. Its `return Aggregate { ... }` sets every top-level field
exactly once (`f := p`, typed as in §7.12.2; a missing field is `E0223` at
the constructor's name, so an `Option` field is set too, with no default;
a repeated one `E0222`) and names the start state of every dimension
exactly once (`d := State { field := e }`, as in §7.12.3; `E0222` when repeated, and a
dimension left out is `E0223` at the constructor's name, A1 2026-12-11:
nothing is filled in, not even the first state). Each named state must be a
`start` state of its dimension (`E0291 not-a-start-state`, at the state's
name, with the start states in `expected`; A2, §7.1). A start state's fields
are all written (`E0223` at the state's name). Any other expression that gives a state may
stand there too (`life := life`, 2026-12-28), as in §7.12.3: one that can never be a `start`
state is `E0291` at the expression, and where it may be another one, a
`requires` or an `if` tests it, or it is proved at the call (§7.15.1). A constructor's rules read its parameters only
(there is no prior state, §7.25.1). The **start state** of a constructor is the
abstract state it creates.

7.12.5 **Step relation** (refines §7.5). A change action is **enabled** in σ
when its guard holds in σ and its body, run from σ (§7.12.11), meets no
failure: every state it sets is set from one with a transition to it. The states it steps to are those its body can end in; a condition
on data may be true or false. A body that changes no state steps from σ to
σ. Field edits do not affect the abstract state. **[Lean]**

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
this is the order of their names in byte order. The state checker tries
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

7.12.11 **An action's body runs from top to bottom (decided 2026-12-23,
Niklas; replaces "values are worked out before the step", A2).** An
action's body is a function's body (§7.17): what can be written in both
means the same in both, and is run, checked and proved by the same rules.
What an action adds is that it may change the aggregate, and a line sees
every change above it:

```
action Order.addFee(fee: Int) {
    self.total := self.total + fee
    self.note := "now {self.total}"
}
```

With `total` 10 and `fee` 5, `note` is `now 15`. `self.total` means what
the field holds where it is read; to keep the value it had, name it first
(`let before := self.total`). `requires` reads the aggregate as it is when
the action is called.

**`self` (decided 2026-12-24, Niklas).** In an action and in a deletion,
their `requires` included, `self` is what it is of: the aggregate, or the
entity for an entity's deletion. All of it is read and changed through
`self`, and in no other way: a field `self.total`, a state `self.status:
Open to Closed` and `self.status is Open`, an entity of a list
`self.lines[key]`, a field of the state it is known to be in `self.owner`
(§7.12.12), another action `self.recount()` (§7.13.2). So a name alone is
always a parameter, a `let`, a `var`, or the name of a loop or a lambda, and
each of those may have the name of a field.

- A field or a dimension by its name alone is `E0225` with a `fix`, `self.`
  and the name, wherever it stands: as a value, as what a line changes, in a
  text, a lambda, a loop.
- `self` alone is a value: the whole aggregate as it is at that line, an
  `Order`, given to a function (`worth(self)`) or kept (`let before :=
  self`, then `before.total` is what the total was). It is used as a command
  uses an aggregate it holds (§7.58): it is not compared (`E0226`), its
  entities stay in the aggregate (`E0301`), and what is kept does not change
  (`E0252`). In an entity's deletion it is that entity.
- `self` changes field by field and state by state; `self := e` is `E0252`.
- `self` is a reserved word (§2.4). In an aggregate, an entity and a value
  the invariants keep reading the fields by their names alone: there a name
  is always a field, or of a lambda. A constructor, a function and a command
  have no `self` (`E0240`; in the invariants of an aggregate or an entity
  `E0225`).

`return` ends the action (or the deletion) there, and where another action
called it, that one goes on:
what was changed before it stays changed, and what follows does not run,
also from inside loops.

```
action Account.deposit(amount: Int) {
    requires {
        isOpen: self.status is Open
        positive: amount > 0
    }

    let total := self.balance + amount
    self.balance := total
    if amount > 100 {
        self.largeDeposits := self.largeDeposits + 1
    }
}

action Account.close() {
    self.status := Closed {
        finalBalance := self.balance
    }
}
```

- **Places.** What a line may change is a **place**: a field or a
  dimension of the aggregate (`self.total`), of a loop's entity
  (`line.quantity`), or of the entity a list has with an identity
  (`self.lines[line].quantity`), to any depth
  (`line.parcels[parcel].weight`). The identity is any expression
  (`self.lines["L1"]`, `self.lines[other.key]`). The changes are `place := e`,
  several at once `a, b := x, y` (every value is worked out before the
  first change; the same place twice is `E0241`; `place := State { f := e }`
  for a dimension, §7.12.3), `place.append(e)`, `place.remove(e)` and
  a deletion (`self.lines[line].drop()`). Each may stand anywhere in the body,
  and the same place may be changed more than once.
- **Rules.** Each rule of `requires` is read on its own, in any order (§7.19.9). One that looks an
  entity up (`few: self.lines[key].quantity < 100`) needs it to be there as a line of the body does, so
  what calls the action has that to prove too (§7.15.1).
- **Names.** An expression reads the parameters, the `let`s and `var`s
  before it, and what is of the aggregate through `self`. A `let` may not
  have the name of a parameter or an earlier `let` (`E0241`). A name that is
  none of them is `E0225`.
- **All or nothing.** A failure on any line ends the action, and the
  aggregate is as it was before the call (§7.15).
- **Invariants** hold before the action and after it, not between its lines
  (§7.8, §7.44): a body may set `self.total` first and the lines after.
- **Types and proofs.** Every expression is typed as in a function
  (§7.17.5); `f := e`, also in the braces of a state, needs `e` of the field's
  type (`E0226`, or the coercions of §7.17.5, so a refinement such as
  `Positive` is proved: `E0310` when the prover finds an example where it
  does not hold, §7.19). Rules on data are assumed while the body is
  proved, like a function's `requires`, so `requires { enough:
  self.balance > amount }` makes `self.balance := self.balance - amount` fit a `Positive` field.
  The fields the aggregate has when the action is called are assumed to
  keep their types' invariants.
- **Rules on data.** A rule is on data when it tests no states (§7.7) or
  mixes tests of states with data (§7.7.1), so
  `amount > 0` and `isBig(amount)` are on data. A rule on data
  has type `Bool` (`E0226`). It is part of the guard, and proved at every
  call like the others (§7.15.1). The state checker does not see data: it takes a rule on data
  as one that may hold, so the action may run wherever its rules on states
  hold.
- **`if` on data.** `if amount > 100 { } else { }` picks a branch by a
  `Bool` expression (`E0226` for another type). The state checker explores
  both branches; the action is dead (`W0302`) only when no way through its
  body can be taken from any reachable state.
- **When values are worked out** (§12.3): where they are written. A value in
  a branch not taken is never worked out.

7.12.12 **Reading a state's fields (2026-12-12, A2; 2026-12-24).** A field of
a state is read as a field of what the dimension belongs to, `place.field`,
where the state is known (§7.61.3): of `self`, of a loop's entity, of an entity
by its identity, of a parameter, a `let` or a lambda's name; in every body, in a
rule after the test that tells the state, and in an invariant.

```
action Ticket.finish(day: Int) {
    requires {
        assigned: self.status is Assigned
    }

    self.status := Closed {
        summary := "{self.title} done by {self.owner}"
        took := day - self.since
    }
}

action Ticket.close(day: Int) {
    requires {
        open: self.status is Open or Assigned
    }

    let started := self.since else day
    self.status := Closed {
        took := day - started
    }
}

function waitedFor(ticket: Ticket): Int {
    if ticket.status is Closed {
        return ticket.took
    }
    return 0
}
```

- **Type.** When every state the dimension can be in has the field with
  type `T`, `place.f` is a `T`. When one of them lacks it or has it as an
  `Option<T>`, it is an `Option<T>`: none for a state without it, so
  `self.since` above is an option in `close` (`Open` has no `since`) and a
  `T` in `finish`. States that disagree on `T` leave it unread.
- **Names.** A field of a state is read this way only when the aggregate or
  entity has no field of that name, and it is a field of the
  known states of one dimension only; otherwise it is `E0224`, which says
  the state that has it.
- **When.** The field is read where it is written, as every name is
  (§7.12.11): in the braces of a state that is set, the one before. That it is one
  a transition leads from is proved before the field is read.

7.12.13 **Changing an entity from its own data (2026-12-14, E8).** Inside
a `for each`, a field of the loop's entity may be given any expression,
and the expression may read that entity's fields by `line.field`, with
everything else §7.12.11 lets a value read (parameters, `let`s, the
aggregate's fields, the old state's fields of §7.12.12). Outside a loop,
a change by identity takes an expression too, `self.lines[line].price :=
price * 2`; there no entity is named, so it reads what any value reads.

```entia
action Order.raisePrices(factor: Int) {
    requires {
        isDraft: self.status is Draft
        atLeastOne: factor >= 1
    }

    for each line in self.lines {
        line.price := line.price * factor
    }
    self.total := self.total * factor
}
```

- **When it is worked out** (§12.3). Round by round, where it is written:
  `line.price` is the entity's field as it is on that line, so after
  `line.price := line.price * factor` it is the new price. A round that an
  `if` or the loop's `where` does not let through works nothing out.
- **Types and proofs.** The expression has the field's type (`E0226`); a
  refinement of the field is proved for every entity the loop can be at
  that reaches the value (under its tests of states), which keeps its
  type's invariants (§7.45), with the rules on data assumed (§7.12.11). An invariant of the aggregate that reads the list
  (`total = lines |> sum(lambda line => line.price * line.quantity)`) is
  proved with the changed entities (§7.45.9, §7.46): `raisePrices` above
  is proved with no hint, since the common factor comes out of the sum.
  An invariant of the entity itself that reads a field changed this way
  is proved with the value's expression on the entity as the round found it,
  with that entity's invariants assumed (§7.45.5): `line.weight :=
  line.weight + n` with `n >= 0` keeps `weight > 0`. This holds for a
  loop at any depth, also when the value reads an outer loop's entity
  (`parcel.weight := parcel.weight + line.quantity`), and an invariant of
  the outer entity or of the aggregate that reads the inner entities'
  data (`parcels |> all(lambda parcel => parcel.weight > 0)` on
  `OrderLine`) is proved with the changed entities too (2026-12-23, PLAN
  step 4).
- **Names.** The loop's name is read only inside its loop, and only its
  fields (`line.price`); it may not be the name of a parameter or a `let`
  (`E0241`). A dimension of the entity is read with `is` in
  `if` on states only (§7.14.6).
- **Nested loops** (2026-12-22, X1b). A `for each` stands in another at any
  depth (`for each parcel in line.parcels` inside `for each line in
  self.lines`), and a line in it reads and changes the entities of every loop
  around it: `item.count := item.count + n * parcel.weight *
  line.quantity`. The rounds of the inner loop run within each round of the
  outer one.

  ```entia
  action Order.addWeight(n: Int) {
      requires {
          some: n >= 0
      }

      for each line in self.lines {
          for each parcel in line.parcels {
              parcel.weight := parcel.weight + n
          }
      }
  }
  ```

- **States** (2026-12-22, X1b). A field of the state an entity is set to
  is given an expression like any field: by identity,
  `self.lines[line].status := Held { reason := n * 2 }`, and inside a loop
  at any depth, `line.status := Held { reason := line.price + n }`. A refinement of the
  state's field is proved there with what is known of the state before and the entity's
  invariants: with `openPriced: status is Open implies price >= 1`
  on the entity, `line.status := Held { reason := line.price }` fits
  a `Positive` field.

  ```entia
  action Order.hold(n: Int) {
      requires {
          atLeastOne: n >= 1
      }

      for each line in self.lines {
          if line.status is Open {
              line.status := Held {
                  reason := line.price + n
                  note := none
              }
          }
      }
  }
  ```

- **By identity at any depth** (2026-12-22; in loops 2026-12-23).
  `self.lines[line].parcels[parcel].weight := weight * 2`, and
  `line.parcels[parcel].weight := 1` inside `for each line in self.lines`. The
  entity is found where the line stands; that it is there is proved
  (§7.15.1).

7.13 **Actions that call actions (2026-12-26, G7; replaces the private actions
of E4).** An action may call any action of its aggregate:

```
// sales/Order.recount.action.entia
action Order.recount() {
    self.total := self.lines |> sum(lambda line => line.price)
}

// sales/Order.addLine.action.entia
action Order.addLine(line: OrderLine) {
    self.lines.append(line)
    self.recount()
}
```

There is one kind of action (decided by Niklas, 2026-12-26). Every one can be
called by a command and by the other actions of its aggregate, and every one
keeps the invariants of the aggregate, whoever calls it. What an aggregate
does not want a command to do is said by the action's `requires` and by the
invariants, not by who may call it. (Until then an action, a constructor
or a deletion could be marked `private`: that word is gone, with `E0229`,
`E0242` and `W0303`. `private` is a name like any other.)

7.13.1 **What is called.** A change action (§7.12.2) calls change actions of
its own aggregate. Not on `self`: a constructor, which makes a new one,
and a deletion of the aggregate, after which there is nothing to go on
with; both are `E0243`, at the name. A deletion and a constructor call no action (§3.6).

7.13.2 **Calls.** A body may contain
**calls** `self.name(arg, ...)`, each a statement: what an action does to
its aggregate starts with `self`, and what is called without it is a
function. A call names an action of the same aggregate (`E0228
unknown-action`, at the name, with a `fix` to the closest action
name as in §5.2, or with `self.` in front where that is missing).
Arguments are any expressions (§7.17) and match the callee's
parameters by position: the count must be equal (`E0230
argument-count`, at the call, with the callee's count in `expected`), and
each argument's type must be the parameter's type (`E0226`). A call is
written wherever a statement is: in `if`, `when` and loops, at any depth.

7.13.3 **A call runs where it is written (2026-12-23).**
Calling an action works out its arguments and runs its body on the
aggregate as it is then; the caller goes on with the aggregate the callee
left. So a dimension may move in the caller and again in the callee, and a
rule of the callee may test what the caller has just changed. The `requires`
of the callee are needs of the caller (§7.15.1). The whole is one step
(§7.5): a command sees the aggregate after the action it called. **[Lean]**

7.13.4 **No recursion.** The calls of an aggregate's actions must not form a
cycle (`E0231 recursive-action`). Each group of actions that call each other
in cycles is reported once: with a shortest cycle through the group's first
action in action order (calls tried in body order), at that action's call on
the cycle, with the other calls of the cycle in `related`. Without cycles
every action ends. **[Lean]** An action on a cycle, and every action that
calls one, is not checked further.

7.13.5 **The invariants hold after every action (decided by Niklas,
2026-12-26).** Every action is proved on its own, as a command calls it
(§7.44.3). Where another action calls it, the invariants of the aggregate, and
those of the entities in it, are proved again right after the call:

```
action Order.addLine(line: OrderLine) {
    self.lines.append(line)
    self.touch()        // E0310: after `Order.touch`, `totalIsSum` does not hold
    self.recount()
}
```

- *Before* the call they need not hold: the caller may be in the middle of a
  change, and `self.lines.append(line)` with `self.recount()` right after it is
  proved. So the callee's body is proved at the call from what is known there
  and not from the invariants: what it needs of them (the `requires` of a
  function it calls, a rule of a value it makes, an invariant after an action
  it calls itself) must follow from what the caller did.
- *Where they hold before the call*, as at the start of an action and right after another
  call, what is proved of the callee on its own is so there too: it keeps the
  invariants, and has what it needs, but for what it leaves to its callers (its `requires`,
  §7.15.1), which the caller still proves. None of it is proved again, so a row of calls is as
  easy to prove as each of them. What the callee is given counts too: an entity, or each one of a
  list, has to keep the invariants of that entity, as the callee's own proof takes it to. A copy
  (`let old := self.lines[k]`) taken while the line was being changed may not. Whether all this holds
  there is tried first; when it is not proved, the callee's body is proved at the call as above. **[Lean]**
  (`Entia.Run.calls_keep`; `action-calls/many-calls-in-a-row`)
- One that can be false is `E0310`, one that is neither proved nor shown false `E0311`,
  at the call, with the callee as a related place. It is the error of the
  action that makes the call, not of what calls that one. They are not
  asked of a deletion of an entity (`self.lines[line].drop()`), which is part of the
  change its caller makes.
- After the call they are known to hold, like a test there would say. **[Lean]**
- In a loop with such a call, the proofs find out by themselves which of the
  invariants every round keeps: of all of them, those that hold before the
  loop and, when they hold as a round begins, also as it ends. These are
  known at the start of every round and after the loop, without an
  `invariants` block: **[Lean]**

  ```
  for each line in newLines {
      self.addLine(line)
  }
  ```

- The state checker (§7.14.7) takes every change action, in action order
  (§7.12.8), and reads a called one where it is called. In an `E0300`
  counterexample, a move that a callee wrote carries `"via"`: the dotted names
  of the actions called, from the one the step calls down to the one that wrote the
  move (`["Order.stopFulfillment"]`); it is absent where the action can make that move in
  more than one of these ways. Moves are listed in the order they run. A
  called action is no step of its own in the path.

7.13.6 **Errors in callees.** A call to an action whose header or body has
an error is not checked further, and neither is the caller; the root error
is reported in the callee's file. A call that names an action whose file
exists but did not parse reports nothing. What is not proved of a callee's
body on its own is reported there and not at its calls again. What is proved
on its own and not at a call is an error of the caller: it is at the call
("in `Order.inner`, called here: ..."), with the place in the callee as a
related place. Only an error reported in the callee stands for the one at the
call: a warning there (`W0310`) never does.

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

7.14.1 **Entities.** `entity Name { members }` declares an entity: fields
and zero or more state dimensions. Its dimensions follow §6.1 and §7.1–§7.2
(`E0203`, `E0204`, `E0217`), and it may have invariants over them
(§7.14.8). An entity has
exactly one field marked `identity`, written in front of the field
(`identity lineId: String`), of type `String`, `Int` or `Date`, a value
of those, or a refinement of one (§7.35). An identity is **unique in its aggregate for each entity
type** (decided 2026-12-12; before, only within one list): no two entities
of one type have the same identity, whichever owned lists of the aggregate
hold them, so `lines` and `backorders`, both `List<OrderLine>`, never
share an identity. Entities of different types may. This also covers
entities owned by entities (§7.14.10). This is kept by proof, never by a
test when the program runs: what is appended must be shown to be new, and
the entities in what a constructor makes to have an identity each
(§7.15.1). So it is known of every aggregate: a test such as `order.lines
|> any(lambda line => line.code = p and line.status is Open)` tells about
the one line that `order.lines[p]` gives. A list that is a value of its own
(`[first, second]`, `order.lines |> append(line)`) may hold two with one
identity. An entity always has its identity: the
program sets it (a counter field of the aggregate numbers entities, in
plain Entia), and `Unidentified<T>` (§7.34) is for aggregates only. How a
store keys entities (a compound key with the aggregate's identity, or a
hidden key of its own) is the store's business, not the language's. A missing identity (at the entity's
name), a second one (at the second `identity`, with the first in
`related`), an identity of another type, and `identity` on a field of a
value or of a state are `E0233 invalid-key`, at `identity`
unless stated. An aggregate may mark one field `identity` too (§7.33, I4). (Before A1 the marker was `key`, written after the type.) A value is immutable: a
field of one whose type is a `state` holds a state (§7.1.3), which is not set by itself.
An entity lives only inside its aggregate. Its type may only be the
element type of a `List` field declared directly in an aggregate, called an
**owned list**, or the type of an action parameter (§7.14.3), as itself or
as the element of a `List` (§7.12.4). Any other use (a plain or `Option`
field, a field of a value or of another entity, a nested `List`, a
state-carried field) is `E0232 misplaced-entity`, at the type name. Its
`Identity<...>` is a value (§7.14.9).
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

7.14.3 **One entity, by identity.** `lines[p]` is the entity of the owned
list `lines` whose identity is `p`, any expression of the type
`Identity<Entity>` (`E0226` otherwise): a parameter `line:
Identity<OrderLine>`, `"L1"`, `other.key`.

**Reading.** `lines[p]` is a value like any other, in any body, of any
expression that is a list of entities: `box.lines[key].quantity`,
`lines[p].status is Open`. That the entity is there is proved: a
`requires` says so (`lines |> any(lambda line => line.code = p)`), an `if`
with that condition does, or `p` is the identity of an entity taken from
the list. In an action, a constructor or a deletion it is a need of the
body like the others, read or changed, also in one of its rules: what does
not follow there is proved at the call (§7.15.1). It is needed only on the
runs that come to read it: `c and lines[p].quantity > 3` needs it where `c`
is true. In a function and in a command it is proved where it is written,
as the position of `at` is (§7.40.2), and so it is in a `lambda`, which is
a function: there it is `E0311` for the rule `isThere` of `list[identity]`
(`E0310` with an example when it can be false).

**Changing.** In an action:

- `self.lines[p].d := T { ... }` sets dimension `d` of that entity, as §7.12.3
  says of the aggregate's.
- `self.lines[p].f := q` sets the entity's top-level field `f` (§7.12.2 rules;
  `E0224` for an unknown field). Setting the identity is reserved (`E0900`,
  construct `assign key`).
- `self.lines[p].f.append(q)` and `self.lines[p].f.remove(q)` edit the list field `f`
  of the entity, exactly as `self.f.append(q)` and `self.f.remove(q)` edit a list
  field of the aggregate (§7.12.2: `E0227`, `E0226`; `E0224` for an unknown
  field). Like `:=`, an edit needs the entity to exist.

The list must be an owned list (`E0224`). A body may change several
entities of one list, each by its identity, and one entity more than once
(2026-12-23). That the list has an entity with that identity, and that
the state it is in has a transition to the one it is set to, is proved
(§7.15.1).

`lines.append(e)` takes any expression of the entity type; the new entity is
in the start states its constructor named, with their fields (§7.25.3;
since 2026-12-12 any `start` state, §7.1). That its identity, and those of
the entities it owns, are new in the whole aggregate is proved at the
append (§7.15.1): no entity of the type has it, in this list or another, at
any depth. So an identity that an entity of another list has is free only
after that entity was dropped. Entities are only ever made by their constructors (§7.25.4),
so what is appended was made by a call of one, here or where it was
given.

**An entity belongs to the aggregate it was put in** (2026-12-24). What is
put in an aggregate is new: made by a constructor, and in no aggregate
yet. So an entity read out of an aggregate, in any way (`box.lines["L1"]`,
a `for each`, `at`, a `let`, a list with it in it, a function that gives it
back), is not given to a constructor or an action
that puts it in one, nor appended to another list of its own aggregate:
`E0301 entity-not-new`, where it is given or appended. To have one like it
elsewhere, make one: `Line.create(line.code, line.quantity)`. A
constructor may be given a new entity and return it or put it in what it
makes. A new entity given to two aggregates is two entities, both new.
A function that only looks at an aggregate gives nothing of it: what
`where` gives is as new as its list, whatever its condition reads. Which
parameters a function's result may have an entity of is worked out from its
body and from the functions it calls:

```entia
let more := fresh |> where(lambda l => not (box.lines |> any(lambda o => o.code = l.code)))
for each l in more {
    box.add(l)              // accepted: `more` has lines of `fresh` only
}
```

The proofs and the state checker (§7.14.7) rest on this rule: an entity that
comes in from outside an aggregate, as an argument of an action or of its
constructor, is in a state one of its own constructors makes it in, never in
one its old aggregate moved it to. This is asked of every call (`E0301`), wherever it stands: also in a
rule, a promise or an invariant, which only the proofs read
(`entities/old-entities-in-rules`). So `fresh |> all(lambda line => line.status is Open)`
is known of the lines a constructor is given when every line starts `Open`,
and needs no `requires`. Where an entity of an aggregate can be given, as to
a constructor of an entity or to a function, nothing is known of its states but its
invariants (cases `invariants/new-entities`, `invariants/old-entities-read`).

An entity of an owned list is removed by calling one of its deletions on
it (D1, 2026-12-09; written this way since A1): `self.lines[p].drop()`, where
`p` is an `Identity<Line>` and `drop` names a deletion
`deletion Line.drop() { requires { ... } }` beside the entity's file, with
the arguments the deletion takes (`self.lines[p].drop(limit)`). It
removes the entity with that identity, after the deletion's body has run.
That the entity is there and the deletion's rules hold for it (§7.25.2) is
proved (§7.15.1). A plain
`self.lines.remove(p)` on an owned list is `E0269 remove-needs-deletion`; an
unknown deletion is `E0228`, with a `fix` to the closest one. An entity without deletions cannot be removed. Replacing an owned list in a change action
(`self.lines := p`) is reserved (`E0900`, construct `assign owned list`).

A list may be changed any number of times and in any way, each line on the
list the one before left: append an entity, change it by its identity and
go through the list with `for each` in one action (2026-12-23).

7.14.4 **`for each`.** `for each x in self.lines [where c] { statements }` goes
through a list as in any body (§7.17.2). When the list is an owned list of
the aggregate the action is of, or of an entity in it, however it is
written (`self.lines`, `(self.lines)`, `line.parcels`,
`self.lines[p].parcels`), `x` is a
place: the current entity, which the body may change. Over any other list
(`self.lines |> where(...)`, a `let` that holds the lines) `x` is a value, and
`x.f := e` is `E0252`. The changes of `x`:

- `x.d := T { ... }`: sets a dimension of the entity (§7.12.3). That every entity
  a round comes to this line with is in a state with a transition to `T` is
  proved like any other need: `if x.status is Picked { x.status := Shipped }` ships
  the picked ones and leaves the others as they are. (Until 2026-12-28 a
  loop skipped the others without a word.)
- `x.f := p`: sets a field of the entity.
- `x.f.append(p)`, `x.f.remove(p)`: edit a list field of the entity
  (§7.14.3).
- `if` (§7.14.6).

The rounds run in list order over the entities the list has when the loop
starts. Every statement of an action's body may stand in the loop; a line
sees the changes above it and those of earlier rounds, so `total := total +
line.price` adds every price up. `x` is a place (§7.12.11). A line in the
loop may not add to or take from the list the loop is over, or change an
entity of it by identity (`E0235 not-allowed-in-for-each`): the entity
`x` names could be another or gone. `where c` is short for wrapping the
members in `if c { ... }` (any condition, §7.7). An empty list runs no
round. **[Lean]**

7.14.5 **Quantifiers (Q1, 2026-12-12).** `lines |> all(lambda line =>
line.d is S)` and `lines |> any(lambda line => line.d is S)` (or
`all(lines, lambda line => ...)`, §7.38) are atoms of a tag expression
(§7.7) usable in `requires` rules, `if` conditions and invariants; "none
is" is `not (lines |> any(...))`. `all` holds on an empty list, `any` does
not. `lines` must be an owned list (`E0224`), the lambda has one name and
its body is one test `name.d is S` of that name for the state checker to
read it as a quantifier (any other lambda, such as `lambda line =>
line.status is Picked and line.quantity > 0`, is data for it, §7.7); `d`
and `S` follow §7.3 on the entity's dimensions. A rule may read what the
body sets: `allPicked: not (lines |> any(lambda line => line.status is
Open))` together with a `for each` that sets the statuses is the intended
use.

7.14.6 **`if`.** The body member `if c { members } [else if c2 { ... }]
[else { members }]` is a function's `if` (§7.17.2): its condition is read
on the aggregate as it is where the `if` stands, one branch runs, and what
follows runs after it. A branch may hold any statement of the body, calls
included. **[Lean]**

7.14.7 **What the state checker follows.** Beside the state of every dimension of an
aggregate it knows, per owned list and per **combination** of states an entity of it can be
in, how many entities may be there: none, one, more, or any of
these. It starts knowing as little as it can and asks for more only where a rule or an action
depends on it:

- A constructor that is given a list may be given any number of entities in each combination
  they can start in (§7.14.3), and none in any other; so may an aggregate without
  constructors, which nothing makes yet. *What a constructor makes* is any of the literals of
  its type in its body, wherever they stand (a `let`, a `var`, a list, a loop).
- A condition such as `lines |> all(lambda line => line.status is Picked)` that depends on
  whether an entity in one combination is there is followed both ways: with none there, and
  with one or more. Combinations no condition asks about are never told apart.
- *By identity.* The first line that names an entity by an identity
  (`self.lines[p]`) takes one entity of any combination out of the counts and remembers
  its states; later lines on `self.lines[p]` change those, and a test
  of them is exact. Another identity `q` is either the same entity or one more
  from the counts; both are followed.
- *`append`* adds one entity in any combination a new one can be in; a deletion takes the entity it
  names away.
- *`for each`* takes the entities out of the counts one by one, in any
  order, runs the body on each, and puts it among the ones it is done with. Where no round
  reads what another one wrote, the rounds are worked out one by one instead.
- Two states that differ in one number only are followed as one from there on.

- Where more than 32 states differ in nothing but numbers, two of them are followed as one that says
  no more than what holds of both.

*Each question on its own.* The checker answers questions: which states of one dimension are reached,
whether one action can end well, whether a run breaks one rule. A question **depends on** the dimensions and
owned lists it asks about, on those that the actions which change one of these ask about, and so on. Only
these are followed; the others may be in any state. So two state fields of an entity that no
action asks about together are never followed together (`states/many-fields`), nor are 14 flags that each
follow another question (`states/unused-among-many`).

So what it costs follows the questions a program asks, not how many states it has: twenty states
with an action for each step take a tenth of a second (`states/many-states-broken`), where telling
all numbers of all combinations apart took a time that doubled with each state. It
leaves out no state a run can get to and may follow one that none does (§7.10).

An aggregate may have any number of states and lists. The state checker
runs a fixed number of lines for an aggregate, the same on every machine, which takes about ten seconds.
First each state field is followed on its own: a graph of its states and the moves between them wherever the
conditions on the rest may hold. What it rules out is `W0301` or `W0302` and is looked for no more. Then every question is
asked with all it depends on. The checker goes on first from the last state that showed something new, a state of a field or
an action that ends well, and it ends as soon as all that is not ruled out was found: so what is really reached is mostly found
in about as many steps as there are actions, whatever the number of combinations.
A question that depends on too much is asked again following less: only what the actions that
change what it asks about ask, then only what it asks itself. What is left out may then be anything, so what is not reached then is not
reached, but a state or action that may be, and that was not found before the checker gave up, is
`E0304` (§7.9). That is a program in which something is in fact never reached, which only shows when some hundred thousand
combinations are followed, or is reached in a way that is hard to find. One state field with 80 states and an action for
each step is finished, and so are 40 flags of which each hangs on the one before, and 30 flags that one action asks about
together. When that action can never end well, as two of the flags always move together and it needs them apart, 17
flags are finished and 18 are not. A run that breaks a rule is only to show, so of that nothing is an error: it is looked
for with fewer lines, with one and two entities in a list, and by the proofs alone (up to five calls, §7.47.1).
(Until 2026-12-25 it told all numbers apart, had a twin in Lean, and an `E0300` through a list could show a run
that no program makes, marked `"approximate"`. Until PR 80 the proofs assumed the states it found, and the owned
lists of one aggregate could have at most 8 combinations together.)

Reports. In `found`, each owned list shows its entities after the
aggregate's states: `lines: status is Picked ×1, status is Shipped ×2`, or
`lines: none`; lists of its entities follow with the lists on the way (`lines.parcels: ...`), all
entities of that list together. In `path` (§7.8.1), a change of an owned list is a move
object with `list` and `entities`: a move of entity states is `{ "list",
"dimension", "from", "to", "entities" }`, with `entities` `"one"`, `"each"` when it moved
all entities of a list that has more, or how many it moved (`"2"`); an
`append` is `{ "list", "to", "entities": "one", "edit": "append" }`, a
`remove` is `{ "list", "from", "entities": "one", "edit": "remove" }`,
where states are written like in `found` (`status is Open`); a creating step
adds `{ "list", "entities": "none" | "one" | "many" }` per owned list.
`W0301` also reports, at the state, entity states that no entity of the
owned list is ever in. An action that ends well from no state the aggregate
can be in is `W0302`.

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
the aggregate is `E0205`. One over the lists the entity itself owns is
§7.14.10. The invariant holds for **every entity of
every owned list of that entity type**, whatever constructors and actions made of the
owning aggregate: it means the same as a quantifier over the whole
condition would in the aggregate. It is proved like every invariant of an
entity (§7.45.3), for each constructor of the entity as well, so also for
an entity that no aggregate owns. A violation that a run gets to
is `E0300` at the part of the action or the constructor that breaks it, with the invariant in the entity's file in `related` (§7.8);
its message names the invariant with the list (`lines.shippedMeansPaid`),
and its path and `found` are the aggregate's (§7.8.1).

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
  (`order.pick("L1")`, `line = "L1"`; a number below 0 is one too, `-3`),
  as any literal takes the type expected where it stands, also where it
  chooses between functions or operators that share a name (§7.24.5) or
  between the cases of a choice, as for a refinement; and, for a command, its argument (§7.26.6),
  read as the base, one that is not (`abc` for an `Int` identity) being a
  `BrokenInvariant` with `invariant` `"Identity"`;
- `id.value` is the value it holds, of the base; it has no other field
  (`E0224`);
- an identity never fits where its base or anything else is expected: a
  parameter, `let` or result of type `String` given an identity, or the
  identity named inside a text (§7.30.2), is `E0226 type-mismatch`; show
  its value, `{id.value}`;
- no expression of its base becomes an identity except a literal: a
  `String` parameter, `let`, function result or text with names where an
  `Identity<OrderLine>` is expected is `E0226`, at the expression, also
  inside a `List` or an `Option`;
- it is compared with `=` and `/=` only with an identity of the same
  entity or a literal (`E0226` at the other side otherwise);
- the identities of two different entities never fit each other and are
  not compared, whatever their bases (`E0226`);
- it may be anywhere a value may, whether `E` is an entity or an aggregate: in a
  field of a value, a state, an entity or an aggregate, and in a value with
  type parameters, so `lines |> countBy(lambda line => line.id)` counts by it.
  (Before 2026-12-26 a field with the identity of an entity was `E0232`.) That the entity
  is still in some list is not known, as for the reference to an aggregate.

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

When the program runs an entity's identity is its base: the run form
(§11.3) has the base, and `id.value` and `Identity<E> { value :=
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
    self.lines[line].parcels.append(parcel)
}

// sales/Order.sendParcel.action.entia
action Order.sendParcel(line: Identity<OrderLine>, parcel: Identity<Parcel>) {
    self.lines[line].parcels[parcel].state := Sent
}

// sales/Order.ship.action.entia
action Order.ship() {
    requires {
        allPicked: self.lines |> all(lambda line => line.status is Picked)
    }

    for each line in self.lines {
        line.status := Shipped
        for each parcel in line.parcels {
            if parcel.state is Packed {
                parcel.state := Sent
            }
        }
    }
}
```

1. **Declaring.** A `List<E>` field of an entity, where `E` is an entity,
   is an **owned list** of that entity (§7.14.1 lifts `E0232` for it). An
   entity that owns itself, directly or through other entities, is
   reserved (`E0900`, construct `entity that owns itself`, at the type
   name). Identities stay unique in the aggregate per entity type, at any
   depth (§7.14.1).
2. **By identity, through several lists.** `self.lines[l].parcels[p]` names one
   parcel of one line; every step needs a parameter of the identity of that
   list's entity (`E0226`). After it come the members of §7.14.3:
   `.d := T` for a dimension, `.f := q`, `.f.append(q)`, `.f.remove(q)`, and
   `.drop()` with a deletion of the parcel's entity. `self.lines[l].parcels.append(q)`
   appends to the line's list (`q` of type `Parcel`). That the line and
   the parcel are there is proved (§7.15.1). As in §7.14.3, a
   body may name several identities of one list, and change one entity more
   than once; each line sees the lines above it, so two parameters that
   name the same line both change that line.
3. **Nested `for each`.** Inside `for each x in lines`, the member
   `for each y in x.parcels { members }` changes every parcel of every
   line. `x` and `y` are both places there (§7.12.11): either may change,
   and so may one parcel by identity (`x.parcels[p].weight := 1`) or the
   list itself (`x.parcels.append(q)`), inside any loop but one over that
   same list, as in §7.14.4 (`E0235`).
4. **Quantifiers read one level down.** In an entity's invariants, `parcels |>
   all(lambda parcel => parcel.state is Sent)` reads the entity's own list (§7.14.5).
   One inside another (`lines |> all(lambda line => line.parcels |> all(...))`)
   reads further down, at any depth: such a rule is proved (§7.44), as a
   rule on data is, since the states of a line do not tell those of its
   parcels. On the
   aggregate, `lines.parcels |> all(lambda parcel => parcel.state is Sent)` is `E0224` (the message
   says to write an invariant in `OrderLine` and quantify over `lines`).
   A condition in `for each` may read the loop entity's own lists, one
   level down (built 2026-12-22, E7):

   ```
   action Order.shipSent() {
       for each line in self.lines {
           if line.status is Picked and line.parcels |> all(lambda parcel => parcel.state is Sent) {
               line.status := Shipped
           }
       }
   }
   ```

   `all`, `any` and `no` over `line.parcels` read the line's list as it is
   there, like every condition (§7.14.4); `all` of an empty list is true.
   A list the loop entity does not own is `E0224` (with a suggestion). The
   aggregate's own check (§7.14.7) knows of a line its states and not its
   parcels, so there such a condition may hold either way, line by line;
   where the line itself is followed (item 5) it is read exactly, so
   the run to a broken `shippedMeansSent` is found for the same action with `any`. A condition there may read the entities of
   all the loops around it, at any depth: their data, and their states
   and lists alone or mixed with data (`where line.status is Open and
   parcel.weight > limit`; case `rules/outer-loop-states`). There is no
   limit on how many such conditions a loop has.
5. **What the state checker follows.** The aggregate is followed as before (§7.14.7): its abstract
   state counts the states of its direct entities. The entities of every
   owned list, at any depth, are then followed the same way, with one of
   them as what is followed: the body of every action is run as it is,
   and the checker keeps the states of that one entity and, when it owns
   lists, of its own direct entities (§11.2). It starts as its
   constructors make it. An invariant of an entity that reads its own lists
   is checked there; one that reads only its own dimensions may also be
   seen to hold from the counts of what owns it (§7.14.8). What the action
   does to the aggregate's own states and to this entity is known
   together, so a condition on the aggregate and a loop over the entities
   around it are read as they are. It leaves out no state an entity can
   be in and may follow some that none is in. The message of an `E0300` names the
   invariant with the lists on the way (`lines.shippedMeansSent`), its path
   and `found` are the aggregate's (`fulfillment is Shipped, lines: status is Shipped ×1,
   lines.parcels: state is Packed ×1`). `W0301`
   reports states that no entity of a list is ever in.
6. **The run form** (§11.1) has nothing of its own for a path: every step
   of it is found in its list and changed where it is.
7. **Running** (E7b): a change through a path runs like a change by key
   (§12.3, 3) one level at a time: every list on the path is read as it is
   on that line. That every level's
   entity is there, and in a state with a transition to the one it is set to, is proved
   (§7.15.1). A nested `for each` runs
   over the entities the loop entity's list has when that loop starts.
   Identities stay
   unique per entity type in the whole aggregate at every depth
   (§7.14.1).
8. **Proved.** Lean has the same check and proves it right of the
   aggregate and of the entities seen from the counts of what owns them;
   what is still open is in §11.2.

7.15 **What a call needs is proved where it is written (decided by Niklas
2026-12-23, "all requires are proven at build time"; built 2026-12-24,
G3).** An action, a deletion or a constructor never refuses when it runs:
a program in which one might be called where it may not be does not build.
Outside data that may not fit is met with an `if` and a `fail` in the
command (§7.60).

```entia
action Order.pickLine(line: Identity<OrderLine>) {
    self.lines[line].status := Picked
}
```

```entia
command pick(id: Identity<Order>, line: Identity<OrderLine>) {
    uses {
        FileDb
    }

    let order := FileDb.get(id)
    if not (order.lines |> any(lambda l => l.lineId = line and l.status is Open)) {
        fail NothingToPick
    }
    order.pickLine(line)
    FileDb.save(order)
}
```

Without the `if` this is

```
pick.command.entia:7:11: error[E0310] the identity `Order.pickLine` looks up is not in the list here when line = "L9"
```

and a second error of its own for the state that is set.

7.15.1 **What is needed.** There are six needs, each its own obligation
with its own message:

| need | where | message |
|---|---|---|
| a rule of `requires` holds | each rule of an action, a deletion or a constructor, also one of an action or of a deletion that a body calls | the rule `isPaid` of `Order.ship` |
| a state is set from one with a transition to it | `self.d := T`, on every place that has a state (§7.12.3) | `lifecycle` in `Order.confirm`, which goes to `Confirmed` only from `Draft`, is `Draft` |
| the same, where the state is not written there | `self.d := before` | the state that `Order.undo` gives `lifecycle` has a transition from the one it is in |
| what is made starts in a `start` state | a constructor's `d := life`, where the state is not written there (§7.12.4) | the state that `Order.create` gives `life` is a `start` state |
| an entity that is looked up is there | `self.lines[line]`, read or changed, at each level | the identity `Order.pickLine` looks up is in the list |
| an identity that is appended is new | `self.lines.append(line)`, at any depth, in the whole aggregate | the identity of what `Order.addLine` appends is new |
| the entities in what is made each have an identity of their own | a constructor's `return`, when what it makes owns lists | the entities in what `Order.create` makes each have an identity of their own |

**Where it is proved.** First in the body that has the need, with what its
own `requires` says and what is written before the need: an `if`, a
`return`, a loop's condition, what the body itself did. What follows there
is settled for every call. So an action may do its own test, and then asks
nothing of a call:

```entia
action Order.pickIfOpen(line: Identity<OrderLine>) {
    if self.lines |> any(lambda l => l.lineId = line and l.status is Open) {
        self.lines[line].status := Picked
    }
}
```

What does not follow there is no error yet, unless it is false on every run
that comes there (`E0310`, §7.64.6): it is proved at every call in
a command, with everything known at the call (§7.16.4). An action's own
`requires` is always proved at the call. A need holds for the lines after
it, as a test there would say: after an `if` or a `when`, that it held if
its branch ran; what a round of a loop needs is known after
the loop, never in it. The rule of a *function* that an action calls is no
need of the action: that call is written in the action and proved there. What a
*constructor* needs that an action, a deletion or another constructor calls is
a need of that body, like that of an action it calls: where the body does not
settle it, it is proved at the body's own call. The rules of the constructor
that a body calls, and of those that one calls, are each asked by name; what
is needed deeper than that is one need of the constructor that needs it,
"what `Line.base` needs in `Line.create`", so that a call asks no more things
however deep constructors call each other. In a function, a lambda, a
command, an invariant, a rule and a constant it is proved where the call is
written, as the rules of a function are.

**When it does not follow** the error is at the call, or with an example at the
argument that breaks it (§10.4), once for each need, with the place of the need
as a related place ("needed here"):

- `E0310` with the values of the command that break it, or without values
  when it is false on every run that comes to the call;
- `E0311` when it cannot be shown either way, as in a loop that changes the
  aggregate in a way that is not followed exactly, after a call of another
  command, or on what depends on what a function promises. After a loop
  in a command, what none of the actions called in it changes is as it
  was: a field, a list or the state of a dimension. An `if` with the
  same condition before the call settles it, and so does an invariant of
  the loop.

A call that no run comes to needs nothing.

**What is known at a call** is what the prover knows of every value
(§7.19.3): what a constructor or an action called before it made, the
`if`s around it, the `if`s before it that end in `return` or `fail`, what a
function in one of them gives, the invariants of the aggregate, and that
its entities each have an identity of their own (§7.14.1). Of an aggregate
that `get` gives, its identity is what was asked for; what `insert` gives
is what it was given, with its identity.

7.15.2 **Retired.** Until 2026-12-24 these needs were tested when the action
ran, and the command failed with `NotEnabled`, `NotFound` or
`DuplicateKey`. No program gives them any more. (`NotFound` of
`standard.failures` is another one: what `FileDb.get` fails with, §7.60.1.)
`E0246`, two entities with one literal identity, is `E0310` now.

7.15.3 **Checking.** Counterexample paths contain only steps that may run.

7.15.4 **What is left when a program runs.** An expression in an action may
overflow (`Overflow`) or nest too deep (`TooDeep`, §12.8). It ends the
command, which keeps nothing.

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
without parameters is written `command name()`. A command whose body has a member dropped for a syntax error
reports no `E0240` (cascade, §3.4).

7.16.2 **Calls of constructors, actions and deletions** (§7.28.2, §7.54.2),
in the order written:

- `Aggregate.name(args)` calls a constructor of the aggregate,
  `Entity.name(args)` one of the entity, in any expression (§7.25.4).
  `Aggregate` or `Entity`
  must be one of the program, imported where it is declared in another
  folder (§1.5; `E0262`); a name that is no aggregate, entity or effect is
  `E0218`, at the name. `name` must be one of its constructors (`E0228`,
  at the name, with a `fix`).
- An aggregate is a value: an expression gives one (`Order.create(...)`,
  `FileDb.get(id)`, `orders |> at(0)`, `maybe(n) else Order.create(...)`), and
  a `let`, a `var`, a list, an `Option`, the name of a loop over a list, a
  parameter of a command and what a command gives hold one. Actions and
  deletions are called on any name whose type is an aggregate. Which name is
  the one to go on with after a change is §7.28.2's.
- `x.name(args)` as a statement of its own calls an action or a
  deletion of the aggregate in `x` (`E0228` with a `fix`; `E0243` for a
  constructor). `x` must be a name whose
  type is an aggregate (`E0226` otherwise); an unknown name is `E0240`,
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
one of its branches deleted it. So is a later use by any other name that may
hold the same aggregate, unless the identities are shown to be different (§7.28.2). A deletion inside a loop of an aggregate
got before the loop is `E0244` too: it would run on every round. An
aggregate no store holds (one made by a constructor or given its
identity in this command, and not given to `insert`) is deleted by its
deletion alone. One a store holds is deleted through that store: what the
deletion gives is given to the store's `delete`,
`FileDb.delete(order.purge())`, or kept in a `let` until then (§7.28.3; decided
by Niklas 2026-12-23: an action or a
deletion never uses an effect, so only the command touches the store).
`order.purge()` alone on one a store holds is `E0299 store-deletion`,
and so is a store's `delete` of one no store holds. The deletion's result may
be kept there too (`let gone := order.purge()`), which nothing then asks for.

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
`fail`, a failure of an operation or of a command it calls that no `try`
catches, or an `Overflow` ends it with nothing kept (CONTEXT "Commands
coordinate across groups"). An `Overflow` on every run is a build error (§7.62).

**What a call needs is proved** (§7.15.1; 2026-12-24; from 2026-12-23 until
then only a call that fails on every run was an error). The prover reads
every command, in every branch of `if` and `when` and in every loop, with
what it knows there (§7.19.3), and it reads the body of every constructor,
action and deletion called on what the calls before it left: a state an
action moved an order to and a line it added are known at the next call.
What is needed and not known is an error at the call's name.

```entia
command twice() {
    let order := Order.create("A1")
    order.confirm()
    order.confirm()
}
```

is an error at the second `confirm`: the first moved the order out of
`Draft`. A call that no run reaches (inside `if x > 0 and x < 0`) is no
error. It holds wherever the call is.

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
(§1.3.1, `E0213`): `total.function.Order.entia`. The names of functions, commands
and constants on their own (§7.42.1) are unique in the program, together (`E0200`). A function may sit in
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
  reported as for a parameter. Of several names each may have a type:
  `let a: Int, b := x, y`;
- `name := expression` (X5), which gives the `var` `name` in scope a new
  value of its type (`E0252 not-a-var`, at the name, for a let, a loop's
  name or a parameter; `E0240` for another name);
- `a, b := x, y` (X5; decided by Niklas, 2026-12-09), which gives several
  `var`s new values at once: there are as many expressions as names
  (`E0100`), each name follows the rules of `name := expression` and is
  named once (`E0241`, at the second), and every expression is evaluated,
  left to right, before any name gets its value, so `a, b := b, a + b`
  reads the old `a`. `var a, b := x, y` and `let a, b := x, y` declare
  several names the same way: as many expressions as names, each what a
  `let` of one name takes, and the names are in scope only after the statement, so no expression reads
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
  scope at the loop, not `name`. `for each name in list where condition`,
  and the same after `first to last`, runs the block only for what the
  condition holds of: `if condition { block }` as the whole block. What the loop means needs no import:
  `count`, `at` and `-` are imported only where the program writes them
  (a position loop `0 to count(list) - 1` imports `-`);
- `return expression`, which ends the function with that value: its
  **result expression**, which must have the function's result type
  (§7.17.5);
- `if condition { block }`, optionally followed by `else { block }` or by
  `else` and another `if` (X4). The condition is an expression of type
  `Bool`. `if` and `else` are not reserved words;
- `when` on a value of a choice or an enumeration (§7.29.5), `repeat {
  block }` (§7.51), a call (§7.26.4), a change (§7.12.11), a state
  (§7.12.3) and `defer` (§7.32.3), each where §3.6 lets its meaning.

A statement **returns** when it is a `return`, a `repeat`, or an `if` with
a final `else` or a `when` whose blocks all end with a statement that returns. The body of a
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
| `a is none`, `a is Open or Picked` | whether an option holds nothing (§7.27.3); whether a dimension is in one of the states (§7.7) |
| `a is not none`, `a is not Open or Picked` | the opposite: it holds something; it is in neither state (§7.61.1) |
| `a else b` | the value an option holds, or `b` (§7.12.3.2); right-associative |
| `a + b`, `a - b` | left-associative |
| `a * b` | left-associative |
| `-a` | negation |
| `a.field` | the field of a value |
| `a.field(b)`, `a(b)` | a call of the function that a field keeps, or that `a` is (§7.50.3) |
| `list[a]` | the entity of the list with this identity (§7.14.3) |
| `a with { field := b }` | a copy of the value `a` with the named fields replaced |
| `a \|> name(b)` | the call `name(a, b)`, written as a chain (§7.38) |
| `name(a, b)` | a function call |
| `Name.name(a, b)`, `Name.name` | a call of an operation or a constructor; a constant (§7.42.3) |
| `Name { field := a }`, `Name` | a new value; one without fields (§7.29.1) |
| `[a, b]` | a list |
| `lambda a, b => c` | a function, as far as `c` goes (§7.39.2); `( )` around it inside a larger expression |
| `name`, a literal, `(a)` | a parameter or let, or a constant on its own (§7.42.3); `none`, `true`, `false`, numbers and strings as in §7.16.3 |

A comparison does not chain: `a < b < c` and `a = b = c` are `E0100` at the
second operator. `==` is `E0100` with a `fix` to `=`, and `not (a is B)` is `E0104`
with one to `a is not B` (§7.61.1). `with` is a word
with this meaning only after an expression and before `{` (it is not
reserved). In an argument list and in a `[ ]` list the trailing comma is
optional and the formatter drops it; a `Name { }` literal and a `with { }`
follow the trailing-comma rule (§3). There is no operator for division, and
none for text.

**The order in an expression** (2026-12-25). In every body, whether something
in it calls a command or not:

- The parts of an expression are worked out from left to right, in the order
  they are written: the operands of an operator, the arguments of a call
  (what gives the function first), the items of a list, `list` before `a` in
  `list[a]`, `a` before what replaces its fields in `a with { }`, and the
  fields of a `Name { }`, also of an aggregate, an entity and a state, in the
  order of the literal, not of the declaration.
- An expression that is written once is worked out once, however often what
  it means reads it: `box() is Yak or Zebra`, `when box() { }`, and `a > b`
  of a type with only its own `<`, which means `b < a` (§7.24.4): `a` is
  still first.
- What the table says is not evaluated is not worked out at all, so what it
  calls or makes does not happen.

It shows where an expression makes aggregates (§12.4.1), where it calls a
command (§7.26.4), and in which `Overflow` ends a run.

7.17.4 **Names.** A lowerName used as a value names a parameter or an
earlier let of the function, else a constant on its own (§7.42.3) or a function
(§7.39.3) (`E0240 unknown-name`, at the name, with a
`fix` to the closest parameter, let or constant). A call
names a function of the program (`E0247 unknown-function`, at the name,
with a `fix` to the closest function) and gives one argument per parameter,
in order (`E0230`, at the closing `)`).

A function may call itself in its body (X4); it is then proved to end
(§7.19.6). Functions must not call each other in a cycle of two or more,
and a function must not call itself in its own `requires`: each such
cycle is reported once, as `E0248 recursive-function`, at the name of the
function in the cycle whose file comes first in path order (§10.1), with
the other functions of the cycle in `related`. A refinement whose rules ask with `is` for
itself (§7.61.1) is in such a cycle too, also when it is alone in it.

7.17.5 **Types.** Every expression has one type. Where the place of an
expression says which type it must have (the result against the result
type, an argument against its parameter, a field of a `Name { }` or `with
{ }` against the field, an element of a list against the list's element
type, the other side of a comparison or of an arithmetic operator, an operand of
`not`, `and`, `or` and `implies`), a literal is read as in §7.16.3: an Integer fits `Int` and
`Decimal`, a String fits `String` and, when it is one, `Date` and
`Instant` (`E0245` otherwise), `none` and a value of type `T` fit
`Option<T>`, and `[ ]` fits a `List<T>` when its elements fit `T`. What else fits,
also inside a list, an option, a value or a function, is said in §7.63. Where
the place says nothing (the expression of a `let`, the left side of a
comparison whose right side says nothing either, the expression before
`.field` or `with`), an Integer is an `Int`, a Decimal a `Decimal`, a
String a `String`, a `[ ]` list with elements a list of the type of the
element that every other can be read as, in whatever order they stand (`[1,
2.5]` is a `List<Decimal>`, `[Cash, payment]` and `[payment, Cash]` are a
`List<Payment>`; a literal is read as what the others say, and of several that
say so the widest, so a `PositiveInt` and an `Int` make a `List<Int>`; of its first element's type where there is none, and the element that
is not of it is `E0226`), and `none` and the empty list `[]` are `E0249
type-not-known`, at the literal. For a comparison, the side that is not a
literal, `none`, `[ ]` list, or arithmetic on only such, says the type for
the other, unless only that one can be read as what the literal is (`cards = [payment]` compares two
`List<Payment>`); with two such sides the one that the other can be read as does
(§7.29.4: `[Cash] = [payment]`), and otherwise the left one. An Integer above
9223372036854775807 is `E0245` wherever it is read as an `Int`, also after
`-`.

- `+`, `-`, `*` and negation take two `Int` and give `Int`, or two
  `Decimal` and give `Decimal`. One operand says the type for a literal on
  the other side, as for a comparison, so `amount + 1` adds decimals when
  `amount` is a `Decimal`. Two literals are of the type that both can be
  read as: `1 + 2.5` and `2.5 + 1` are `Decimal`s.
- `<`, `<=`, `>`, `>=` take two `Int`, two `Decimal`, two `String`, two
  `Date` or two `Instant` and give `Bool` (§7.17.7).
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

7.17.7 **The order of texts, dates and instants** (2026-12-24; reserved
until then). `standard` declares `operator "<"(String, String)`, and
`standard.time` the ones of `Date` and `Instant`; `>`, `<=` and `>=` are
those of every type with `<` (§7.24.4), so the three types fit `Ordered`:
lists of them are ordered, and have a smallest and a largest.

- Of two texts, the first character that differs decides, by its Unicode
  scalar value: `"Z" < "a"`, `"z" < "é"`. A text is before every longer one
  that starts with it. No language's alphabet is followed.
- A date is before another when the day is: its text is (`2025-12-31`
  before `2026-01-01`).
- An instant is before another when the moment is: its text without the
  `Z` is. An instant has one text: zeros at the end of its fraction, and a
  fraction of only zeros, are left out of a literal
  (`"2026-01-02T10:00:00.50Z"` is `"2026-01-02T10:00:00.5Z"`), and of what is
  read from a store (§7.28.7), so `=` and `<` agree.

In the proofs each text has a place, a number, and one text is before
another when its place is less; no two texts share a place. So all that
holds of any order is known (what is before a text that is before a third
is before the third; of two, one is before the other or they are the
same), and texts written in the program are at places in their order.
Nothing else about characters is known: that `a < "b"` follows from `a =
"a"`, but not that there is no text before `""`. **[Lean]**
`texts_in_places` and `instants_in_places` in `proofs/Entia/Text/Order.lean`
prove that such places exist for the order as this section defines it.

The three are `intrinsic` for now, provisionally, as `trim` is: they wait
for ways to read a text's characters in Entia.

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
that follow §5.2; it may have no fields. `identity` is `E0233`.

7.18.2 **Where a shape is a type.** A shape may be named only as the whole
type of a function parameter. Anywhere else a type is written (a field of
a value, aggregate, entity, state or shape, a parameter of an action, a
function's result, and inside `List< >` or `Option< >` also in a function
parameter) it is `E0250 misplaced-shape`, at the name. `Name { }` with the
name of a shape is `E0226`: a shape is not built.

7.18.3 **What fits.** An argument for a parameter of shape `S` is an
expression whose place says no type (§7.17.5) and whose type is `S`, a
value, or another shape, that has every field of `S` under the same name
with a type that becomes the one of the shape (§7.63.1); it may have more fields, in any order. So
`pay: Card` fits a shape that asks for `pay: Payment`, `name: String` one that asks for `name:
Option<String>`, and `n: Int` one that asks for `n: Positive` where the rule of `Positive` is
proved of the field there (§7.63.7; `E0310` or `E0311` otherwise). In the body the field is what the shape says. (Until
2026-12-26, G9, the type had to be the very one.) An
argument that does not fit is `E0226`, at the argument, naming each field
that is missing or of a type that never becomes that of the shape. An aggregate or an entity does not fit a
shape yet, whatever fields it has (`E0226`).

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
invariant and its value or the rule and its function, at the part that makes
it false (§10.4), or where that is not known at the place (the
name of the value, the `with` expression, or the name of the function
called), with values of the parameters that make it false in `found` (as
`name = value`, at most six; fields of a parameter are `a.amount`, and an
`Option` parameter also has `name is set`). An obligation that is neither
proved nor shown false is `E0311 cannot-prove`, at that place: the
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

7.19.5 **In every body.** A value with invariants can be made wherever an expression
stands, in a command too, and its rules are proved there. Aggregates have invariants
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
not proved is `E0311`, and `E0310` only where a run breaks it that does not come to
such a call (§7.46.15). (That the result is valid is the
induction step: the function ends, and its own obligations are proved.)

7.19.7 **Loops in the proofs (X5).** A loop is not run by the proofs:
its body is read once, for a round about which this is known: the loop's
name is at least `first` and at most `last`; every `var` declared before
the loop that the body assigns holds some valid value of its type; and
every invariant of the loop held after the round before, and so did what
the proofs guess of the rounds and prove (§7.46.16).

`invariants { name: expression }` at the start of a loop's block states
what every round keeps true, one rule per invariant. The expression of a
rule has type `Bool` and reads
what is in scope at the loop and the loop's name; names are unique within
the loop (`E0216`); an `invariants` block elsewhere in a function is
`E0100`. Each rule gives two obligations, at its name: it is true **before the first
round**, with the loop's name being `first - 1`; and it is true **after a
round** that did not return, given that it was true after the round
before (with the loop's name one lower). What a call in a rule needs itself (its
`requires`) is proved in both places too, without the other rules of the block
(§7.19.9). After the loop, when `first <=
last` and no round returned, every invariant is known with the loop's name being `last`: a round that
returns need not keep them, so of a run that returned nothing is known by them, also in what called
the function. And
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
result type; nothing else is known of it but what §7.46.16 finds, unless whether a round returns
hangs on nothing the rounds before left: such a loop is read exactly
(§7.43.5). An obligation that is not
proved and that arose after such unknown values came into play is
`E0311`, or `E0310` where a run breaks it too (§7.46.15); so is the after-a-round obligation. A loop
always ends: `last` is evaluated once.

7.19.8 **Rows of `if`s (2026-12-26, G10).** Niklas, 2026-12-26: "Ifs that
don't depend on each other shouldn't cause multiplication of scenarios".
A body with twenty `if`s in a row has a million ways through it. The
proofs do not go through them: they settle each `if` before the next.

```entia
action Order.change(a: Line, b: Line, c: Line) {
    if self.lines |> all(lambda line => line.id /= a.id) {
        self.lines.append(a)
        self.total := self.total + a.quantity * a.price
    }
    if self.lines |> all(lambda line => line.id /= b.id) {
        self.lines.append(b)
        self.total := self.total + b.quantity * b.price
    }
    if self.lines |> all(lambda line => line.id /= c.id) {
        self.lines.append(c)
        self.total := self.total + c.quantity * c.price
    }
}
```

Where the sides of an `if` or a `when` come together again, the proofs ask
whether what has to hold later holds there already. What does is known from
there on, and is all that is known of what the `if` changed; what it did not
change is known as before. So each `if` is a proof of its own size, from what
held before that one `if`, and a row takes time that grows with the number of
`if`s and not with the ways through them. **[Lean]** (`Entia.Run.row_keeps`)

What is looked for where an `if` ends:

- the invariants of each aggregate and entity that it changed, and of the entities these own;
- what the lines after it need, with every `if` and loop on the way there taken
  as leaving things as they are: the `requires` and the checks of the calls, the rules of the values made, and what
  the body promises where it gives its value: the `ensures` (§7.43, §7.52.2) and, of a constructor, the invariants of what it makes;
- where it is in a round of a loop, the loop's `invariants` at the end of that round;
- the same as if the plain lines after it changed nothing either: with `x := x + a` before each `if`, that `x >= 0` at the end is asked of
  what is added up at the end, and of what `x` is already, which is what the next `if` needs;
- that what the body reads again after each change of it is still what is there: the line that a loop over `self.lines` is at;
- what is needed inside a later `if` or loop, what the body gives in it included, where that was not proved without it.

The lines after an `if` are looked at only as far as the body surely gets. What a call made
says something of the `if`s before it only when there is such a value: a command that always
fails may promise a value of a type whose rules contradict each other, and from a value that
cannot exist anything would follow.

It works the same in every body and at every depth: an `if` in an `if`, an
`else if`, a `when` on a choice or a state, and an `if` one side of which
returns. A body that has one `if` only is read whole.

Where an `if` breaks something that held before it, the proofs wait: they settle at the end of the first `if`
after it where that holds again, and what changed since it last held is settled there together. So one
change may be written in several `if`s:

```entia
let isNew := self.lines |> all(lambda line => line.id /= a.id)
if isNew {
    self.lines.append(a)
}
if isNew {
    self.total := self.total + a.quantity
}
```

With `--certify` (§7.48) Lean re-checks every
proof the program relies on: of what was proved where an `if` ends, that is what a later proof uses.
For a loop over lines with many `if`s that was not done after more than four minutes when it
was last measured (2026-12-27, when `--certify` went on hold).

Nothing is refused for this. What is not proved so is proved of the body read whole, as
if this section were not there, and the errors and their examples (`E0310`,
`E0311`) come from that. What rests on the `invariants` of a loop that are not proved is asked of the whole body
too, for an example that breaks it; without one only the invariant is reported. Where a rule stays broken over many `if`s, as when a body appends all its lines
first and counts them after, the ways through these do count, and a
long enough row is `E0311`. No program writes anything for the proofs: there is no
syntax for what holds after an `if`.

In a loop with `invariants`, the `if`s of a round are settled as those of a body are, with
what the invariants say of the round before; after the loop they hold of what is known exactly of a place and of what is not, and so tie a total
to the list it counts. Inside a round of a loop that is read exactly (§7.46.1, §7.46.10) there is no
place to stop at, as such a round stands for all of them. What the `if`s of one round leave is said once
there (§7.46.11), and a test that reads what an `if` before it left has a name.

7.19.9 **Each rule on its own (2026-12-29, G27).** Niklas, 2026-12-29: "i think order should not
matter". No rule of a block is read with what another rule of that block says, so the rules may be
written in any order: whether a program is accepted, and what it does, never hangs on it. A rule says
itself when it applies, with `implies` (or `and`, or `or`):

```entia
function above(n: Option<Int>): Int {
    requires {
        big: n is not none implies n > 3
        there: n is not none
    }

    return n - 3
}
```

`big: n > 3` alone is `E0226`, above `there` and below it, and the message says what to write.

- **Which blocks**: `requires`, `ensures` and `invariants`, of everything that has one: a function, an
  operator, a command, a constructor, an action, a deletion, a value, a refinement, an entity, an
  aggregate, a loop. The rules that a combination takes from its sides (§7.31.3) are one block.
- **What is not known in a rule** is all that another one says: that an option holds something, which case or state something is
  (§7.61.3), so also which fields it has; and what a call or a value in the rule needs is proved without it
  (`first: at(self.sizes, 0) > 0` needs `count(self.sizes) > 0 implies` in front, or it is `E0310`).
- **What a rule does know** is what holds around its block: that the parameters are valid; in an `ensures`, the
  `requires` of the same body; in the `invariants` of a loop, what is known before the loop and, after a
  round, what all of them said of the round before.
- **After the block** all the rules are known together: the body knows everything that its `requires` says.
- **What a caller is told**: where several rules of one call do not hold, those that follow from one that is
  reported need not be reported too, so which are named may hang on the order; that something is, does not.

Since every rule of a block has a meaning whatever the others say, all of them are worked out where
data is read, once what is inside the value is sound (§7.37.1), and all that are broken are listed. `check_order` in `proofs/Entia/Core/Results.lean` is that in Lean: with the rules of
every type in another order, the same are broken.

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

An operator is a function with a symbol for a name (2026-12-25): it may have
type parameters (§7.22), take whatever a function takes, and share its symbol
with others for other types (§7.24.5). Only what follows here is its own.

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
Their types and the result type are those a function can have (§7.17.1):
values, built-in or not, a `List` or an `Option`, a type parameter, a shape,
an aggregate or an entity, a function type. The result need not be `Bool`
for a comparison. An operator of the program for types that the standard library
has it for is the meaning of the symbol in the files that do not import the library's; a
file that sees both is `E0200` (§1.5.4), so `+` between two `Int`s means one thing in a file.

An operator for a refinement of such a type changes nothing for its base (2026-12-26). It is
meant where the operands are of the refinement already, a literal read as the other operand
asks, and every other use is that of the base:

| with `operator "+"(a: Positive, b: Positive)` | is |
|---|---|
| `positive + positive`, `positive + 5`, `5 + positive` | the program's; the 5 is proved to be a `Positive` |
| `positive + int`, `int + positive`, `int + int`, `2 + 5` | the one for two `Int`s |

A file may see both. The operator's own body reaches the one for `Int` through a `let` with that type
(`let x: Int := a`), as may any other place. Of several for refinements the closest is meant (§7.24.5);
also in the rules of a refinement of `Positive`, where `value` is one. Where none is closest the use is `E0255`, and so is a `>` that stands for such a `<` (§7.24.4).

7.20.4 **Use.** An expression `a op b` or `op a`, where `op` is one of
§7.20.1, means

1. what the standard library declares for `op` and the types of the
   operands (§7.21.3), when it does: they are of one built-in type, or
   literals that can be read as that one, so `1 + 2.5` and `2.5 + 1` are 3.5
   whatever operators the program has;
2. or else the operator of the program that a call with the operands as
   arguments means in the same place, by the rule for functions that share a
   name (§7.24.5);
3. or else what the standard library writes once, where its body has a meaning for the
   operands (§7.24.4): `a > b` wherever `b < a` has;
4. or else nothing: `E0255 operator-not-declared`, at the operator, naming the
   operator, the operand types and, when several operators of the program fit,
   those. Where all operands are of built-in types it is `E0226`, at an
   operand, naming the types that have the operator (§7.21.4).

Under 1 and 2 an operand that is a literal (§7.17.5) is read as on its own
first and then as the other operand or the parameter asks. So with
`operator "+"<Item: Value>(all: List<Item>, item: Item): List<Item>`,
`names + "x"`, `[1.5] + 2` and `[] + 3` are lists. The expression of 2 is a
call with the operands as arguments, in order; its type is the result type,
and the place of what is proved for the call (§7.19.3) is the operator.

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
shapes `Type`, `Value`, `Ordered` and `Addable`, the operators of `Bool`, `Int`, `Decimal` and `String`, `remainder`,
`Int.zero`, `Decimal.zero`, and the operators written once for any type (`=`, `/=`, `>`,
`<=`, `>=` on `Item`). The rest is in a folder by topic, imported by its
path like any folder (§1.5.1): `standard.text` (`length`, `trim`, `isInt`,
`toInt`, `TrimmedNotEmptyString`, the `StructuredString` values),
`standard.time` (`Date`, `Instant` and their `<`), `standard.collections` (`List` and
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

In the standard library an operator may be `=` or `/=`; in a program it may
not (§7.20.1).

A program may declare what the standard library declares, and uses its own
where it does not import that one (§1.5.3.1).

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
`value TrimmedNotEmptyString` / `}`), and only then is its name taken
(§1.5.3.1). A diagnostic about it names its file in the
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
limits are the **kinds**:

- `Type`: any type;
- `Value`: a type whose values are compared with `=` (§7.17.5). An
  aggregate, an entity, `Unidentified<...>` and `Deleted<...>` are none, and
  neither is a list or an option of one. An `Identity<...>`, a state and a
  function kept in a value are values;
- `Entity`: an entity or an aggregate (every aggregate is also an entity), the
  whole type: neither a list of them, nor an `Identity<...>`, nor an
  `Unidentified<...>` is one;
- `Aggregate`: an aggregate.

A limit may also be a shape, of the program or of the standard library
(§7.24.2). Any other limit is `E0257 unknown-limit`, at the limit.

(Before 2026-12-26 `Entity` and `Aggregate` were `E0900` here, and a use was
not checked against `Value`.)

7.22.2 **Their names.** A type parameter is known in its function only:
in the types of the parameters, in the result type and, through them, in
the body. Its name must not be that of a type, a shape, a state or an effect that
its file sees (§1.5.2), and is declared once in its function:
otherwise `E0200`, at the name. Each type parameter must be in the type of
at least one parameter, so that a use says what it stands for: otherwise
`E0258 type-parameter-not-in-parameters`, at the name (the standard library's
`constantsOf`, whose type comes from the place, is the one exception, §7.42.9).
An operator has type parameters as a function has.

7.22.3 **The body is checked for every type.** In the body nothing is
known of a type parameter but its limit. An expression of a type parameter
can be named, given as an argument, put in a list, returned, and, with
the limit `Value`, compared with `=` and `/=`. It has no fields, is not
written `Name { ... }`, has no copy `with { ... }`, and no arithmetic or
ordering: each is `E0226` (`E0224` for a field). Comparing with the limit
`Type`, `Entity` or `Aggregate` is `E0226`, and so is giving a type parameter
where a call needs what its own limit does not promise: one limited to `Type`
where a `Value` is asked for, one limited to `Entity` where an `Aggregate` is.
One limited to `Aggregate` is given where an `Entity` is asked for, and any one
where a `Type` is. What is checked this way holds for every
use, so a use reports nothing about the body.

What a call or an operator of the program in the body means is decided there too, once
for every type (§7.24.5): with `kind<Item: Type>` and a `kind` for `Money`,
`kind(a)` in a function limited to `Type` is the first, also in its use with
a `Money`; and so is `kind` given by its name (§7.39.3), as in `items |> select(kind)`. (Before 2026-12-26 it was chosen again for each use, and could
then be one that does not fit the body.) What the limit asks for is that of
the type of each use (§7.24.3), and so is an operator that is written once for a
shape (§7.24.4).

With the limit `Entity` or `Aggregate`, `Identity<Item>` is a type too
(§7.14.9), and with `Aggregate` `Unidentified<Item>` (§7.34.4): of a parameter,
a result, a `let`, inside `List`, `Option` and a value with type parameters.
An `Identity<Item>` is a value: it is given on and compared
with another. What it holds depends on the entity, so in the body `id.value`,
`Identity<Item> { ... }` and a literal in its place are `E0226`. A type
parameter with another limit is `E0226` in `Identity<Item>`, at its name, and
one not limited to `Aggregate` in `Unidentified<Item>`.

```entia
function holds<Item: Entity>(ids: List<Identity<Item>>, id: Identity<Item>): Bool {
    return ids |> contains(id)
}
```

A function may call itself (§7.19.6) with its own type parameters
unchanged; with other types it is `E0900`, construct `call of itself with
other types`, at the call.

7.22.4 **A use.** A call of a generic function is written
like any call. The types of its arguments say what each type parameter
stands for, by the rule for the items of a list (§7.17.5): of all that is said
of it, the type that every argument that says something can be read as, in
whatever order they stand. What an argument says whose type is known without
help (a parameter, a `let`, a field, a call, a `Name { ... }`) comes before
what a number, a string or a list of such says, read as on its own; of
several the widest. So `same(Cash, payment)` is for two `Payment`s, `same(1,
2.5)` for two `Decimal`s, `same(amount, 3)` of a `PositiveInt` for two of
those, `3` being proved to be one. Where the arguments leave a type parameter
open, do not agree, or the call would then not give what its place asks for, the
type of the place says it, when every argument can be read so: `let pays: List<Payment>
:= [] |> append(Cash)`, `let price: Positive := pick(true, amount, 1)`. A place that
asks for an `Option<Payment>` says `Payment` too. An argument that is a function says it as well,
by what it takes and what it gives (§7.39.4): where what is said first does not suit every argument,
the type that does is meant, in whatever order they stand. So with `function app<Item: Type>(x: Item, f:
function(Item): Item): Item`, `app(card, f)` is for a `Payment` when `f` is a `function(Payment): Payment`. An argument that is such a
call itself is read by the same rule, at any depth: one whose own arguments do
not agree says nothing to the call around it, and can be read as a type when it
gives that type in a place that asks for it. So `let one: Payment :=
last(card, last(card, Cash))` is right in every order. Then every argument is checked
against its parameter with those types, as in any call (§7.17.4), and the
result has the result type with those types. So:

- two arguments that give one type parameter two types, neither of which
  both can be read as: `E0226`, at the argument that is not of the first;
- `none` or `[]` where nothing else, neither an argument nor the place, says
  what the type parameter stands for: `E0249`, as anywhere (§7.17.6);
- a type that is not within the limit of its type parameter: `E0226`, at the name of
  the function, naming the type, the limit and why (`` `Order` is not a
  `Value`, the limit of `Item` of `same`: an aggregate is no value ``). For
  a limit that is a shape §7.24.3 says what fits;
- a type that is no `Value` for a type parameter that a value with type
  parameters holds in the header, as in `function wrap<Item: Type>(item: Item):
  Box<Item>`: `E0226`, likewise. A value holds only values (§7.49.3),
  whatever the limit;
- a shape (§7.18): `E0226`, at the name of the function; a type parameter
  does not stand for a shape.

**One rule for every limit.** A limit is checked wherever a type parameter is
filled in, and there only: a call, also inside another call, after `|>`, in a rule, and
in every body; an operator (at the operator, §7.24.4); a function given by its
name (§7.39), at that name; the choice between functions of one name, where one
whose limit does not hold does not fit (§7.24.5); a value with type parameters,
where its type is written and where it is made (§7.49.3); and `Identity<...>`,
`Unidentified<...>` and `Deleted<...>`, whose limits `standard` declares.
The body is never where a use is told of its types.

A use of a function whose declaration has a diagnostic reports nothing
more.

7.22.5 **In the run form.** A generic function is not in the
run form itself. For each list of types it is used with there is one
function, named with them (`pick<Int>`, `pick<Money>`), typed as if it
had been written for those types; a call names that function. They follow
the functions without type parameters, in the order they are first needed.
The run form, the code generator and the reference executor see no type
parameters. **[Lean: nothing new reaches the run form]**

7.22.6 **Proofs.** What §7.19 proves is proved for each function of
§7.22.5. To the proofs a `String` is as unknown as any type (they know
only when two are equal), an entity and its identity included, of which the
body knows no more, so every generic function is also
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
value of the program, a function type (§7.50; `value KeepsZero refines
function(Int): Int { invariants { zero: value(0) = 0 } }`), or another
refinement. A `List`, an `Option`, a
shape, an entity, an aggregate, an identity (its rules are those of the type it holds, §7.35.1), an
`Unidentified<...>` or a `Deleted<...>` as the base is `E0260
invalid-refinement`, at the base; a field in a refinement is `E0260` at
the field: a refinement has no fields of its own. Refinements that refine
each other in a cycle, also through the fields of a value or where the base
names one inside a function type (`value Loop refines function(Loop): Int`), are
`E0208` (§5.3). The `invariants` block is optional; a refinement without it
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
- one of a function type is called, given and compared as its base is
  (§7.50); a lambda and the name of a function are read as the base, and are
  an obligation as below;
- an expression of the base type, or of a type the base refines, fits
  where the refinement is expected, and that place is an **obligation**
  (§7.19.3): every own rule of each refinement between the type found and
  the refinement, of the value there. A literal and built-in arithmetic
  are read as the base first (`return 0` in a function with the result
  `PositiveInt` is the obligation `0 > 0`). So for what a `List`, an
  `Option` or another type holds: a `List<Int>` fits a `List<PositiveInt>` where every item is
  proved to be one (§7.63.7);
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
parameter stands for one, the other does not fit it either (§7.22), also
where the place of the call asks for their base (`let all: List<Int> := [age] |>
append(quantity)`). To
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
not hold here when n = 0`), at the expression or the part of it that breaks
the rule (§10.4); one neither proved nor
shown false is `E0311`.

7.23.4 **Operators come from the base.** An operand of a built-in
operator or of an operator of the program (§7.20.4) is matched as its
base, and the result has the operator's result type: `n + n` of two
`PositiveInt` is an `Int`, which becomes a `PositiveInt` only where the
place asks for one and the obligation is proved. For `=`, `/=` and a
comparison, the other side is read as the base, but two siblings
(§7.23.3) are not compared: `name = id` of a `UserName` and an
`ExternalId` is `E0226`, at the right side, as is `/=`, `<`, `<=`, `>`
or `>=` of two siblings, but where the program has an operator for just those two siblings: with
`operator "<"(a: Net, b: Tax)`, `net < tax`, `tax > net` and `net >= tax` are its, and `tax < net` still is
`E0226`. One for what both refine is not for siblings. A literal
that an operand of an operator of the standard library gives itself (the operand,
an item of its list, after its `else`) is only compared or counted with, on
either side, so it is no refinement and has no obligation: `web = "A"`,
`(found else "A") = web`, `[web, "A"] = ["A", "B"]`. A literal inside a call or a
lambda there, or next to an operator of the program for the refinement, is one
as everywhere, and has it. Arithmetic of siblings is not limited: `net +
tax` of two refinements of `Decimal` is a `Decimal`. An operator of the
program may have a refinement as a parameter's type. Where the standard library has the
operator for the base, an operand of the base is not one for it (§7.20.3); elsewhere, as in
`rich + money`, it is proved to be one, as for a function (§7.24.5).

7.23.5 **What is known.** In the proofs of §7.19.3 a parameter, a field
or anything else of a refinement type is valid (§7.23.2): its rules are
facts, as the invariants of a value are.

7.23.6 **When the program runs** a refinement is its base. The
run form (§11.3) has the base wherever a refinement is named, and
nothing is checked at run time: the rules are proved when the program is
checked. They are worked out in a run only where the program asks for it, with `is` (§7.61.1), and
of what comes from outside (§7.23.9).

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

7.23.9 **From outside.** A refinement from outside the program is checked: a
command's argument by §7.26.6, what a store gives by §7.37.1.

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

Every type with `<` fits `Ordered`: `Int`, `Decimal`, `String`, `Date`,
`Instant`, and a value of the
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
- Its limit is `Type`, `Value`, `Entity` or `Aggregate` (§7.22.1): only a type
  within it fits the shape (§7.24.3). A shape is `E0900`, construct `shape
  limited by a shape`; any other limit is `E0257`; each at the limit.
- Its name follows §7.22.2 (`E0200`, at the name). It is known only in
  the types of what the shape asks for, alone or inside another type, as a type
  parameter is in a header: `function idOf(item: Item): Identity<Item>` with
  the limit `Entity`; in a field it is an unknown type. (Inside another type it was
  `E0900` before 2026-12-26.)
- Each operator and function the shape asks for has at least one
  parameter with it in its type, alone or inside another type: otherwise `E0261`, at the quoted operator or the
  name.
- A shape with only fields has no type parameter: one is `E0258`, at its
  name.

The other types follow §5.2.

7.24.2 **Only a limit.** A shape that asks for an operator or a
function, and every shape of the standard library, is not the type of a
parameter (`E0250`, at the name): the function would not know which
operator to use. It is written as the limit of a type parameter, `<Item:
Ordered>`, where a shape with only fields may be written too.

7.24.3 **What fits, and what the body may do.** A type fits a shape when

- it is within the limit of the shape's own type parameter (§7.22.1): with
  `shape Described<Item: Value>` an `Order` does not fit, whatever functions
  it has. A shape without a type parameter asks for fields only, which only values
  have so far (§7.18.3), so its limit counts as `Value`;
- it has every field of the shape, as in §7.18.3, where nothing has to be proved: an `n: Int`
  does not fit a limit that asks for `n: Positive`, as the header of a function speaks of a type and
  not of a value of it;
- for every operator the shape asks for, with the type in place of the
  shape's type parameter: the operator exists for those operand types (declared by the
  program, declared by the standard library, or written once with a body that has a
  meaning for them, §7.24.4), gives the result type asked for or one that becomes it with nothing to prove, and
  states no `requires`. Where the program has none for the very types, the one is meant that `a < b` would mean there: with a
  `<` for two `Payment`s only, `Card` fits `Ordered`, and `cards |> max()` goes by that `<` (G9). Two that fit as well are none;
- for every function the shape asks for, likewise: a function of that
  name for those parameter types (§7.24.5). One for exactly those types comes before
  one for their bases (`Int` for a `PositiveInt`). An operator likewise: of the program's for refinements
  the one that is meant for two values of the type (§7.20.3), whichever file declares it; or else
  the base's. So `orderBy` puts `Positive`s in the order that `a < b` says of them in a file that
  sees that `<`. In one that sees only the base's, `a < b` is the base's (§1.5.3.1), while a limit gets
  the same operator in every file. A `>`, `<=` or `>=` that a shape asks for follows the `<` that a shape gets
  for the same types (§7.24.4), and an operator of the program for it wins only where it goes with that one.

A use of a generic function with a type that does not fit is `E0226`, at
the name of the function, saying what the type lacks.

In the body of the function a type parameter limited by a shape has the
fields of the shape (read-only, §7.18.4), the operators and functions
the shape asks for, with the results it states, what is written once
for a shape that the limit itself fits (so `>=` with `Ordered`), and what the
limit of the shape's own type parameter allows: `=` and `/=` when that is `Value`,
`Identity<Item>` when it is `Entity` or `Aggregate` (§7.22.3). `Ordered` and `Addable`
(§7.42.5) are for any `Type`: an aggregate with a `<` of its own fits `Ordered`, so
a function limited to `Ordered` does not compare with `=` (`E0226`; before
2026-12-26 every shape allowed it), unless its header puts the type parameter in a
value (`counts: List<Counted<Key>>`): it then stands for values only (§7.22.4), and is a
`Value` in the body. What the limit says of a field, an operator, a function or a constant is its type in the body, also in a use
where the type itself says a narrower one: with `shape Paid { pay: Payment }`, `item.pay is Card` is a question
for an `Order` whose `pay` is a `Card` too. Any other operator on it is
`E0255`, at the operator. A call of a function the shape asks for, or a use of
its operator, is one when a type parameter with that limit is in the type of an
argument; its arguments are then read as those of any function (§7.22.4): `none`, `[]`, a
literal, a lambda and a function by its name are for the types the shape
states. Of several that the shape asks for under one name the closest is meant, or
the one for the place, by the rule of §7.24.5. Where they do not fit, and no other
function of that name is for them, or where several fit as well, it is `E0247` (`E0255`
for an operator), naming the shape. In a use it is the function or operator with
exactly the types that the shape states: with `nm(item: Item, n: Decimal)` in the shape,
`nm(item, 3)` never is one that the program has for an `Int`. In the run form the function exists once for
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
such an operator is a use of its body, with the operands in place of the
parameters (§7.21.4). So the one rule for all operands (2026-12-26):

| for these operands | means | and has a meaning where this has |
|---|---|---|
| `a > b` | `b < a` | `b < a` |
| `a <= b` | `not (b < a)` | `b < a` |
| `a >= b` | `not (a < b)` | `a < b` |

It asks nothing else of them; the header says what a type that fits `Ordered`
gets in a generic function and in another shape (§7.24.3), not that the operands of a use
are of one such type:

- `card > Cash` is `Cash < card`, with only an `operator "<"(a: Payment, b:
  Payment)`; the same for lists, options, functions, states, entities and aggregates.
- What the `<` `requires` is proved at the use (§7.19.3): `price >= limit`
  where it is known that both have one currency, and `E0310` or `E0311` elsewhere,
  as for `price < limit`.
- The operands may be of two types. `operator "<"(a: Weight, b: Int)` gives
  `weight >= 3`, `3 > weight` and `3 <= weight`. It does not say when `3 <
  weight`, so `weight > 3` and `weight <= 3` have no meaning without an
  `operator "<"(a: Int, b: Weight)`. (`weight > 3` is not `not (weight < 3)`, which is true
  for a weight of 3 too.)
- A `<` that does not give a `Bool` gives none of them.

Where the `<` has no meaning, or several fit equally well, the use is `E0255`, at
the operator, naming the `<` that is needed. Where all operands are of built-in types it is
`E0226` (§7.20.4).

**An operator of the program's own wins.** A program may declare the operator
(`operator ">"(a: Weight, b: Weight): Bool`, also for two types), for instance to
compute it faster; a use for those operands is then a use of that operator
(§7.20.4), but in a file that sees the standard library's and not that one
(§1.5.3.1). It must mean the same: where the body written once has a meaning for its
parameters, it is proved to give what that body gives, for all values for which
its `requires` hold and what the body needs does (the `requires` of the `<`, and
that an operand is of a refinement that it takes). When that can be false it is `E0310`, at the quoted
operator, with example values; when it is not proved, `E0311`. The rule
has kind `agrees`, the shape as its name, and the operator as `of`
(§10.1). `>`, `<=` and `>=` on `Int` and on `Decimal` are such operators
of the standard library itself: they stay `intrinsic`, and a test of the
compiler proves them equal to the bodies above.

It wins only where it goes with the same `<`: where the `<` that the body uses for the types of
its parameters, in the file of that operator, is the one that it uses for the operands, in the
file of the use. So `a < b` and `a > b` are never both true. With `<` for two `Card`s and another `<`
for two `Payment`s, a `>` for two `Payment`s is proved to agree with the second.
`card > other` of two `Card`s is then `other < card`, by the first, and
never by an order that `card < other` does not follow.

The same holds of the standard library's own `>`, `<=` and `>=` on `Int` and `Decimal`, which go
with its `<` on them. Where a file sees an `operator "<"(a: Int, b: Int)` of the program in place of
the library's (§1.5.3.1, §7.20.3), `2 > 1` is `1 < 2` by that one, and needs the import of
`operator ">"(Item, Item)`. With one for a refinement `Positive` of `Int` the same holds of what that
one is for: `positive > 1`, and not `value > 0` of an `Int`.

An operator of the program with type parameters wins too, for each list of
types it is used with, and is proved to agree for each of them. So does one that takes a
function (§7.39), for each function that it is given: for all that the function reads of where it is written.

7.24.5 **Functions that share a name.** Several functions may have one
name when each is for other parameter types. Each is in its own file,
which names the types of its parameters as every function's does
(§1.3.1): `function describe(of: Money): String` in
`describe.function.Money.entia`, `function describe(of: Int): String` in
`describe.function.Int.entia`. The name of such a function, in `rule.of`
and in the run form, is that of its file without `.entia`; a function
whose name no other file of the program or of a library has keeps its plain name
(`describe`).

A call `describe(x)` is matched by its arguments, as follows, and a use of an
operator by its operands (§7.20.4). No function for them is `E0247`, at the
name, naming the types. Such a function has at least one parameter (one
without, beside others of its name, is `E0200` at its name). Functions
that share a name must not call each other in a cycle (`E0248`,
§7.20.5).

As of L3 (Niklas, 2026-12-12: a program has its own `sum`), such a
function may have type parameters (§7.22), a `List` or an `Option` as a
parameter's type, and parameters that take a function (§7.39), and it
may have the name of a function of the standard library. A function
**fits** a call when it has as many parameters as the call has
arguments and each argument fits its parameter: a parameter that takes a
function is fit by a lambda with as many names, and by the name of a function or
an expression that gives one (§7.50) of the type that is asked, any other by an
argument of its type, where a refinement is of its base's type (but never of
another refinement that it cannot be proved to be, §7.23.3), an identity by an identity of
its entity or a literal of its base (§7.14.9), a shape is fit by
what has its fields (§7.18.3) and a type parameter stands for what the arguments
say (§7.22.4), within its limit (§7.24.2). A literal is read as on its own for this (§7.17.5: an Integer is
an `Int`). Where no function fits so, the literals are read as what the
parameters ask (`describe(3)` finds the one for a `Decimal`), and where still none
does, every argument is what it can become there: `describe(Cash)` finds the
one for a `Payment` (not when the file sees a function of that name that the
compiler provides, which is meant then). All this is asked of the functions that
the file sees first, and only when none of those fits of the others (§1.5.3). Of functions that differ in what they ask a lambda to give
only, those fit that its expression can be read as. The call means

1. the function without type parameters that fits, when there is one, or else the
   one with type parameters that fits. Of several the **closest** is meant: the one
   that is no further than any other for each argument, and closer for one; where
   they are the same for all, the one written for fewer types (`List<Item>` before
   `Item`; of two that differ in their limits only, the narrower limit: `Aggregate`
   before `Entity`, each kind before `Type`, a shape before the limit of its own type
   parameter).
   For an argument, the very type is closest; then a type that it already is one
   of (a base of its refinement, a shape), of two of those the one that is one of
   the other; then a refinement that it has to be proved to be, of two of those
   the wider one; then a type it becomes another value of (a `Decimal` of `3`, a
   `Payment` of `Cash`), of two of those the one for which nothing has to be proved, and then the one that becomes
   the other: `Payment` before a choice of the cases of `Payment` and more, or before an `Option<Payment>`;
2. where none fits, or several and none is the closest, the place of the call is
   asked too: it says what type parameters stand for (`[card] + Cash` where a
   `List<Payment>` is expected, §7.22.4), and tells apart those that give
   what it asks from those that do not. Several that are left are `E0247`, at the
   name, naming the types and those functions (`E0255` for an operator): which
   one runs never rests on the names of files;
3. or else, when the name is that of a function that the compiler
   provides (`count`, `at`, `append`, `length`, `trim`, `isInt`,
   `toInt`, `remainder`), that one, with its own errors, unless the file sees
   only the program's of that name and the arguments are not for the provided one;
4. or else nothing: `E0247`, as above.

A program's function or command may have the name of a function of the standard
library, and a function its parameter types too (§1.5.3.1). A call of such a
name is of the command where the file does not see that function.

7.24.6 **Nothing new when the program runs.** Shapes, limits, and the
choice of operator or function are settled when the program is checked.
The run form, the code generator and the reference executor see calls of named
functions and the built-in operators, as before. **[Lean: nothing new
reaches the run form]** The proof of §7.24.4 is the prover's (§7.19.4, trusted
as stated there).

7.25 **Constructors and deletions (decided 2026-12-09, D1).** Creating
and deleting are their own concepts beside actions. Design notes: CONTEXT
"Constructors" and "Deleting is a database effect"; plan: PLAN D1. What is
still open is in §7.25.5.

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
- Every way through the body ends with a `return` of the new `Type { ...
  }` (`E0267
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
  `E0240`), and their refinements are proved (§7.19), and the rules themselves
  where the constructor is called (§7.15.1). Run (§12.3): the values are
  worked out in the order written (the `let`s, then the fields and start
  states as they are written, §7.17.3), and an `Overflow` there ends the command
  (§12.2); only then is the aggregate made. The invariants that read
  data are proved with the rules known (§7.44.3).
- **`if`** (2026-12-22, X1b-2): a constructor may branch with `if`,
  each branch ending with its own `return` (§7.57).
- **The body** is that of a function that gives a `Type`: loops, `var`,
  `when`, several places at once, a `return` anywhere. What it gives may be
  named first (`let made := Order { ... }`, then `return made`), and every
  `return` gives a new one: it made it itself, or another constructor or a
  function that calls one did (`return Order.create(key, "none", 1)`;
  `E0267`). What the constructor gives is the type of what it returns, through
  calls and `let`s: every return gives an `Order`, or every one an
  `Unidentified<Order>` (§7.34.2); both in one constructor is `E0267`. A
  constructor of an entity has the same body since X1b (§7.54); its
  `requires` is proved at the call too (§7.15.1).
- The state checker's initial states are the start states the
  constructors return, in constructor file order.
  Without a constructor they are every combination of the `start` states of
  the dimensions, whatever values their fields have.
- A constructor is called in any expression (§7.25.4); it only makes the
  aggregate, and a command gives it to a store (`FileDb.insert`, §7.28.3).

7.25.2 **Deletions.** A **deletion** says when an aggregate or entity may
be removed. It is a top-level declaration, one per file. What says it is
its `requires` (§7.7; a rule may read the data of
the aggregate or entity it deletes, alone or mixed with tests of its
states):

```
// sales/Order.purge.deletion.entia
deletion Order.purge() {
    requires {
        isCancelled: self.lifecycle is Cancelled
    }
}
```

- The file is `Type.name.deletion.entia`, beside the type's file; the name
  space is shared with actions and constructors.
- A type may have several deletions, one per purpose. A type without a
  deletion cannot be deleted.
- The conjunction of the rules is the deletion's guard (§7.12.7). The
  body may hold any statement (§3); it changes nothing but its own `var`s
  (`E0243`), since what it is of is gone after it. It is the same body for
  an aggregate and for an entity (2026-12-24): its parameters, rules and
  lines run where the deletion is called, so an entity's deletion that
  fails, say with `Overflow`, fails the action.
- **A rule of an entity's deletion that reads data** (2026-12-22): it may
  read the entity's fields (`enough: self.quantity > 5`), mix them with tests
  of its states (`self.status is Open and self.quantity > 5`) or test the entity's
  own lists (`self.parcels |> all(lambda parcel => parcel.shipping is Sent)`),
  which the entity's tags do not decide. A drop works each such rule out
  on the entity its keys name, at any depth (`self.lines[line].drop()`,
  `self.lines[line].parcels[parcel].drop()`), as it is on that line. That the keys name
  an entity and that every rule holds for it, those on states included, is
  proved (§7.15.1). The rule is typed once, on the entity's
  fields, as the entity's invariants are (§7.45). Every action may
  drop such an entity.

  ```entia
  deletion OrderLine.drop() {
      requires {
          enough: self.quantity > 5
          mixed: self.status is Open and self.quantity > 5
          sent: self.parcels |> all(lambda parcel => parcel.shipping is Sent)
      }
  }
  ```
- A deletion gives a `Deleted<Order>`, and a store's `delete` takes a
  `Deleted<...>` (the only way to get one): an aggregate a store holds
  is deleted with `FileDb.delete(order.purge())`, or with
  `let gone := order.purge()` and `FileDb.delete(gone)` on every run after it
  (§7.28.3); one no store
  holds with `order.purge()` alone (§7.16.2). Either way the run's trace
  shows `deleted` (§12.4) and a later use is `E0244`.

7.25.3 **Entities.** Constructors are the only way to make an entity (no
entity record literals, `E0268`), and an entity leaves its owned list
only through one of its deletions, `self.lines[line].drop()` (`E0269`,
§7.14.3). An action makes one where it needs it:
`self.lines.append(OrderLine.create(sku, 2))`. An entity constructor names
every start state like an aggregate's (A1), any state marked `start`
(§7.1; `E0291` for another, `E0223` for a dimension left out), and gives
that state its fields: `status := Open`, or `status := Backordered { expected :=
expected }`. A deletion's rules are proved at each
use (§7.15.1). The proofs read the deletion as what it does (§7.45); the state
checker lets it remove any one entity it may name, so it leaves no run out.

7.25.4 **Calling a constructor (2026-12-24).** A constructor is a function
whose result is the aggregate or the entity it makes, an `Order`, an
`Unidentified<Order>` (§7.34.2) or an `OrderLine`. `Order.create(args)` is an
expression, in every body and every place that takes one: a `let`, an argument,
a list, a condition, a `return`, a lambda, an `else`, an invariant, a rule of
`requires` or `ensures`, a constant.

```entia
action Order.addLine(sku: Identity<OrderLine>, quantity: Int) {
    self.lines.append(OrderLine.create(sku, quantity))
}

function sample(key: Identity<Order>, sku: Identity<OrderLine>): Order {
    return Order.create(key, [OrderLine.create(sku, 1)])
}

command placeOrder(key: Identity<Order>, quantity: Int) {
    uses {
        FileDb
    }

    if quantity <= 0 {
        fail NothingOrdered
    }
    FileDb.insert(Order.create(key, [OrderLine.create("L1", quantity)]))
}
```

- The arguments are expressions, checked against the parameters as for every
  function (§7.17.5: `E0230` for the count, `E0226` for a type, and the
  obligations of §7.23.3 for a refinement). An unknown name is `E0228` with a
  `fix`; a deletion or an action there is `E0243`.
- What it `requires`, and that the entities in what it makes each have an
  identity of their own, is proved at every call (§7.15.1).
- Constructors and functions that call each other in a circle, or one that
  calls itself, also inside a lambda, are `E0248`, at each constructor's name:
  what it makes would never be finished.
- What it gives is **new** until it is put somewhere: held by a `let` of a
  command (§7.16.2) or put in an aggregate (§7.14.3, `E0301`).
- A failure while it runs (`Overflow`) ends the function or the command that
  called it.

**Run form** (§11.1). A constructor is a function in `functions`, with the
name `Order.create`; the `creates` and `drafts` of its aggregate's or entity's
`bodies` are its places among the functions, and a call is a `Call`. `Make`
puts a new aggregate in a slot of a command.

7.25.5 **Open.** Moving or
copying an entity to another aggregate (parked, CONTEXT "Moving
entities");
who may insert or delete an aggregate of another group; references to a
deleted aggregate; whether values get named constructors.

7.25.6 **Shared constructors.** What several constructors share is a
constructor they call: `Order.single(key)` ends in `return Order.base(key,
1)`. It is one like the others, and a command may call it. (Until
2026-12-26 a constructor could be marked `private`; the word is gone from the
language, §7.13.)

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
  operation **without a result** is called as a statement of its own; where
  a value is needed it is `E0226`. A call of an operation **with a result**
  is an expression of that type, and stands wherever one does
  (`Console.write(trim(Console.ask("Name?")))`); as a
  statement of its own it is `E0226` at the call, with `expected` saying its
  value must be named, since a value is never dropped;
- `return` without an expression, which ends the command. `return` with an
  expression in a command that gives no value, and `return` without one in
  a body that gives a value, are `E0100`. Unlike a function's body, a command's body need not end with a
  `return`.

A command has no `requires` (`E0243`, §3.6). It creates aggregates and entities and calls their
actions and deletions as §7.16.2 and §7.28.2 say. It calls functions as
an expression does (§7.17.3).

**The order of what is called.** What an expression calls (operations,
commands, §7.52, and what `try` stands before, §7.60.4) is done when the
statement runs, in the order it is read: from left to right, what a call is
given before the call itself. So
`Console.ask("First?") = Console.ask("Second?")` asks the first question
first. A call is not done where its value is not needed:

- on the right of `and`, `or` and `implies`, only when the left does not
  settle it already; on the right of `else`, only when the left has no value;
- in an `else if`, only when the conditions before it were false.

What is given to a call after `try` is done before the `try`: a failure in
it is not one of the call's, and is not caught. A condition is computed once,
before its blocks; the first and last number of a loop, and the list it goes
through, once, before the first round.

What is only computed is worked out where it stands, in the same order (§7.17.3):
in `order.total + bump(order).total`, where `bump` changes the order it
is given (§7.52.1), the first `total` is the one before the change, and in
`[Order.create("A-1", 5), makeOrder("A-2")]` the order `A-1` is made first
(§12.4.1); so it is with the values of `a, b := ...`, the first and last number
of a loop, and an `Overflow`: a call that is read after it is not done. The
whole `order` handed on before such a call (`[order, bump(order)]`) is out of
date after it (`E0303`, §7.28.2). (Until 2026-12-25 only what reads something
the call changes was worked out before it.)

A call of an operation in the body of a function or an operator is `E0277
effect-in-function`, at the effect's name: functions are pure. So it is, in
a command, in what is only computed: the function a `lambda` writes, the
`invariants` of a loop and `ensures`. Such a function is given to others,
which call it as often as they like, or never.

**Parameters.** A command may have parameters (`command play(seed:
Int)`), with or without a `uses` block, of any type, as a function may
(§7.52.1). One whose parameters all have a type that is **typed in one word**
can be started from the terminal, where their values are typed and checked
(§7.26.6). These types are `Int`, `Decimal`, `String`, `Bool`, `Date` and
`Instant`, every refinement or enumeration of one (§7.23, §7.53), at any
depth, and the `Identity<...>` of an aggregate or an entity that holds one of
these:

```entia
command report(day: Date, limit: Decimal, order: Identity<Order>) {
```

`entia run report 2026-12-25 99.50 A-1001`. Every other type (a value with
fields, a choice, a state, a `List`, an `Option`, an identity of several fields, an
aggregate, an entity, a function) is not typed in one word: how such a value is typed is
left out for now (Niklas 2026-12-25: "lets skip that support for now"). A
command with such a parameter runs when another command calls it, and
starting it from the terminal is an error (§7.52.1). Until 2026-12-27 only
`Int`, `String` and `Bool` could be typed, and any other type was `E0900` in a
command that no command called.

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
code 2). An argument is one word, read as a value of its parameter's type and
checked **as what a store gives is** (§7.28.7, §7.37.1), by the same code: a
word is what a store's file would have for the value, without the quotes.

- For a `String` it is the text as it is.
- For an `Int`, the word without spaces around it is an optional `-` and
  decimal digits, within the range of `Int`.
- For a `Bool` it is `true` or `false`.
- For a `Decimal`, a `Date` or an `Instant` it is a text that a store reads
  as one (§7.16.3, §12.8): `99.50`, `2026-12-25`, `2026-12-25T10:00:00Z`; an
  instant is read in its one form (§7.17.7).
- For a refinement, an enumeration or an identity it is a word of the type
  under it, which must then keep every rule on the way (§7.23.2, §7.53.2,
  §7.35.1).

When one or more arguments are not such a word or break a rule, the run does
not start and fails with `BrokenInvariant` (CONTEXT "Outside input is checked
at the boundary"), listing every broken rule of every argument, in the
order of the parameters and, for one argument, as §7.37.1 says (the
rules of the refinement it refines first, and its own only when those hold): `{ "name": "BrokenInvariant",
"fields": { "broken": [ { "parameter": "day", "type": "Future", "invariant":
"afterStart" } ] } }`. `type` and `invariant` are the type whose rule it is and the
rule's name, as in §7.37.2. For a word that is no value of the type under the
refinements, `type` is the parameter's type and `invariant` the name of the type
under them (`"Date"`), or `"Identity"` for an identity.

When the command ends, by a `return` or at the end of its body, the exit
code is 0; when it fails (a call's failure, `Overflow`, `TooDeep`,
`EndOfInput`, `BrokenInvariant`), 1. What the tool prints after the
command's own text is its **result** (§12.4), on a line of its own (after
a line break when the last text written did not end with one), indented
unless `--compact`: when the command failed, when the run made aggregates
that no store was given (§12.4.1), or with `--trace`. Otherwise nothing more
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
| `entia.argument` | `(index: i32, length: i32) -> i32` | 1 and the cursor (§7.28.7) on argument `index`, when it is a word of the type named in memory (`Date`), or 0 |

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
with what reading their arguments needs (each parameter's type, with its
refinements, whose rules are those a store's values are checked against), their
`uses` block and their body; `remainder` is the expression `Remainder`.
Every command is there, with all it does (aggregates and stores: §7.28.8). Their meaning is `proofs/Entia/Core/Effects.lean`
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
host. `entia --executor ...` runs a command as §12.7 says. One kind of run the
reference does not say the end of: it works out the rules a program is
proved to keep, and a rule whose numbers grow past the largest `Int` on the
way (`n + 1 > n`) ends no run of the compiled module (§12.3); the reference
stops there with exit code 2, unless the run itself ends with `Overflow` or `TooDeep` after it.

7.26.9 **Not yet.** Other effects (`Db`, `Time`, `Random`, `Http`, `Log`);
effects in jobs, endpoints and queries; supplying a stand-in effect in a
test (`using`). (A loop without a bound came in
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
run fails with `EndOfInput`, a value that `try` gives (§7.60.4). Nothing is
asked again and no message is written. `E0278 answer-not-readable` is no longer reported (the code is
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

7.27.3 **`is none`.** `e is none` is an expression of type `Bool`: an option
is `none` or what it holds, and `is` asks which (§7.61.1). `e` is any
expression whose type is an `Option<T>`: a parameter, a `let`, a loop's
name, a call, a field (`pick(flag) is none`, `box.note is none`; `E0226`,
at the expression, for another type, expecting an option; also where
§7.27.4 already gave it the type `T`). It is true when the option
holds nothing.

7.27.4 **What a test tells the rest.** Where `place` is known to hold something
(§7.61.3), `place` has the type `T` and is the value the option holds: in the
`else` of `if place is none`, after an `if place is none` whose block returns,
in the block of `if place is not none`, in `amount > 3` of `amount is not none
and amount > 3`. So after the test no unwrapping is written. Where it is not
known, `place` stays an `Option<T>`. In the proofs (§7.19.3), where `place` has
the type `T` it is a valid `T`, and the conditions of the chain are facts as
before, so for a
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
otherwise. `b` is a `T` or an `Option<T>` (or `none`), so `Option<T> else T` is a
`T` and `Option<T> else Option<T>` is an `Option<T>`. Where what `a` holds and `b`
are of two types, the result is of what its place asks for, when both can be read
as that, and otherwise of the one of the two that both can be read as, as for the items of a list
(§7.17.5): `card else payment` is a `Payment`, whichever side has it. Where the place asks for an option
and `b` is none, `a else b` is what that option holds: `let n: Option<Int> := x else 4` holds `4` where `x` is
`none`. `else` binds tighter than a comparison and looser than
`+` and `-` (`a else b >= c` is `(a else b) >= c`, `a else b + 1` is `a
else (b + 1)`), and chains to the right: `a else b else c` is `a else (b
else c)`, the first that holds something. `b` is worked out only when `a`
holds nothing. A left side that is not an option is `E0226`. It is an
expression like any other: in functions, commands, `let`, `requires`,
invariants and after `:=` in actions. The run form is `Else { of,
otherwise, keep }` (`keep` when the result is an option); in Lean
`Expr.orElse`, typed by `ExprTy.orElse` and `ExprTy.orElseKeep`, and
covered by the type soundness proof (`eval_sound`).

7.27.7 **Not yet.** A way to say why text is not a number; other conversions of
text (`Decimal`, `Bool`, dates).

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
    FileDb.save(order)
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
intrinsic atomic operation FileDb.save(changed: Aggregate)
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

- An aggregate is a value (§7.16.2). Its type is the aggregate, with its
  identity set by the constructor (§7.33), or an `Unidentified<...>` that a
  store gives its identity (§7.34).
- `x.name(args)` as a statement of its own calls an action or a
  deletion of the aggregate in `x` (`E0228` with a `fix`; a deletion of one a store holds is given to the
  store's `delete` instead, §7.28.3, `E0299` otherwise). `x` is a `let`, a
  `var`, a loop's name or a parameter whose type is an
  aggregate (`E0226` otherwise). When the action succeeds, its result replaces
  the aggregate in `x`. A store that has the aggregate keeps it
  as before until the command saves it (`FileDb.save(x)`, §7.28.3).
- `x.field` reads a field of the aggregate (not a dimension, `E0224`).
- The identity is a field like the others, `x.number`, read as an
  `Identity<Aggregate>` (§7.33.3). There is no `x.id` (S2 had one, given
  by the store; gone with I8, §7.36).
- An aggregate is a value for everything that only reads it: `x.field`, an
  argument of a function, an item of a list. It is not compared (`E0226`).
- **One name to go on with (2026-12-24).** Several names may hold the same
  aggregate (`let last := orders |> at(0)`, a `var` given a `let`, a loop's
  name and the list it walks), and a change is made to what one name holds.
  From then on that name is the one to go on with, and every other that may
  hold the same aggregate is out of date: using it is `E0303 out-of-date`, at
  the name, with the change in `related`. So it is `E0303` to read or change
  `orders` after `last.confirm()`, and to call an action on a name a store was
  given by another one. A name that is only read makes nothing out of date.
  A `save`, by the command or by one it calls, keeps what its name holds and changes nothing of it, so it makes no
  other name out of date and may be done again by any of them, but it is a use: `FileDb.save(orders |> at(0))` after `last.confirm()` is
  `E0303`. Only where no store held the aggregate before does a `save` do what an `insert` does: the name goes
  on as the store's, and to change one of the others is `E0303`. A parameter counts there as one no store may hold,
  whatever the callers give: in a command, go on with the name that was saved.
  After a deletion the others are `E0244`, and after an `insert` or a
  `withIdentity` of an `Unidentified<...>`, `E0289`. This follows every way
  through the command: what one side of an `if` changed is out of date after
  the `if`, and what a round changed is in the rounds after it and after the
  loop. A `var` that is given another value holds that one.

  ```entia
  var newest := Order.create("A-1")
  let orders := [newest, Order.create("A-2")]
  for each order in orders {
      order.confirm()
      FileDb.insert(order)
  }
  ```

  Each round changes its own item, so all is well inside the loop; after it
  `orders` and `newest` are out of date.
- **Which names may hold the same aggregate (decided by Niklas, 2026-12-28).** It does not
  matter how a name came to hold it. Names hold the same one when it went from one to the other
  (`let same := order`, an item and its list, what a command is given and gives back). Two that a store gave,
  or was given, may hold the same one too: `FileDb.get(id)` twice, `FileDb.all()` and then `get`, an
  `insert` of `order` and then `get(order.number)`, two items of one list, a parameter and what the
  command gets itself. They do unless the program shows that their identities are different, by any test that
  comes before the change:

  ```entia
  command transfer(fromId: Identity<Account>, toId: Identity<Account>, amount: Int) {
      if fromId = toId {
          fail SameAccount
      }
      let from := FileDb.get(fromId)
      let to := FileDb.get(toId)
      from.withdraw(amount)
      to.deposit(amount)
      FileDb.save(from)
      FileDb.save(to)
  }
  ```

  Without the test, `to` is `E0303` where it is used after `from.withdraw(amount)`. It is proved as a
  promise is (§7.19), where the change is made, so a test after the change is too late. What is known of a store
  counts: no two aggregates that `all` gives have the same identity, and one that `insert`
  took has an identity that no other had. So two items of `FileDb.all()` are two
  (`orders |> at(0)`, `orders |> at(1)`), and the parts of a list divided in two (`where` with a test and with its opposite) have none in
  common. A list with the same items in another order (`orderBy`) has each item once too (§7.46.17), so a
  loop over it may change them.
- Made anew each time a call runs, an aggregate is one of its own each time: the rounds of a loop and
  the items of a `select` do not share it. Two that no store has are two, whatever their identities, and so are
  two of different stores.
- **A called command** may change what its caller holds without being given it, by getting it
  from the store itself: after `reserveAll(id)` an `order` got before is `E0303`, unless that command and those it calls
  are shown to change no aggregate with its identity: their bodies are read for it, up to 1,000 calls for one call in a
  command, and past that it is not shown. To two parameters of which it changes one, a command is not given the same
  aggregate: that is shown where it is called (`E0303`), and in its body the parameters are two.
- A list that may hold an aggregate twice is not walked by a loop that changes the items: the second round
  would have the one from before the first (`E0303`, at the list).
- **An aggregate got again is as the command left it (decided by Niklas,
  2026-12-28).** Within a run, an aggregate of a store is one, however often and
  in whatever way it is loaded: `get` and `all` give it with every change
  that was made to it, saved or not. So

  ```entia
  for each line in lines {
      let product := FileDb.get(line.product)
      product.reserve(line.quantity)
      FileDb.save(product)
  }
  ```

  reserves both quantities where two lines have the same product, and would without
  the `save` too, though the store would then keep neither. A change is
  seen everywhere in the run: by a command that is called, and by the caller of
  one that made it. What is known of an aggregate is known of it when it is got again: after
  `if order.total <= 10`, `FileDb.get(order.number).total <= 10` is known. So it is of one that a called command got from that store and
  gives back, where its `ensures` says which it is (`result.number = id`), and where others were changed or deleted since,
  also by called commands, that are shown to be others. Where they may be the same one, nothing is known by it. In a
  loop, that those changed in the turns before are others is shown where the first name is read after the change (`order`
  here; then it is asked of every turn). What a call after `try` that failed changed is undone
  (§7.60.5).
- **Each store has its own aggregates.** An aggregate is of one store: the one that
  gave it, or the first that a made one was given to (`insert`, `save`). Given to
  another store it stays where it was, and that store gets one of its own, as it is
  at that line: what is made of either later is not seen in the other. So
  `MemoryDb.insert(order)` of an `order` that `FileDb` gave makes no name out of date.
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
result in any expression: `if FileDb.exists(id) and FileDb.get(id).total > 3`):

- `FileDb.insert(x)`: `x` is any expression that gives an aggregate
  (`FileDb.insert(Order.create(...))`, `FileDb.insert(orders |> at(0))`;
  `E0226` for anything else). Where it is a name, that name goes on holding
  it. The aggregate is put into the store, kept by its identity
  (§7.33.4). From then on `x` is **stored**. `insert` of an
  `Unidentified<...>` gives it its identity first (§7.34).
- `FileDb.save(x)` (Niklas 2026-12-25; the only way a change is kept): `x` is any expression that gives an
  aggregate with its identity (`FileDb.save(order)`, `FileDb.save(confirmed(order))`; `E0226` for
  anything else, an `Unidentified<...>` too, which `insert` takes). What `x` is now replaces the aggregate the
  store has with that identity. When the store has none, the command fails with `NotFound { id }`, so `save` never adds an
  aggregate and never undoes a deletion. Where `x` came from does not matter: one a constructor made, or
  another store gave, replaces the one of this store in the same way. From then on `x` is stored. `save` is a
  statement of its own and gives no value (`E0226`). It keeps `x` as it is at that line: a change
  after it needs a `save` of its own. A change that is never saved is lost to the store when the command
  ends, and nothing reports it (whether something should is open: PLAN.md, "To review with Niklas").
- `FileDb.get(id)`: the aggregate with that identity. When the store has
  none, the command fails with `NotFound { id }`. The let is stored.
- `FileDb.exists(id)`: whether the store has an aggregate with that
  identity.
- `FileDb.all()`: every aggregate of one type in the store, in the order
  of their identities (§7.33.4). The type comes from the place the value goes: `let
  orders: List<Order> := FileDb.all()`, or an argument of a function that
  takes a `List<Order>` (`total(FileDb.all())`). Where the place says no type
  (a `let` without one, `count(FileDb.all())`) it is
  `E0249 type-not-known`, and a type that is not a `List` of an aggregate
  is `E0226`.
- `FileDb.delete(gone)`: `gone` is what a deletion gave, a
  `Deleted<Aggregate>`: the call itself, `FileDb.delete(x.purge())`, or a `let`
  that keeps it, `let gone := x.purge()`. The deletion `purge` runs where its
  call is, on the stored aggregate in `x` (its rules are proved there,
  §7.15.1), and `delete` takes the aggregate out of
  the store by its identity; `x` is gone as after any deletion (`E0244`
  after it, §7.16.2). Only a deletion's call gives a `Deleted<...>`, so
  `delete` takes nothing else (`E0226`), and nothing leaves a store
  without a deletion whose rules hold. When the store has no aggregate
  with that identity (one another store holds), the command fails with
  `NotFound { id }`. `x` must be stored: for one no store holds the
  deletion alone deletes it (`E0299`). Whether a store holds `x` is
  known on every path: where the paths of an `if` or a `when` that reach
  what follows meet (a side or a case that returns does not) and a
  store holds `x` on some of them only (an `insert` or a `save` on one side), neither
  way of deleting it fits, and both are `E0299`. Where `x` is one of a few (what
  a function or a command gives back of what it was given), the answer must be the
  same for each of them, and mostly is. `delete` is a statement of its
  own and gives no value (`E0226`).
- **What a deletion gave is given to the store** (2026-12-24). Between
  `let gone := x.purge()` and `FileDb.delete(gone)` the store still has the
  aggregate (`exists` is `true`). One name holds what a deletion gave, and every
  run that goes on from the deletion gives it to a store's `delete` while that
  name holds it: before the name's block ends, before a `return`, and before
  the name, a `var`, gets another. Otherwise the store would keep what was
  deleted: `E0299`, at the deletion. A run that fails keeps nothing, so a
  `fail` is no such end. Given twice, as in a loop that the `let` is outside
  of, is `E0244`. A `var` outside a loop may be given in one turn and get the
  next deletion for the turn after, as long as the last one is given too.
  `gone` has nothing to read: it is used in no other way (`E0226`), and
  `Deleted<Order>` is written only as the type of such a `let` or a `var`
  (`E0298` elsewhere). Of an aggregate no store holds, `gone`
  may stay unused.

  ```entia
  let gone := order.purge()
  if wanted {
      Console.write("Deleted {number}.")
  }
  FileDb.delete(gone)
  ```
- `insert` of an aggregate whose identity the store has (one given to it before, for
  example) fails the command with `AlreadyStored { id }`. Only what this store has counts:
  `MemoryDb.insert(FileDb.get(id))` gives `MemoryDb` one like that of `FileDb`.

`for each name in list { ... }` (§7.17.2) walks a list here as in a
function, `FileDb.all()`'s too. `name` cannot be assigned; an action called on
it changes what it holds in this round.

Within a run, what a command reads is what it did: `get`, `exists` and
`all` see the aggregates it inserted, saved and deleted before, and each as it is after its last change
(§7.28.2).

7.28.4 **All or nothing.** What a command does to a store is kept only when
the command ends without failing: the store's `commit` block runs then
(§7.32.2), and only then. When it fails (a `fail`, `NotFound`, `AlreadyStored`, `Overflow`, `EndOfInput`, ...), the store is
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
aggregate with the highest number of a type whose identity is an `Int`, the file also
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

What the program does not use stays as it is written: the digits of a
number (`1.50`, `1E+3`, a number past the largest `Int`) and the order of the
members; only blanks and the way characters are escaped become those of
§12.4. Of a member that is there twice, the last value counts. A file that is not
UTF-8, not JSON, or has lists and objects more than 2,000 levels deep (128 before 2026-12-29), is
refused with a `reason` that says at which character (`db.json is not JSON: it
stops being JSON at character 12`). When the file cannot be opened or read at all, the
`reason` ends with the words of the operating system.

Nothing is written that could not be read again: a run that gives a store an aggregate which would nest deeper than that in the file, or
changes one that a store has so that it would, fails with `TooDeep` (§12.8). `MemoryDb` does the same.

`MemoryDb` keeps the same in the memory of the host, which starts empty:
for `entia run` that is each run, for a host that runs many commands (a
web server, later) for as long as it runs.

7.28.7 **Running.** `entia run [<dir>] <command> [<argument>...]` runs a
command with stores as §7.26.6 says. An argument for an
`Identity<Order>` is read as its base (§7.33.2); one that is not is a
`BrokenInvariant` with `invariant` `"Identity"`. A failure of the store is
reported like any other, the identity as JSON: `{ "command":
"confirmOrder", "result": "failed", "failure": { "name": "NotFound",
"fields": { "id": "A-1001" } } }`.

The compiled module imports, from the module named after the store
(`FileDb` or `MemoryDb`), the operations of the table below; text and
JSON cross in memory from address 0 as in §7.26.6. Reading an aggregate is
done by the module through a cursor the host keeps on the JSON it found.

| Import | Type | Meaning |
|---|---|---|
| `insert` | `(type: i32) -> i64` | the next number of the identity named in memory (`Order/number`, §7.34.5) |
| `save` | `(length: i32)` | keep the aggregate in memory, named as it is asked for (§7.33.6) |
| `get` | `(length: i32) -> i32` | 1 and the cursor on the aggregate with the identity named in memory (§7.33.6), or 0 |
| `all` | `(type: i32) -> i32` | the cursor on the aggregates of the type named in memory (§7.33.6); their count |
| `change` | `(length: i32)` | the run changed the aggregate in memory, named as for `save`, and did not save it: `get` and `all` give it so, and `commit` does not keep it (§7.28.2). Nothing where the store has none with its identity |
| `delete` | `(length: i32) -> i32` | take the aggregate with the identity named in memory (§7.33.6) out of the store: 1, or 0 when it has none |
| `commit` | `()` | keep what the run did to the store (§7.32.2, K1) |
| `entia.enter` | `(length: i32)` | the cursor goes to the member named in memory |
| `entia.item` | `(index: i32)` | the cursor goes to that element, or that aggregate of `all` |
| `entia.leave` | `()` | the cursor goes back |
| `entia.int`, `entia.bool`, `entia.isNull` | `() -> i64`, `() -> i32`, `() -> i32` | what the cursor is on |
| `entia.text` | `() -> i32` | the text the cursor is on, copied into memory; its length |
| `entia.decimal`, `entia.date`, `entia.instant` | `() -> i32` | as `entia.text`, of a text that is a `Decimal` as a run writes it (§12.8), a `Date` or an `Instant` (§7.16.3); an instant in its one form (§7.17.7) |
| `entia.count` | `() -> i32` | the number of elements of the array the cursor is on |
| `entia.case` | `() -> i32` | the name of the case the object the cursor is on holds (§7.29.6), copied into memory; its length. The cursor goes to the value of the case |

A cursor on something of another form than the module asks stops the run
with `BrokenDatabase`. The run then ends inside the module, so the host writes the
result (§12.4); for `--trace` it asks the module for the steps so far, with
the function `$trace` of type `() -> i32` that a module with a store exports:
it leaves them in memory from address 0 and gives their length.

7.28.8 **Proofs, the run form and Lean.** The arguments of constructors
and actions carry the obligations of §7.23.3. About an aggregate a store gives its type is
known, and what the command holds of the store already: one with the same identity is the same one (§7.28.2). That
two identities are different is proved where §7.28.2 asks for it; the body of a called command is read for that, with those it
calls. What a constructor makes is
known from its arguments, and what a call needs is proved (§7.16.4); what an action gives back is known from its body, as what
a function gives back is.
The run form carries every command, with its constructors, actions
and deletions, the operations of its stores and `withIdentity` (§11.3,
`Make`, `Act`, `Store`, `Identify`; since 2026-12-26 for stores), and the Lean
reference runs them all (`Entia.Run.aggRun` in
`proofs/Entia/Core/Commands.lean`, inside `Entia.Effects.runCommand`).

**[Lean:** `proofs/Entia/Core/Stores.lean` is a model of a store, as
`World` (§7.26.8) is of the terminal, and one for every store: what it holds is the
aggregates of each type as the JSON of §7.28.6, and the run has one of its
own per store, which its operations change. Whose an aggregate is (nobody's,
the run's or a store's, `Holder`) is part of it, as the number of §12.4.1 is; no
program reads it. The reference executor runs this same model, and only
fills it from `db.json` at the first operation on `FileDb` and writes the
file when the run ended well. Proved, without `sorry`:

- a store has what it was given (`has_put`; its identity is one that JSON
  tells apart, `Told`, as below), and not what a deletion took out (`has_take`);
- the number of a new aggregate is one the store does not have (`next_new`) and
  no deletion took out (`next_take`, §7.34.5);
- an aggregate that is written and read back is the same
  (`read_write`, `proofs/Entia/Core/Data.lean`), where JSON tells its values apart
  (`Told`; not in an `Option<Option<T>>`, §12.4);
- an action, a constructor and `withIdentity` leave every store as it was
  (`act_keeps_stores`, `proofs/Entia/Core/Commands.lean`): only the store's own operations
  change it;
- an aggregate that a store has and an action changed is, got again from that store, as the
  action left it (`asNow_changed`, same file);
- no two aggregates that `all` gives have the same identity, whatever is in the file
  (`all_apart`, `Stores.lean`), and what `get` gives is the one the store has with it (`one_eq_find`);
- **all or nothing** (`run_failed` in `proofs/Entia/Core/Effects.lean`,
  `run_failed_commands`): a run that failed leaves every store as it was
  before it; one that ended well keeps what it did (`commits_stores`), after
  the body and before the deferred calls; and a call after `try` that failed
  leaves the stores of the run as they were before the call (`cmdAt_undone`);
- a command touches no store its `uses` block does not name
  (`run_effects_commands`).

The last two ask that a command, and every command it calls, names the stores it
uses (`WellUsed`), which the compiler checks (`E0276`) and the audit checks again
(`wellUsed_sound`, §12.7). Not proved: that the text of `db.json` is read as the JSON it is
(`proofs/Entia/Json.lean`) and that the file is replaced as a whole. That the
compiled side does the same, down to the bytes of the file and the words of
a `reason`, is tested (§12.7).**]**

7.28.9 **Not yet.** Queries; another place for the file;
optimistic concurrency.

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
no fields, no invariants, no braces. Each case is a type
of a value (since 2026-12-25; before, only a value without type arguments or a
built-in type): a declared value, a built-in type, a refinement or an
enumeration (§7.23, §7.53), a value with its type arguments
(`NotFound<Identity<Order>>`), another choice, a `state` (§7.1.3), an
`Identity<...>`, a `List`, an `Option` or a function type (`value Step is Int or
function(Int): Int`, asked with `is function(Int): Int`). It is
`E0281 invalid-choice` (at the case, or at the name for the first rule):

- a choice with fewer than two cases;
- a case named twice;
- a case that is no value: an entity, an aggregate, a list or an `Option` of
  one, or a shape;
- a case whose values are values of another case too, so that the type of a value
  would not say which case it is: `Positive or Int` with `Positive refines Int`
  (so also an enumeration of `Int`), and `StructuredString or String`, since a
  combination is each of its sides (§7.31.4); so too inside a `List` or an
  `Option` (`List<Positive> or List<Int>`). A value or a function of other types that has to be
  made again (§7.63.4) is another value, so `Box<Positive> or Box<Int>` are two cases.
  Two refinements of `Int` may be cases of one choice;
- the choice itself as a case (`value Own is Own or Int`: every value of it would be of both). Inside a `List`, an `Option`
  or a value it may be there (§7.65).

A case that is not declared is `E0201` as for any type, and a case must be
imported like any type (§7.21). Importing the choice (`value Hint`) does
not import its cases; code that names a case (a value without fields, a
`Name { }`, an `is` in a `when`) imports it.

7.29.3 **Where a choice is used.** A choice is a value: it is a type of a
field of a value, of a parameter or the result of a function, of a `let`
or `var`, of an element of a `List` or of an `Option`, and of a generic's
type argument limited to `Type` or `Value`. An aggregate, an entity and a
state may have it as a field too, and a store keeps it as it is written
(`"pay":{"Card":{"digits":9}}`, §7.29.6); a file whose object names a case the
choice does not have is `BrokenDatabase` (§7.28.6). A command with a parameter
of a choice runs only when another command calls it (§7.52.1).

7.29.4 **A case where its choice is expected.** An expression whose type
is a case of a choice may be given where that choice is expected: a
`return` of a function with that result, a typed `let` or `var`, an
assignment to a `var` of the choice, an argument, a field of a value, an
element of a list of the choice. It becomes the choice holding that case. A `List`, an
`Option`, a value or a function that holds a case fits likewise where it is expected to hold the choice (§7.63).
A choice fits a bigger one: a `Payment` that is `Card or Cash` is given where a `Refund` that is `Card or Cash or
Voucher` is expected, and becomes the one that holds the same case (§7.63.1).
Nothing else turns into a choice: `let hint := TooLow` has the type
`TooLow`.

Which case it is follows from one rule. It is the case of the expression's own
type (of a literal the type it has alone, §7.17.5; a value of a refinement is of
the case it refines). Where no case is, it is the one case that takes the
expression, where exactly one does: where the expression could be written if that case
were the type of the place. So `3` is a `Positive` in `Positive or String` (and
is proved to be one), an `Option<Bool>` takes `true`, `Decimal or String` takes
`3` as a decimal, `Date or Int` takes `"2026-01-02"`, `[]` is of the one list,
`Bag { of := 4 }` of the one `Bag<...>`, and what is a case of a choice that is
itself a case, or a state of a `state` that is one, is in that. Where several take
it, it is `E0226`, naming them: a `let` with the type of the case says which. A case that would take it only by holding
the choice itself again does not count (`Option<Note>` in `value Note is Option<Note> or Positive`, which `3` is not of). `none` where an `Option` of the choice is
expected is that option's.

`=` and `/=` compare two values of one choice: equal when they hold the same case
and those values are equal. Of two sides of which one can be given where the
other is expected, that one is read so, whichever stands first: `card = payment`
as `payment = card`, `3 = note` as `note = 3`.

7.29.5 **`when`.** A choice is asked which of its cases it is with `when`
(§7.61.2) and with `is` (§7.61.1):

```
when hintFor(guess, 5) {
    is TooLow or TooHigh {
        Console.write("No.")
    }
    is Correct {
        Console.write("Yes!")
    }
}
```

Where a place is known to be of one case (§7.61.3) it has the type of that case
and is the value the choice holds: `payment.digits` reads a field of `Card` in
the block of `is Card`, and in `payment is Card and payment.digits > 3`.

7.29.6 **When the program runs** a choice is its case's index (counted
from 0 in the order of the declaration) and the case's value. `entia run`
writes a choice as a JSON object with one member, named by the case as the
declaration writes it: `{"TooLow":{}}`, `{"Int":5}`, `{"List<Int>":[1,2]}`,
`{"Size":1}` (a state: §7.1.3). Equality compares the index and then the
values.

7.29.7 **Proofs.** In the proofs (§7.19.3) a choice is its index, which
is at least 0 and below the number of cases, and a value for every case,
of which only the one at the index is meant; a valid choice is one whose
case at the index is valid. Inside the block of `is Case`, the index is
that case's, as a fact of the path. The invariants of a case are proved
where its value is made, as for any value.

7.29.8 **The run form and Lean.** The run form (§11.3) lists the
choices in `choices` (`{ "name", "cases": [Ty], "names": [String] }`, in path
order; `names` is each case as JSON writes it, a refinement is its base in
`cases`) and has
the type `{ "choice": "Hint" }`, the expressions `Case (choice, case, of)`
(the choice holding `of` as case `case`), `IsCase (choice, case, of)`
(whether it is of that case; `Entia.Core.Expr.isCase` in Lean) and
`CaseOf (of, case)` (what the
choice holds, where a test told that it holds that case), and the
statement `Match (of, arms)` with one block per case, in the order of the
declaration. `proofs/Entia/Core/Expr.lean` gives them their meaning
(the value `.case index v`), and proves that `Match` on a value made by
`Case` runs the arm of its case (`match_case`) and that `CaseOf` in that
arm is the value (`caseOf_case`). The state checker and the external
executor read them as the rest of the run form.

A list of named values of one base, each case a constant with its value
(`AuditOption.never := "never"`), is an enumeration (§7.53), not a choice.

7.29.9 **Not yet.** Inline choices without a name (`Int or NotANumber` as a
type, which would make two such types with the same cases the same type);
`value None` in place of `Option` (`String or None`); cases written inside the
choice (`choice Hint { TooLow TooHigh Correct }`, `Hint.TooLow`); reading a choice from outside (a command parameter).

### 7.30 Expressions inside text (decided 2026-12-11, U3)

A text can hold the names of values, which stand for those values as
text:

```
Console.write("Correct! It took {attempt} guesses.")
```

7.30.1 **Form.** In a string (§2.5), `{` and `}` stand around an expression
inside the text: `"Took {attempt} of {count(hints) + 1}."` (any expression
since 2026-12-24; before, a name and its fields). This holds for every
string; there is no mark on the string. The expression is any expression
(§3), also one with a text in it: `"{names |> join(", ")}"`, `"in {"the
{color} box"}"`. The character `{` is written `\{`; a `}` that closes no
expression is the character. A text stays on one line, so what is in it has no line
break and no comment, and a `,` stands between the fields of a `Name { }`. A
`{` with nothing before its `}`, or with no `}` on its line, is `E0006
invalid-text-value` at the `{`.

7.30.2 **The expressions.** An expression in a text is read as it is
anywhere else in that place: with what the path tells (§7.61.3), with calls of
a command in the order of §7.26.4, and with the same reports. Its type is one
whose values are **one plain word**, the types a command takes from the
terminal (§7.26.6): `Int`, `Decimal`, `String`, `Bool`, `Date` or `Instant`
(`Decimal`, `Date` and `Instant` since 2026-12-27, G15; `"Total: {price}, due {day}"`), a
refinement or an enumeration of one of them, or a combination with such a side (§7.31.4). An identity, of an
entity or an aggregate, is not shown this way, its `value` is (§7.14.9). Another type is
`E0226 type-mismatch` at the expression: an option, a list, a value with fields, a choice, a
state (Niklas 2026-12-25: refused for now).

7.30.3 **The value.** A string with expressions inside is an expression of type
`StructuredString` (§7.31.7), whose sentence is its texts and the values of
its expressions, as text, one after the
other. A value is written as a store keeps it (§12.4), without the quotes, by the same code:

- an `Int` in decimal, with `-` before a negative one and
  nothing else (`-7`, `9223372036854775807`);
- a `Decimal` as its digits (§12.8), with as many after the point as it was
  written or worked out with: `99.50`, `7`, `-0.5`, and `13.50` for `12.50 + 1`;
- a `Bool` as `true` or `false`;
- a `Date` as `2026-12-25`, an `Instant` in its one form (§7.17.7): `2026-01-02T10:00:00.5Z`;
- a `String` as itself; it is not read again for expressions.

So what a text shows of a value that is not a `String` can be typed for it after `entia run` (§7.26.6). The whole is a `String`
wherever one is expected; it is not a literal, so it is not a `Date` or an
`Instant`. Each expression is worked out once, also where the value is kept
with what it was made of (`let message := "{total(order)} left"`): the run
form then gives the values to a function made for the text (`go.text1`).

7.30.4 **Proofs and running.** The proofs (§7.19.3) know nothing about
such a text but that it is a text: where a refinement of `String` is
expected, its rules are proved from what the path tests (`if length(text)
<= 10`), or stay unproved. In the run form (§11.3) it is the expression
`Join (parts)`, each part an expression whose value is one word
(a text between expressions is a `Text`). The WASM writes the parts into a
buffer and takes the text of it. In Lean (`proofs/Entia/Core/Expr.lean`)
`Join` is `Expr.join`, its parts written by `partText` (an `Int` by
`Entia.Text.decimal`, so `toInt` reads it back, `readInt_decimal`) and put
together by `joinTexts`; its typing rule is `ExprTy.join`
(`proofs/Entia/Core/Types.lean`): each part of a type with `oneWord`, the
same that says what can be typed, the whole a `String`. `boundary_word` states that what `partText`
writes is read back as the value. Type soundness covers it, so the
audit (`--audit`) accepts it and the external executor runs it.

7.30.5 **Equal numbers, different texts.** `12.50 = 12.5` is true (§12.3.1), and the texts
`12.50` and `12.5` are not equal: a function given equal `Decimal`s may give different results, as it may write them. The proofs count on
that. In them a `Decimal` is its number, and equal numbers say nothing of the digits after the point:

- The same call gives the same result (§7.43.5, and of a kept function that is not known §7.50.6) where a
  `Decimal` in what is given has the same digits too: the same parameter, field or `let`, the same computation of such.
  From `a = b` alone it does not follow that `show(a) = show(b)`: a function that needs it says so,
  as in `requires { same: show(a) = show(b) }`.
- Two equal lists with `Decimal`s in them have equal numbers, and are not the same list to a function.
- What a loop adds up is put together as numbers are, so the sums of two loops that are the same number are
  not taken to have the same digits, but where the loops add the same.
- A `Decimal` that is known, or worked out of known ones, is written into the text as a run does it: a
  `let price: Decimal := 99.50` makes `length("{price}") = 5` and `length("{price * 2}") = 6` proved.
- Where a rule rests on the digits of a number that is not known, a run that breaks it is not shown: it is `E0311`, not `E0310`.

What a lambda read is compared by its digits (§7.50.8), so two equal functions still give the same results.
**[Lean: `Entia.Types.eqBy_digits_same` proves that two values of one type that are equal by their digits are the same
value, and `equal_lambdas_same` that two equal functions are of one lambda and read the same values.]**

7.30.6 **Not yet.** An option, a list, a value, a choice or a state as text; a way to say
how a value is written (width, digits, the form of a date).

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
the side is an obligation of its rules. Inside a `List`, an `Option`, a value or a
function it fits as well (since 2026-12-26: a `List<Employee>` is a `List<Person>`,
§7.63). A
side never fits where its combination is expected: create one. Fields are
read on the combination itself (`employee.email`), and a combination fits
a shape (§7.18.3) by its fields.

7.31.5 **Operators and comparisons.** A combination is compared with
`=` and `/=` as any value: two combinations are equal when every field
is. An operand next to an operand of another type is read as the side
that type is, and next to a literal, or for an operator the combination
itself does not have, as its side without fields; then the
operator of that side applies, and the result has its type (`"{a}" <
"{b}"`, two amounts with a unit added): `message =
"Took 3 guesses."` compares the sentence only, and two
`StructuredString`s with the same sentence but different parts are not
equal. To compare only one side on purpose, give the combination to a
`let` of that side (§7.17.2).

7.31.6 **When the program runs** a combination is a value with its
fields (the run form, §11.3, has it as such). Taking a
side is the run form's `Shape` (§7.18.5) for a side with fields and
`Field` for the side without fields, so nothing new is run or proved
beyond what values already have; `proofs/Entia/Core/Combination.lean`
states that taking a side keeps the fields of the side and that two
combinations that are equal have equal sides.

7.31.7 **`StructuredString`.** The standard library declares, in plain
Entia (none of it is `intrinsic`; decided by Niklas 2026-12-11, names his):

```entia
value Primitive is String or Int or Decimal or Bool or Date or Instant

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
about them: a text with expressions inside (§7.30) is a `StructuredString`:
its field `value` is the finished text (§7.30.3), `pattern` the text as
written (a `{` or `\` of the text itself written `\{`, `\\`), and
`placeholders` each expression, as the formatter writes it (`self.total`, `total + 1`), with its value, in order (an id, §7.28.2, as its
text). It fits wherever a `String` is expected (§7.31.4), so `Console.write("Took {attempt} guesses.")`
is unchanged; `message = "Took 3 guesses."` compares the sentence
(§7.31.5); an expression inside a text may itself be a `StructuredString`, and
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

// .entia/libraries/standard/storage/FileDb.save.operation.entia
/// Keeps an aggregate as it is now, in place of the one the store has with
/// its identity; the command fails with `NotFound` when there is none.
intrinsic atomic operation FileDb.save(changed: Aggregate) {
    fails {
        NotFound
    }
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
| `atomic` | Changes the command's pending changes right away (the command sees them at once: the id `insert` gives, a later `all`); they land together when the command ends well, or not at all. | `FileDb.insert`, `FileDb.save`, `FileDb.delete`, and the same of `MemoryDb` |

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
  moment, and what they call is called there (`defer
  Console.write(askName())` asks at once and writes later): a `var` changed later does not change them.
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
`finish` of the host), and keeps what the run did to its stores before them
(`commits`, §7.28.8). Proved there, without `sorry`:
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
type `String`, `Int` or `Date`, a value of those, or a refinement of one (§7.35). A second one (at the second `identity`,
with the first in `related`) and one of another type are `E0233
invalid-key`, at `identity`. A constructor sets it like every field
(§7.25.1), from a parameter of type `Identity<Aggregate>` (a parameter of
its base is `E0226`, §7.14.9). An action does not change it: `self.number
:= p` in a change action is `E0900`, construct `assign identity`.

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
The run form has the base where a reference or an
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
- `FileDb.save(x)` replaces the aggregate of that type with the same identity;
  `NotFound { id }` when there is none.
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
object is read as a type without aggregates. A store has each identity once, which the
proofs of a command use (§7.28.8). Where a file written by hand has two
aggregates of one type with the same identity, `all` of the type and `get` of that identity fail with
`BrokenDatabase` (`Order/1 is there more than once`; until 2026-12-28 `get` gave the first). The others can be got.

7.33.6 **Running.** With the imports of §7.28.7, the module names the
identity's field: `get` is
given `Order/number/` and the identity as JSON (`Order/number/"A-1001"`,
`Item/id/7`), as `delete` is; `all` is given `Order/number`, as `insert` is; and `save`, as `change`, is given
`Order/number/` and the aggregate as JSON
(`Order/number/{"number":"A-1001",...}`).
`insert` is called only for an `Unidentified<...>` (§7.34.5).

7.33.7 **A command** (§7.16) creates an aggregate with an expression for
its identity (`Order.create("A-1", 3)`). A reference to one is an
`Identity<...>`: a literal of the identity, or the identity read from a
let (`order.assign(ann.key)`, §7.16.2). Since there is one kind of command
(2026-12-23), a let itself is not a reference (it was in the older
commands of literals, from the I8 leftovers until then): references are
always written `Identity<Customer>` (Niklas). Its result (§12.4) has the
identity among the fields and no other id (§7.36).

7.33.8 **Not yet.** Identities for entities that a store gives (I7).

7.34 **Identities a store gives (decided 2026-12-11, I5; without a word for
it since 2026-12-27, G13).** An aggregate is made in two ways: with its
identity, as in §7.33, or without one, as an `Unidentified<Order>` that
a store gives the identity when it is inserted.

```
aggregate Order {
    identity number: Int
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
    FileDb.save(order)
}
```

7.34.1 **Nothing is declared for it.** The aggregate says what its identity
is (§7.33.1), of any type, and not where it comes from: a constructor that
returns `Unidentified<Order>` leaves it out, one that returns `Order` sets it
from an `Identity<Order>`, and one aggregate may have both. (Until
2026-12-27 the identity had to be marked `generated`. Niklas: "If the store
accepts an unidentified and returns something with identity then no new
syntax is needed".)

7.34.2 **A constructor that leaves the identity out** returns
`Unidentified<Order> { ... }`, or what another such constructor gives
(`return Order.create(note)`): every field of `Order` but the identity,
and its start states. The name in front of `<` is `Unidentified`
(anything else is `E0267`, with a `fix`), and it is imported like every
type of `standard` (`type Unidentified`). `Unidentified<Line>` of an entity
is `E0267`, and so is setting the identity inside one. `Unidentified<Item>` is declared in `standard`
(`intrinsic type Unidentified<Item: Aggregate>`); that it has the fields of
`Item` but the identity is filled in by the compiler, as the held type of
`Identity<Item>` is (§7.14.9). Both are noted as open in PLAN.md: the
language may get a general way to say them. For the invariants of `Order`,
proved where the constructor makes it, the identity is any value of its type,
so the rules of that hold of it (§7.35.1) and nothing else is known.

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

Which identities it gives is the store's to say (Niklas 2026-12-27: "It is up
to the store what it allows"). `FileDb` and `MemoryDb` give an `Int`, so an
`Unidentified<Order>` whose identity is another type, or a refinement of
`Int`, whose rules a number could break, is `E0226` at the argument; the
program gives it an identity with `withIdentity` (§7.34.7). The header above
cannot say that yet, so the compiler knows it of these two stores (PLAN.md,
"To review with Niklas").

7.34.4 **In a command.** A `let` holds the result of such a
constructor, and so does every other name an aggregate can have (§7.16.2).
`Unidentified<Order>` is a type: of a `let` or a `var`, of a parameter and the
result of a function or a command (also inside `List` or `Option`); in a field it is `E0298`, as `Order` is (§7.58.1), and
`Unidentified<...>` of anything but an aggregate is `E0226`. Its fields but the
identity
are read (`unidentified.note`); the identity is `E0224`. It takes no
action and is not given to `save`. `let order :=
Store.insert(unidentified)`, or with the call itself, `let order :=
Store.insert(Order.create(note))`, gives the `Order`: the same fields with the
identity the store chose. It is stored, so it takes actions, and is saved after them
as every stored aggregate (§7.28.3). `insert` of an `Unidentified<...>` as
a statement, without the `let`, is `E0226`. After the `insert` the
`Unidentified<...>` is not used again, and one made outside a loop is not
inserted inside it: both are `E0289 inserted-already`. Any command may
call such a constructor; without a store the `Unidentified<...>` is shown
in the result as it is (§12.4.1).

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
intrinsic function withIdentity<Item: Aggregate>(unidentified: Unidentified<Item>, identity: Identity<Item>): Item {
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
constructor left unidentified. It is called in a command, in any expression.
The first argument is an
`Unidentified<...>`, a `let`'s or a new one
(`withIdentity(Order.create(note), 10)`), and the second fits the
`Identity<...>` of its
aggregate (`E0226`); another number of arguments is `E0230`. The
`Unidentified<...>` is used up as by `insert` (§7.34.4, `E0289`). Like the
fields of `Unidentified<Item>`, what the function does is filled in by the
compiler.

7.34.6 **Not yet.** A store that gives other identities than an `Int`; entities (I7); a store written in
Entia that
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

7.35.1 **The type.** The value has fields, at least one, each a
`String`, an `Int` or a `Date`: declared with a body, made from one with
type parameters (`Two<Int>`, §7.49.4), or a combination (§7.31) whose
fields are such. A value with a field of another type (a
`Bool`, a list, another value) or a choice as the type of an identity is
`E0233`. The value may have invariants.

**A type with rules (G13, Niklas 2026-12-25).** Wherever the type of an
identity, or of a field of one, may be a type `T`, it may be a refinement
(§7.23) or an enumeration (§7.53) of `T`, through any number of refinements:

```
value OrderNo refines String {
    invariants {
        isLong: length(value) >= 5
    }
}

aggregate Order {
    identity number: OrderNo
}
```

An identity then holds a value of that type, and nothing else changes:

- `Identity<Order> { value := x }` takes what fits an `OrderNo`, with the
  obligations of §7.23.3, and a literal where an `Identity<Order>` is
  expected has them too (`Order.create("A-1")` is `E0310`);
- `id.value` is an `OrderNo`, whose rules are known wherever an identity
  is had (§7.23.5): in the body of a function, of the lines of an order;
- a literal that is only compared has no obligation, by the rule of
  §7.23.4: `order.number = "A"` is `false`;
- a command's argument is read as the base and then checked against the
  rules (§7.26.6), and what a store gives is checked too (§7.37.1): a broken
  one is a `BrokenInvariant` with the rule's name;
- when the program runs, in `db.json` and in the order of `all`, the
  identity is its base (§7.23.6).

7.35.2 **Using it.** Everything of §7.14.9 and §7.33 holds with the value
as what the identity holds: `Identity<Order> { value := number }` makes
one from an `OrderNumber`, `id.value` gives the `OrderNumber`, a
constructor sets the field from an `Identity<Order>`, and two identities
of one type are equal when every field is. No literal is an identity of several
fields (`E0226`).

7.35.3 **Stores and owned lists.** A store keeps the aggregate by the
whole value, and an entity is found in its list by the whole value.
`NotFound` and `AlreadyStored` carry it as an object
(`{ "year": 2026, "serial": 1 }`). The order of two such identities
(§7.33.4) is that of their first field that differs, in the order the
value declares its fields: numbers by size, texts by their bytes.
`db.json` writes the identity as the object, in its place among the
fields. The host is asked with the object after the field's name
(`Order/number/{"year":2026,"serial":1}`).

7.35.4 **Not yet.** An identity of several fields cannot be typed as an
argument (§7.26.4): a command started from the terminal takes the fields and
makes it. A command without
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
  declares `identity id: Int` and is made as an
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
  dimension is in; then its identities (§7.14.1), at every depth: the
  aggregate is walked from the top, each owned list in field order, each
  entity before what it owns, and an entity whose identity an entity of
  its type before it has, in its own list or in any other of the
  aggregate, breaks `uniqueIdentity` (one entry for it, in the order of
  the walk); then its
  own invariants: those over its states and its owned lists (§7.8), then
  those that read data (§7.44), each kind in the order declared.

**What is inside comes first (2026-12-29, G27).** The own rules of a value are
worked out only when everything inside it is sound: for a refinement what it
refines, for a value and an entity every field, for an aggregate its identities
too. What such a rule needs is proved for sound values only: with `value Pos
refines Int` that says `value > 0`, a rule `fits: remainder(10, value) = 0` of
`value Ten refines Pos` divides by it, and has no meaning for `0`. So of `0`
only the rule of `Pos` is listed. What stands beside a broken value is checked
all the same, and so are all the rules of one block (§7.19.9).

7.37.2 **`BrokenInvariant`.** When one or more do not hold, the command
fails at that call with `BrokenInvariant`, as an argument that breaks a
rule does (§7.26.6), listing every broken one that §7.37.1 asks, in its order. Each
entry names the operation, the identity of the aggregate when the value
is or is in one, the place inside it when it is not the value itself, the
type whose rule it is, and the rule's name:

```json
{ "name": "BrokenInvariant", "fields": { "broken": [
  { "operation": "FileDb.get", "identity": "A-2", "field": "total",
    "type": "Money", "invariant": "notNegative" },
  { "operation": "FileDb.get", "identity": "A-2", "field": "lines[L1].status.by",
    "type": "TrimmedNotEmptyString", "invariant": "notEmpty" } ] } }
```

It is a value like every failure (§7.60.1): `BrokenInvariant` has the list
`broken` of `BrokenRule`s, whose `identity` and `field` are optional texts
(an identity that is no text is its JSON, `"7"`).

The place is the path of field names from the value, a dimension's name
before the field of its state (`status.by`), an entity of a list by its
identity (`lines[L1]`) and another element by its index from 0
(`tags[2]`). The command changes nothing (§7.28.4); what `immediate`
operations did before stays (§7.32.1). A rule that cannot be worked out
(`Overflow`) fails the command with that failure instead. `FileDb.all`
checks every aggregate it gives; `exists` gives a `Bool`, `insert`
nothing.

7.37.3 **Proofs.** Inside the command the value is then known to keep
every invariant of its type, as one the program made. The proofs assume of an
aggregate nothing else (§7.44.3), so nothing they know is missing in this
check (decided by Niklas 2026-12-25: "invariants gets checked at borders so
it shouldn't load"). A state that the program can no longer get to but that
no invariant rules out does load: an order saved before an action was
removed is still an order.
`proofs/Entia/Core/Results.lean` is the check in Lean, on the types and rules of the run
form (`members`, `refinements` and `invariants`, §11.3). It proves that the list has every broken
invariant at every place of the value with nothing broken inside, every identity
that is there twice, and nothing else (`mem_check`), that
it is empty exactly when everything holds (`check_nil`), and that what is inside
a value is checked before its own rules (`checkAt_eq`). The reference executor runs this check on what a store gives.

7.37.4 **Not yet.** A value given by an operation of an effect written in Entia.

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
followed by a call: `name(arguments)` of a function (§7.17.4), or of what
gives one, a constant, a field or anything between parentheses (`Int.small(arguments)`,
`rule.score(arguments)`, `(steps |> at(1))(arguments)`, §7.50.3); anything
else after it is `E0100`. The left side goes into the first arguments
written after it: `3 |> adder(4)()` calls `adder(3, 4)`, and then what that
gives; to give 3 to what `adder(4)` gives, write `3 |> (adder(4))()`. It binds as `.field` and `with` do, tighter
than every operator, and to the left: `a |> f() |> g()` is `g(f(a))`,
`lines |> count() > 0` compares the count, and `a + b |> f()` is `a +
f(b)`; a left side with an operator is written in parentheses, `(a + b)
|> f()`. An operation of an effect (§7.26.4), a constructor (§7.25.1) and an action (§7.28.2) are
not called this way: `Type.name(arguments)` after `|>` is a constant (`E0295` where there is none).

7.38.2 **Meaning.** The expression on the left is the first argument of the
call, before the arguments written. Everything about a call holds for it
as if it were written `name(a, b)`: the function that is meant (§7.24.5),
the number and the types of the arguments (`E0230`, `E0226`), what
`requires` asks (§7.19.3) and generics (§7.22.4). Nothing of a chain is
left in the run form (§11).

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

7.39.1 **A function type.** The type `function(Types): Type` is written
with the word `function`, the types of the parameters between `(` and `)`
with `,` between them (none: `function(): Int`), `:` and the type of the
result. It is a type as any other: of a parameter, a `let`, a `var`, a result,
a field of a value, a state or a shape, inside `List< >`, `Option< >` and
another function type, a case of a choice (§7.29.2), and what a type parameter
stands for. A value of it is a function (§7.50). What is stored or comes from
outside keeps none (§7.50.4). Its types follow §5.2 and may be type parameters
of the function (§7.22.2); a type parameter that is only in the result of a
function type counts as being in the type of a parameter (`E0258`), since a
lambda says what it stands for (§7.39.4). In the name of the file (§1.3.1) a
parameter that takes a function is the word `function`:
`where.function.List.function.entia`. Two functions of one name (§7.24.5) are
not told apart by what their function parameters take.

A parameter that takes a function is called, `keep(item)`, as a function with
those parameters and that result (`E0230`, `E0226`), and is a value like any
other parameter: given on, kept, compared, given back (§7.50). A call
`name(...)` means the parameter, `let` or loop variable of that name when there
is one, before a function of that name.

7.39.2 **A lambda** is written `lambda`, its names with `,` between
them, `=>` and one expression: `lambda line => line.price`, `lambda
total, line => total + line.price`, without names `lambda => 0`. A name
may be followed by `:` and its type, `lambda order: Order => order.total`.
`lambda` is a word only in front of a name or `=>` (it is not reserved),
and `=>` is one token. The expression goes as far as it can: to the `,`
that ends the argument, or the `)`.

A lambda is an expression. Where its place asks for a function type
(§7.50.2) it has as many names as that has parameters (`E0230`, at `=>`),
each name has the type of its parameter, and a type that is written must be
that type (`E0226`). Where its place asks for none (`let next := lambda n: Int
=> n + 1`), the types are written at its names, and what the expression gives is
the type of the result; without them it is `E0249`, at the lambda. The
names are lets of the expression: they are distinct from each other and
from the parameters and lets in scope (`E0241`). The expression has the
type of the result (§7.17.5), and reads its own names and the
parameters and lets of the function it is written in, as they are where the
lambda stands (a `var` with the value it then has).

7.39.3 **A function by its name.** Where a function is expected, the name of
a function, of the program or of the standard library, is given as it is,
without `( )`: `lines |> where(isOpen)`, `names |> select(length)`. It means
what a lambda that calls it means, `lambda line => isOpen(line)`, for the
function type its place asks for:

- of several functions of that name (§7.24.5) the one meant by a call with
  arguments of those types;
- of a function with type parameters the one for those types, and one that
  takes a function itself is given what it asks for;
- it may be for wider types than those asked, or give a narrower one: a
  function of an `Option<Int>` is given where one of an `Int` is asked. One that
  takes another number of arguments, or other types, is `E0226`, at the name;
- the `requires` of a function must hold for every argument of the types
  asked (`E0310`, at the name): `half`, which needs `n > 5`, is no
  `function(Int): Int`, and is a `function(Big): Int` where `Big` says so.

Where the place asks for no function type (`let known := double`), the name is
the function of its own types, also one of the standard library (`let size :=
length`); where it has type parameters or shares its name, nothing says for which
types it is meant (`E0249`). A parameter, `let` or field of that name is meant first. The name is a
use of that function as a call is: a function of another folder is imported
(§1.5.4; `E0262` without it, and the import is not unused). An operator, a
constructor and an operation have no such name: a lambda calls an operator or a
constructor, and an operation is called in a command only (`E0277`, also in a
lambda).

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
that takes a function. The run form, the code generator and the reference
executor see only functions and calls. A function kept as a value is in
the run form a value that says which function it is (§7.50.5). A function given
by a name that needs a call of its own (§7.39.3: type parameters, `requires`,
the standard library, other types) is one function for each name and function
type, `same(Int)`. **[Lean: nothing new reaches the run form]**

7.39.6 **Proofs.** What §7.19 proves is proved for each function of
§7.39.5, as for a type parameter limited by a shape (§7.24.3). The
expression of a lambda is proved as the body of its function, with what the
function it is written in knows there and with what the lambda is called with
(§7.46.25). A diagnostic of such a proof is at the lambda. A
call of a function that was given a lambda is read with that lambda:
what `twice(start, lambda n => n + start)` gives is known to the
proofs of the function it is written in.

7.39.7 **Ending.** Evaluation still always ends (§7.17.6). A call in the
expression of a lambda, and a function given by its name, count as
calls made by the function they are written in for the cycles of
§7.17.4 (`E0248`), and that function itself must not be called or
named there: a function is not called again through a function it
gives, neither as an argument nor as its result (`E0248`, at the function). A
function that calls itself may give itself another function each time,
`times(count - 1, lambda n => change(n) + 1)`: its uses are finitely many, as it
is one function that is given a value, and §7.19.6 proves that it ends.

7.39.8 **Not yet.** A lambda with statements: a function with a name says those.
A function that ends although it is called again through a function it gives.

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
functions of these names (§7.24.5), and where it imports these for other
parameter types only (§1.5.4). The first argument is a list (`E0226`, expected `a list`);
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
items; what each of these functions promises is in §7.43.6.

7.41.1 **As the program's own.** Each of these is a file of the
standard library with a body, and a program has it as if one of its own
files declared it (as the values of §7.21.5): it is checked, proved and
built with the program, for the uses the program makes of it (§7.39.5).
Nothing about them is built into the compiler. A program may declare
functions of these names (L3, §7.24.5): its own `sum(a: Money, b: Money)` beside
the `sum` of a list, or a `sum` of a list where it does not import this one.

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
  give `none` for an empty list. They promise that no item is greater
  (less) than what they give, so the `<` must be a real order (§7.43.6).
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
(§7.24.1). "No key more than twice" is then a rule on what it gives:

```
invariants {
    atMostTwice: questions
        |> countBy(lambda question => question.key)
        |> all(lambda counted => counted.count <= 2)
}
```

It is imported as `function countBy(List, function)`; a program that
writes the type `Counted` imports `value Counted` too. `Counted` is a
value with type parameters (§7.49) of the standard library. Nothing about it is
built into the compiler: the proofs read its loops as they read any
function's. On a constant, and on a list a function writes out, they read
it round by round (§7.42.6.1), so such a rule holds or is `E0310` at
the constant or the function; it reads about n²/2 rounds for n items,
which keeps it within the budget of one proof up to about 440 items. A
constant's own rules are run, not proved (§7.42.6), so no budget applies
there. On a list written out of values a function is given, the keys are
not known, so the count `countBy` has built is one of a few numbers; the
proofs still read it round by round (§7.42.6.1), so `[a, a, b]` with
keys that must differ holds `atMostTwice` and `[a, a, a]` breaks it. Over a list nobody knows when the program is
built (an aggregate's field after `append`, a list a function is given)
its loop is read exactly since Y2c (§7.46.7): it appends, for each item
that is the first with its key (no item before it has that key), that
key with the count of the items that have it. So a rule that every count is 1 is
proved through an action that appends a key the list does not contain
(case `standard/count-by-unknown-list`), and that every item's key is
among the keys it gives, where `countBy` is read outside the rule (a
`let`; §7.46.8). Written so, `countBy` reads its list
about n²/2 times for n items at run time, however many keys there are
(before Y2c n times the number of keys).

**Each key once (G35).** Niklas, 2026-12-30, of `countBy(...) |>
all(lambda counted => counted.count = 1)`: "maybe some kind of
areUnique/isUnique (x => x.key) function to avoid all of that?" (of
`allDifferent`: "it was probably the name which put me off"). The
standard library declares, in Entia:

```
function areUnique<Item: Type, Key: Value>(items: List<Item>, of: function(Item): Key): Bool {
    return items |> all(lambda item => items |> count(lambda other => of(other) = of(item)) = 1)
}
```

`areUnique` is whether no two items give the same key:

```
invariants {
    keysOnce: questions |> areUnique(lambda question => question.key)
    tagsOnce: tags |> areUnique(lambda tag => tag)
}
```

It holds for an empty list. Keys are compared with `=`, so `Key` is a
value; two keys that are `none` are the same key. It is imported as
`function areUnique(List, function)`. It is how "each key once" is
written; `countBy` is for the counts themselves. Nothing about it is
built into the compiler: the proofs read the counts in it as they read
any (§7.46.6), so it is proved through an `append` of a key that is not
there, and of what `where`, `take`, `orderBy` and a function like
`distinct` give. On a list a function writes out it is read round by
round, up to 315 items in one proof (§7.42.6.1; with `countBy` about
440). It is written with
`count` and not with `countBy`, which gives the same but takes longer to
prove. It has no `ensures`: its one line says what it gives, as with `all`
(§7.43.6).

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
`zero()`. He picked values that are expressions "but only constant expressions
proven at build", and running Entia code while building ("like comp
time in some language but without the keyword"). Until 2026-12-29 a constant
always belonged to a type. That "is probably a mistake since i am forced to
have empty types just to hold some of them" (Niklas, 2026-12-28), so since
then (G23) one may also stand on its own, as a function does.

```
/// Int.zero.constant.entia
constant Int.zero := 0

/// Order.maxDiscount.constant.entia
constant Order.maxDiscount := Order.discountSteps |> sum(lambda step => step)

/// workingDays.constant.entia
constant workingDays := [1, 2, 3, 4, 5]
```

7.42.1 **Declaring.** `constant Type.name := expression` declares a constant
**of a type**, and `constant name := expression` one **on its own**; with the
constant's type written, `constant Type.name: Type := expression` and
`constant name: Type := expression`. One is declared
per file, in `Type.name.constant.entia` or `name.constant.entia` (§1.3; another name is `E0213`).
Which to write is up to the program. A guide: of a type where the constant is one of
that type or says something about it (`Int.zero`, `Language.english`,
`Order.maxLines`), otherwise on its own. Everything below is the same for both
where nothing else is said.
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
in a shape (§7.42.5). The type before the dot, where there is one, is the type the constant
**belongs to**: any type the file sees (§1.5), a value, an entity, an
aggregate, a choice or a type of the standard library, so a program may
write `constant Int.secondsPerDay := 86400`. An unknown type is
`E0201`; a shape, or `List`, `Option`, `Identity` or `Unidentified`, is
`E0226`. The constant's own type is any type (it need not be the type it
belongs to: `constant Order.maxLines := 50`). Two constants of one
name, `Int.zero` in two files of the program, are `E0200`; a program's
`Int.zero` beside the standard library's is one only where a file sees both
(§1.5.4). In `Int.zero` the `Int` is the one that the file sees, and where it
sees none, the one of the `Int.zero` that it sees. A constant and a field of
its type may share a name: a field is read through a value, a constant through
the type. A constant and a constructor may not (`E0200`): `Order.create(1)` is a call of the one or of
the other. The name of a constant on its own is among those of functions and commands: a
program has one declaration of it (`E0200`), as of a function without
parameters (§7.24.5), and it may have the name of a function of the standard
library in the files that do not see that one (§1.5.3.1).

7.42.2 **The value.** Any expression of a function (§7.17) without its
names: a constant has no parameters and no lets (a name is `E0240`).
It may use literals, values, other constants, operators, functions and
lambdas; there are no effects in an expression (§7.26). Its type must be
the declared type, when one is written (`E0226`).

**A constant holds a value or a function (Niklas 2026-12-29: "not sure if we should allow
non-value constants tbh"; G29).** It is no aggregate and no entity, and holds none, however deep: an aggregate has an
identity and changes, a constant does neither. So a constant whose type is one, or has one in it
(`Order`, `List<Order>`, `Option<OrderLine>`, `Unidentified<Order>`), is `E0298`, and `E0232` for an entity, at the type
where it is written and else at the value; `none` and `[]` of such a type too. An
`Identity<Order>` is a value and may be one. So may a function that takes or gives an aggregate, since it makes it anew at each
call (`constant sample := lambda number: Int => Order.create(number)`). What a function
has read where it was written (§7.50.2) is in the constant with it, so that may not be an aggregate or an entity either;
the type of the function does not say so, and it is found when the constant is worked
out (§7.42.6): the same error, at the constant that makes the function; one that uses such a constant is reported only once that one is right. The expression may make an aggregate to read a value of it:
`constant five := Order.create(1).total` is `5`.

Like the body of a
function, its rules must hold: the invariants of the values it makes and
the `requires` of what it calls; since its value is known, they are
checked by running it (§7.42.6.2), and one that is false is `E0310`. A constant that uses itself, directly or
through other constants or functions, is `E0248`, at the first in the
cycle.

7.42.3 **Using.** `Type.name`, or `name` for a constant on its own, is an
expression wherever one may stand,
in functions, commands, actions, rules and other constants: `Int.zero`,
`Order.maxDiscount`, `workingDays`. The type before the dot is not a value: `Money.zero`
names the constant, never a field. A name that is no constant of that
type is `E0295 unknown-constant`.

A `name` is a constant on its own only where nothing nearer has it, by the rule for a function
given by its name (§7.39.3): a parameter, a `let`, a `var`, the name of a loop or of a
lambda, and in the rules of a declaration a field, is meant first.

```
constant total := 7

function next(total: Int): Int {
    return total + 1
}
```

is a function that adds 1 to what it is given. In an action, where what is of
the aggregate is written `self.total`, `total` is the constant; where the file sees no such
constant, it is `E0225` with that as the `fix` (§7.12.11).

A constant never changes: a line that gives it, or a field or an item of it, a new value, or that calls
`append` or `remove` on it, is `E0252`.
One that is a function (`constant small := lambda n: Int => n < 3`,
`constant Int.small := ...`) is called as any value that is one (§7.50.3), `small(2)` and
`Int.small(2)`, and given where a function is expected; one that is none is `E0226`
before `(`, so `workingDays()` is an error. `Type.name(...)` that is no constructor, and no operation of an
effect, is the call of a constant, `E0295` where the type has none of that name. In a call `name(...)` a function that the file sees
goes before a constant that it does not see.

7.42.4 **Imports.** A constant of another folder or of the standard
library is imported by its own entry, `constant Int.zero` or `constant workingDays`; importing the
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
(`E0100` with one). Its type is any type, `Item` in it or not: `constant Item.all: List<Item>`,
`constant Item.next: function(Item): Item`, which is called as `Item.next(item)`. As for the type of any constant,
no aggregate and no entity is in it (§7.42.2), and `Item` is one where the shape is for `Entity` or `Aggregate`. Any other type before the dot is `E0226`; a name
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
and compiled as a function without parameters, whose name in the run form is
`Type.name`, or `name.constant` for one on its own, so that it is no function's; a use is a call of it. When the program has no other error:
first every constant is run once, as `entia run` runs a function without
parameters (§12.8), and the run checks the constant's own rules
(§7.42.2, §7.42.6.2); then the body of each becomes the value it gave,
and the rest of the program is proved, once, and built with those
values. So the proofs know each
constant exactly: with the value above, a rule `discount <= 35` holds
for `Order.maxDiscount`. A run that fails (an `Int` that overflows,
§7.17.3) is `E0296 constant-fails`, at the constant, naming the
failure. Functions are total (§7.19), so working out a constant always
ends. `entia run <folder> Int.zero`, or `entia run <folder> workingDays`, runs a constant as a function
(§12.8). Every constant is worked out so: it holds values only (§7.42.2), which the run form writes as literals, a
function as the case it is with the values it read (§7.50.5). No use of a constant makes an aggregate (§12.4.1), also where its expression made one to
read a number of it.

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
One proof reads at most 100,000 rounds this way (a list of 315 items
counted inside `all` over it; 20,000 before Y2a), and reads at most 2,000,000 items of lists
again in them (G24: a list that gets items in every round is not read again for each, but one
that is built anew in every round and grows is; before, such a build may not have ended. Where
another name keeps the list as it was, its items are copied, and 32 of them count as one);
past that, when the numbers are too far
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
nothing). The first rule that is false ends the run and is `E0310`, at the
part of the value that makes it false (§10.4: the second `key` here, together with the
first), worded as a proof would word it, without an example (a constant has no inputs):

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
Translation.broken.constant.entia:6:16: error[E0310] the invariant `keysOnce` of `Translation` does not hold here
    Translation.broken.constant.entia:3:16: together with this
```

A run that fails otherwise (an `Int` that overflows) is `E0296`, as
before. Where a constant uses another, a rule of the other that is false
is reported once, at the other. Nothing of a constant's own expression
is then proved by the solver, so how big a constant is no longer meets
the budget of §7.42.6.1: the run counts 1,000 keys inside `all` over them
in a moment. The run that checks has a budget of its own, the same on
every machine (a billion steps of the compiled code, about a second): a
rule whose loops would run far longer (over every `Int`) is not run to
the end; that constant's expression is proved as written instead, and so is
that of a constant that calls a constructor (what it needs, §7.15.1, is proved,
not run), as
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

7.42.8 **Not yet.** Constants of a type with type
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
**belongs to** the type (§7.42.1) and **is** of that type, so never one on its own: for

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
  takes types, or of an aggregate or an entity, which never has constants (`List<List<Int>>`,
  `List<Option<Int>>`, §7.42.1; `List<Order>`, §7.42.2). An argument is `E0230`.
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
intrinsic review. Nothing new reaches the run form or the code
generator. **[Lean: nothing new reaches the run form: a list literal of calls of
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
statements (`E0100` otherwise; an intrinsic has none; the other bodies:
§3.6). A blank line follows it (§8.2). `ensures` is a reserved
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
proofs have one, at what the body returns in that run (§10.4); one that is not proved is `E0311`. A promise about a
`var` that a loop assigns rests on what the proofs find that the rounds of the loop keep (§7.46.16), or on an
invariant of that loop (§7.19.7).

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
  body returns, on a test of nothing the rounds before left in a `var`,
  does so in a round whatever they did. It is read as: the loop returns
  exactly when there is a number from `first` to `last` for which the
  body returns, and it returns what the body returns for the least such
  number; after the loop, the body returned for no number from `first`
  to `last`. A value about which nothing is known (what a command called in
  the round gives) is one of its own for each round, and the same one
  wherever that round's is read: in the test, in what the round returns and
  in what it leaves in a `var`. Where the test reads what the rounds before
  left, it is known that some round may return and that the rounds before
  that one went on, and nothing of the test itself.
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
  proved, though `kept` builds its list with `append` in a loop.
  A list inside an item of
  a list is compared item by item too (Y4), so a list in a result is the
  same list at every depth. Calls whose bodies the proofs read exactly need
  nothing more. However many calls a proof reads, each is compared with those
  of the same function. Arguments count as the same where the proofs read
  them as the same terms (the same parameter, field or `let`), a `Decimal` with
  the same digits (§7.30.5), and what the same call gave: what a call gives is
  one value however often its body is read, so with `closed implies
  score(kept(answers) |> append(last)) > 3` known, the same expression under
  `if closed` is more than 3.
  A list made in the same way from the same parts is one list wherever it
  is read (G20): the list a state or a case of a choice holds
  (`sheet.life.answers`), an item appended, set or taken out, the list one
  `if` or `else` picks. Two lists with a different number of items are never one,
  also where they are made from the same list. So with an aggregate's invariant `life is Closed implies
  follow(form, life.answers)`, a function that `requires` that `sheet.life is
  Closed` may call one that asks for `follow(sheet.form, sheet.life.answers)`.
  Two functions that take, do and promise the same are one function in this,
  whatever they and what they take are called and wherever they are written: so
  `answers |> where(lambda a => a > 0)` written twice is one list. (Whether two
  functions kept in a field are equal is another question, §7.50.8.)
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
- *A call made for every item (G20).* A call inside a reading "for every
  position", or in the rounds of a loop read for all of them at once, whose body
  names a value of its own (what a loop left, a list it made) is the function on
  its arguments: one value for each, about which its body says nothing there. So
  is the same call outside, there with what its body says of it. So with `answers |> all(lambda a => points(a)
  > 3)` a function may return `points(answers |> at(i))` as more than 3, though
  `points` has a loop; the same holds of a call on a list made on the way
  (`rows |> all(lambda row => total(row |> append(k)) > 3)`), and of one that a
  loop's rounds add up. What tells it is only that the two are one, so
  `points(a + 1)` for every item says nothing of `points(answers |> at(i))`.
- *What a call gives comes first, what its body says after (G20).* A proof that
  needs only that two calls are one is lost among what their bodies say of the
  rounds of their loops, and the more is known the slower it is. So each proof is
  tried first with what every call gave as a plain value, and only then with
  what is known of how it came about. The same goes for the program's constants: a proof
  is tried first with a constant as a value about which its type's rules are known
  alone (its `invariants`, proved once for the constant, §7.42.6), and what is written in it is read where that is
  not enough. Before both it is tried with what the functions that the body calls
  call in their turn not read at all where that has a loop: only that the same call gives the same.
  `kinds(a) < kinds(b)` is an order whatever `kinds` does, and what its loops do is much to know. So a rule about `formOf(sent.form)` is proved without a look at the
  questions of any form, in the same time for two forms and for forty, and one about the
  points of `Form.habits` still reads them. The order changes no answer that a
  proof without a limit would give: each try is a proof on its own, from
  facts that hold.

- *Equal values are the same arguments (G20).* A call is the function on its
  arguments wherever it is written, so where two arguments are equal the calls
  give the same, also when they are written with other names: `if xs = ys {
  return total(xs) = total(ys) }` is `true`, whether the arguments are said to be equal
  (`requires`), are tested to be, or that follows (`k <= m and m <= k`, `xs = ys and
  ys = zs`), and for a list, a number, a text, a value, an `Option` or a list of
  those. A `Decimal` that is equal and written with other digits is another
  argument (§7.30.5). What is alike in part only is not equal: as many items, or one field
  of two. Where a rule reads what a call gave of a function that was called before it, the
  first thing asked is whether the two were given the same: that is a short proof of its own, and with it the rule is about one value. For
  all other rules it is tried last, for what is not proved without it.
- *What has nothing to do with it neither wins nor loses a proof (G20).* Of all that is known, what a
  proof asks on its way (whether two calls were given the same, what an item of a list or a round of a loop holds), and a rule that reads what a repeated call gave, is
  tried first with the facts nearest to it: those that say something of the names it reads, then those that say something of the names these read, and so
  on, where a name that most facts read leads nowhere. All that is known comes after. So a rule about `form.questions` is proved in the same way
  whether or not the form also has rules about its `levels`. Each try is a proof on its own, so what is left out can only cost a try.
- *A return under what is required (G20).* Where a function returns on a condition that its `requires` states, that return is the only way out: `first` returns the item it found, and
  what it returns is that item, not "that item, or else the one at position 0".
- *A value's rules are asked where it is made (G20).* The `invariants` of a value are proved where it is written (`Form { ... }`, `form with { ... }`) and
  known wherever it is read; what a function gives back is not asked for them again.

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

**Each function says what it gives (G34, 2026-12-29).** Niklas, 2026-12-29, of promises for the list functions: they "should have been there from the start". A function of
`standard/collections` with a body promises what is true and useful of its result, in ordinary Entia, so that one can read what it gives and a proof can start from it:

| Function | Promises |
|---|---|
| `max`, `min` | `highest: items \|> all(lambda item => not (result < item))`; `lowest` with `item < result` |
| `maxOrNone`, `minOrNone` | the same where the result is not `none`; `noneWhenEmpty: result is none implies count(items) = 0` |
| `first` | `passes: test(result)` |
| `firstOrNone` | `passes: result is not none implies test(result)`; `noneWhenNone: result is none implies not (items \|> any(test))` |
| `where` | `notLonger`, `allKept` (above) |
| `select`, `orderBy` | `sameCount: count(result) = count(items)` |
| `countBy` | `notLonger: count(result) <= count(items)` |
| `take` | `asMany: many >= 0 and many <= count(items) implies count(result) = many`; `notLonger: count(result) <= count(items)` |
| `contains` | `isIn: result = (items \|> any(lambda other => other = item))` |
| `allPaired` | `sameCount: result implies count(items) = count(others)` |

- **Why nothing of the others.** `all` and `any` are the words that promises are written in, and `areUnique` is one line of them. `count` with a function: that it is between 0 and `count(items)` is known from its loop, and saying it as well
  makes programs that are refused up to a tenth slower. For the same reason `countBy` does not say what each count is, nor `where` how many it keeps. `sum`: `Addable` has no order and no more to say.
- **Proved without a guess.** The loops of `max`, `min`, `maxOrNone`, `minOrNone` and `orderBy` have the `invariants` they need written in `standard`, so no program that uses them waits for what is
  guessed (§7.46.16): `max` of a list of texts is checked in half a second and not in seven.
- **A real order.** `max` and the three like it are proved for each type they are used with, by the `<` of that type (§7.24.3). Where that `<` is no real order there is no highest item (Niklas, 2026-12-29: a build error):
  `a < b` and `b < c` and not `a < c`, or `a < a`. A real order is any by which a type may be sorted, two that are neither less nor greater than each other included.
- **A real order that is not proved.** `f(a) < f(b)` is always proved, whatever `f` does, and so are orders by several fields and by lists compared by position that `return` as soon as they know. Of any code it cannot always
  be proved that it is a real order, so one that keeps its answer in flags, or counts the position in a `var` of its own beside `for each part in a.parts`, is `E0311` at that `<`: write it so that it returns at once and goes
  `for each i in 0 to count(a.parts) - 1`, or write the loop of `max` in the program, which promises nothing. `orderBy` takes any `<`.
- **At what the program gave.** A promise of a function of `standard` that does not hold for a type, or is not proved, is reported at the operator or function of the program that the shape asks for, with what is promised as another place:

```
lessThan.operator.Step.Step.entia:2:10: error[E0310] with this `<`, `max` for `Step` does not keep its promise `highest` when count(items) = 3
    .entia/libraries/standard/collections/max.function.List.entia:8:9: what it promises
```

7.43.7 **Run form, Lean.** `ensures` is not in the run form (§11.3) and
nothing is evaluated for it. **[Lean: nothing to state; that the proofs
are sound is the open obligation of §7.19.4, which now covers the
readings of §7.43.5. The same call adds no axiom of its own: that a
function gives one result for its arguments is what its run form, a
function in Lean, already is; every formula that uses it is re-proved
by Lean with `--certify` (§7.48).]**

7.43.8 **Not yet.** Promises on actions, constructors and commands;
`ensures` on an intrinsic; a promise of `select` about each item of
its result (`where` promises `allKept` since Y2a); that what `orderBy`
gives is in order; a body may not end without a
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
kinds share one `invariants` block, one set of names (`E0200`) and one
proof. It may read a field of a state where a test before it says the aggregate is in that
state (`status is Closed implies status.count > 0`, §7.12.12). An invariant of an entity may read data since V2a (§7.45).

7.44.2 **The guarantee.** In an accepted program, every invariant of an
aggregate holds for the aggregate every constructor makes and for the
aggregate every change action leaves. So it holds for every aggregate a
command works with, except one a store has just given, which is checked
at that call (§7.37.1).

7.44.3 **What is proved.** One obligation per invariant, those on states
included, per constructor
and per change action; a deleting action has none. An aggregate or an entity without a
constructor is taken to start with every dimension in one of its start states and its
owned lists empty, and its invariants on states are proved of that.

- *A constructor:* for all arguments, **if** every rule of its
  `requires` holds (§7.25.1, D2), **then** the invariant holds for the
  aggregate made: every field is the parameter or the value it is set
  from, every dimension is in the start state named. A constructor that
  leaves the identity out (§7.34.2) is proved for every identity.
- *A change action:* for all aggregates and all arguments, **if** every
  invariant of the aggregate holds before the action, those that read
  data and those on states alike, **and** the action does not fail
  (every `requires` rule holds, every dimension it sets is in a state with a
  transition to the new one), **then** the invariant holds after it.

As in §7.19.3 the parameters are valid values of their types (a
parameter of a refinement keeps its rules), and numbers are the integers
themselves: an action in which an `Int` would leave its range fails with
`Overflow` and changes nothing (§12.3), so it leaves no aggregate to
prove anything of. The action is read as §12.3 runs it, from top to
bottom (§7.12.11): each line on the aggregate the lines above it made, an
`if` by the branch its condition picks there. The invariant is proved of
the aggregate at the end, not between the lines.

Each obligation is about one action on its own: what is known before the
action is that the invariants hold, and nothing else (decided by Niklas
2026-12-25). So an invariant that is true of every aggregate the program
can reach but does not follow from the invariants is not proved; the
error names the missing fact when it finds it (§7.47.2), and it is written
as one more invariant. It is then proved itself, and checked when an
aggregate is loaded.

```entia
invariants {
    lateMeansUp: stage is Late implies flag is Up
    lateCounts: stage is Late implies count > 0
}
// `prime` moves flag Down to Up and sets count := 0. Only `advance`
// (which requires flag is Up) moves stage to Late, so no run makes a
// Ticket that is Late with flag Down. `lateMeansUp` says so; without it
// `lateCounts` is not proved after `prime`:
```

```
error[E0311] cannot prove that the invariant `lateCounts` of `Ticket` holds after `Ticket.prime`: it would not hold when count = 1, stage is Late, flag is Down, but no `Ticket` that keeps its invariants can be like that; with the invariant `stage is Late implies flag is Up` among them this action is proved
```

(Until 2026-12-25 the proofs also assumed that the states were a
combination the state checker had found, which a loaded aggregate need not be.)

There is one body: the one that runs is the one that is proved (§11.5). The
parts of it, `let`s, calls of actions, `if`s and loops, are read as
the same parts of a function are (§7.19.3).

7.44.4 **Diagnostics.** An invariant on states that is not proved and that
the state checker has a run to is `E0300` with that run (§7.8). Any other obligation that can be false is `E0310
rule-broken`, at the part of the constructor or the action that breaks it (§10.4; where that is not known at its name, after the
dot, in its file), naming the invariant and the aggregate; for an
action, with a run that gets there when one is found, or as `E0311`
with the invariants that rule the example out (§7.47). `found` has
values that make it false: the fields the aggregate has before the
action, its states as `dimension is State`, and the arguments (for a
constructor the arguments alone); `rule` is `{ "kind": "invariant",
"name", "of": <aggregate> }`. An obligation that is neither proved nor
shown false is `E0311 cannot-prove`, at the name of the constructor or the action. For an aggregate
or an entity without a constructor, the place is the invariant's name. Each rejects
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
  proved after either.
- What a move puts in the fields of a state is followed as any field is. Data in an
  invariant of an entity is §7.45.

7.44.6 **What a store gives.** An aggregate that comes from a store is
checked against all its invariants (§7.37.1): the
proofs are about what the program makes, not about what the store held.
So what a proof assumes of an aggregate is what loading checks, no more
and no less (case `results/impossible-states`).

7.44.7 **Trusted and proved.** Trusted as in §7.19.4: the translation of
the body and the invariants into solver formulas, and the solver's answer;
`--certify` takes the solver out of it, by having Lean prove the same
formulas again (§7.48). There is no second description of an action to
compare with: the prover, the code generator and the Lean executor read the
same body (§11.1). With `--audit` the Lean executor evaluates every
invariant that reads data on every aggregate a run makes. Not proved in Lean:
that the formulas say what the body does, for an action as for any function
(docs/VERIFICATION.md §7; PLAN.md).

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
E8): a check that reaches it is not known, `E0311`, never a hang. Neither
limit ends the reading of what is asked: what is left of a list after many
changes is written through each of them. So a check that would be more than
5,000,000 characters written out is not asked (2026-12-27), and the sum of
a term of more than 10,000 is not worked out: both are not known. The
backstop is far above what a proof within the step limit takes, so the
step limit stays what decides. A proof that reads the items that rounds appended to a list (§7.46.12)
may take a third of the steps (2026-12-28): those found take less, and the rest only made a refusal take longer.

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
  reached (by identity, `self.lines[line].parcels[parcel].weight := weight`,
  or by a `for each` at any depth), and a value may read an outer loop's
  entity (`parcel.weight := parcel.weight + line.quantity`). A list the action does not change is not proved again.

An entity that no member changes keeps its invariants, and so does every
entity `append` adds: only a constructor makes one. `remove` takes one
away.

An invariant of an entity is read as a rule of every item of the list,
down the path of lists to it, and proved where the body changes something
on that path. Nothing of it is written in the run form (§11.5).

7.45.4 **Rules of a constructor of an entity.** A constructor of an entity
may have `requires`, rules on its parameters (§7.25.1), and since X1b
`let`s and values worked out (§7.54.1). They are proved where the constructor is called (§7.15.1), an
error being at the constructor's name in the command: `E0310`, with `rule` `{ "kind": "requires", "name", "of":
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

7.45.7 **Trusted and proved.** As §7.44.7: there is one body, the one
that runs, and the prover reads it. With `--audit` the Lean executor
evaluates these invariants on every entity of every aggregate a run makes.
That the rules of a constructor hold for the arguments a command gives is
trusted to the prover, as a function's `requires` at a call is (§7.19.4).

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

7.45.9 **What a change of an owned list leaves.** A change of an owned
list gives the aggregate a new list (§11.1), and the proofs read it as they
read any list. What each statement leaves:

- `self.lines.append(line)`: the list with `line` at its end; the action goes on
  only when no entity of it has that identity.
- `self.lines[line].drop()`: the list without the entity at the position where
  `line` is found; the action goes on only when it is there.
- `self.lines[line].quantity := quantity`, a state that is set, and an edit of one of its
  lists, at any depth (`self.lines[line].parcels[parcel].weight := weight`): the
  list with that one entity changed, every other as it was. A state is set
  only from one with a transition to it.
- `for each line in self.lines { ... }`: a loop over the positions (§7.17.2),
  in which each round changes the entity at its own position (§7.46.10).
- `self.tags.remove(value)` from a list of values: the list without its first
  item equal to `value`, the same list when it has none.

7.45.10 **Which entity.** Two identities may name the same entity. After
`self.lines[a].quantity := 1`, `self.lines[b].quantity` is read as 1 when `a = b` and
as it was when not, so an action that names two lines is proved for both
cases.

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
    for each line in self.lines {
        line.price := price
    }
    self.worth := price * self.units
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
  `sumRange_atLeast`); a term that reads only the number plus or
  minus `k` is the sum over the range moved by `k`, and one that reads only `k` minus the
  number is the sum over the range turned round (`sumRange_move`, `sumRange_back`);
- a term that is `f(number)` before a place `k` and `f(number + 1)` from it
  on, as the items after a removed one move up by one, is the sum of `f` over
  one round more, less `f(k)` (`sumRange_remove`), and a term that is
  another one at a single place differs by that place's two terms
  (`sumRange_change`): so several items can be removed, added and changed
  after each other;
- what is left is written with a function `P` for it, whose steps are
  that term (`P(t) - P(t - 1)`, stated at the numbers used; such a `P`
  always exists: `prefix_step`, and the sum is `P(last) - P(first - 1)`:
  `sumRange_steps`); one sum over the same term is the same `P`
  wherever it is read;
- a count is between 0 and the number of rounds (`sumRange_indicator`);
- a sum is at most another over the same numbers when each term of it is at most the
  other's (`sumRange_le`; G16, 2026-12-27), and where they are the same each term is (§7.46.23). The other may be a sum the proof reads, or the sum
  of 0s (`sumRange_nonneg`, `sumRange_nonpos`); and where what is to be proved compares several sums over the
  same numbers, each any number of times, and a number for each round, what one side has more
  than the other is one sum (`sumRange_add`, `sumRange_mul`, `sumRange_count`), compared with the sum of 0s: so
  the items a `where` keeps when they are at most 10 add up to at most `10 * count(result)`, and `self.shipped := self.shipped + line.quantity` for each line keeps
  `shipped >= 0` when a line says `quantity >= 1`, and keeps it at least the number of lines. The
  proofs are given this only when they do not succeed without it: first the sums of a proof
  against each other, at most 12 pairs with those of what is to be proved first, then each
  against 0, and that a count for each item of a list is at least 1 where one of its rounds counts
  (`sumRange_one`), and last with each sum as a number about which only this is known. A sum in a sum, as of the rows of a
  list of lists, is compared for each round around it, so this holds in lists of lists of any depth. A sum that was worked out with what the lines before the loop tell (`k <= n` in an `if`) is
  compared only where that holds.

The items of a list are read as in §7.43.5 and §7.45.9, so what a change
of an owned list leaves comes out as these facts: `append` adds the new
item's term, a change by identity takes the old item's term away and
adds the new one's, `drop` takes the removed item's term away, and `for
each` gives the sum of the changed items. **[Lean: the facts above are
proved for every commutative ring (the integers, and the numbers the
proofs read decimals as; the sign for every ordered one), the count
bound for the integers, and
`Entia.Run.iterate_adds` proves that the executor's loop leaves the sum
in an `Int` `var` (a `Decimal` one is read the same way; its statement
waits for the Lean decimals to be numbers, not digits); that the prover
writes these facts is trusted, §7.19.4.]**

7.46.3 **What is proved with them.** Everything of §7.44 and §7.45 that
reads a sum or a count of an owned list, and every `requires` and
`ensures` of a function. `units = lines |> sum(...)` with `self.units :=
self.units + line.quantity` after `self.lines.append(line)`; `lines |> count(lambda line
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
by its count (§7.43.8). Where the solver gives up on an obligation with no sum in it, an example is
also looked for among lists of at most 3 items. What is shown is run first (§7.46.15).

```
error[E0310] the invariant `unitsMatch` of `Order` does not hold after `Order.addLine` when units = 0, count(lines) = 6, line.quantity = 0, line.price = 1
```

7.46.5 **Not yet.** (A change of an entity that works a value out of the
entity's own data, `line.price := line.price * factor`, is §7.12.13 since
E8, 2026-12-14; the worked example of docs/VERIFICATION.md §3.3 is
proved with no hint.) Sums of `var`s of other types (`Money` with its own `+`); sums inside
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
actions (`tags |> areUnique(lambda tag => tag)`, §7.41.5, is this rule and
the way to write it since G35; it is written out here to show the count):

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
        fresh: not (self.tags |> contains(tag))
    }

    self.tags := self.tags |> append(tag)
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
  is the count before it plus the new item, and after several each adds
  its own, whatever the places are written like.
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

That a count that reads an outer position is 0 when nothing counts is given only in a second try
(§7.46.2). That a first round
that counts exists is stated only where a rule's counterexample names a
position (§7.46.8): stated for every outer position, the solver would
make a new count for every round it finds, without end.
What such a count reads apart from its round is a number of its own sort, or a truth value as 1 or 0 (2026-12-29): a `Decimal` was read as a whole number there, so that as many items were equal to `2.5` as
to `2.25`, and a false promise could be proved (`loops/counts-of-decimals`).

7.46.7 **Lists a loop appends to (Y2c, 2026-12-20).** Niklas,
2026-12-19: "countBy over input lists and 'every item at least once'
still can't be proved". Nothing new is written. A loop
whose rounds only append to one list declared
before it, where neither the items nor whether they are appended read what
that list holds, is read exactly (as a loop that only adds is, §7.46.1).
Here a round appends at most one item; one that appends several is
§7.46.13. A round that makes the list empty (`kept := []`), under an `if` or in a
function it calls, does more than append, so its loop is not read this way:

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
arguments are taken to give one result (§7.43.5). Where every round appends, the
item at place `j` is that of round `first + j`: no functions are named, and the order is known. What a loop's
own invariants say is known after it as well (§7.46.13).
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

**When no round appends (G9, 2026-12-26).** A list that the test of the loop never lets a round append to is what
it was before the loop: `numbers |> where(lambda n => n > 3 and n < 2)` gives an empty list. Such a `where`
was refused before, with `E0311` inside `standard`. **[Lean: `Entia.Sums.steps_stay`: a count is what it was until a round counts.]**

**A rule on every item, read by rounds (G9).** `all` over such a list, inside another `all`, a `select` or a loop, is one on the
rounds: what the test and the item of each round are is a function of the rounds around it. So
`all |> select(lambda one => one |> where(lambda n => n > 0))` is known to be lists of numbers above 0, at any
depth. **[Lean: `Entia.Sums.picked_every`.]**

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
by Lean in about 7 s. A rule that is false stays so (`E0310` for
"every key at least twice", case `functions/first-rounds-unproved`); a
rule that cannot be proved takes that tenth of the budget longer (about
0.3 s).

Since G39 a count that says two such rounds (§7.46.26) gives the first as
well; what is above is for the other ones, whose range reads a position
that the count is not told.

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
- **What a call in a round promises is known after the loop (2026-12-24).**
  For each round that ran and came to the call, what its `ensures` says of
  that round's arguments and answer holds, where the call ended well: after
  `for each k in 1 to 3 { let x := need(n) }`, where `need` promises `yes:
  n > 0`, `n > 0` is known. With a last number that may be below the first
  (`1 to m`) it is known only where a round ran (`if m >= 1`), and with an
  `if` around the call only where some round's test held. When a round
  returns, the rounds after it did not run, and nothing is known of
  calls in them; a loop that ended without returning ran every round,
  whatever its test reads. Inside a round it is known of the calls before in
  that round and of the rounds before it, not that the round before
  came to a call its test may have kept it from. After `try` it is known of the rounds in which the call gave
  its value, so of all when the block of each failure returns or fails.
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
  A round may append several items: the lemma then asks for as many in each round (§7.46.14).
- **Two rounds that count.** A count of 0s and 1s with two different
  rounds that count is at least 2: keys once in a form then give that two
  questions at different positions have different keys. Since G39 this is
  stated in general (§7.46.26).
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
- **Asked directly (2026-12-26).** The solver first rewrites a question as a
  whole and then looks for an answer. Where many `if`s stand inside each other,
  as after several items removed in a row, that rewriting can use the whole
  budget. A question without an answer is therefore asked once more without
  it, with the same budget and the same script, so Lean re-checks the same thing.

`fill` is proved in about 6 s (release build), the questionnaire app's
`answer` command in about 1 s since Y6 (3 s before); Lean re-checks it (§7.48.6). Asking every
question instead (no `askedWhen` test) stays `E0311`. **[Lean:
`Entia.Sums.picked_before`, `picked_same_rounds` and `steps_two_points`
prove that `before` exists, that two `rank`s of the same rounds agree,
and the two-point count; that the prover writes these facts is trusted,
§7.19.4.]**

7.46.10 **Loops that change an aggregate (2026-12-23).** An action goes
through a list and changes its entities, and other fields on the way. The
proofs read such a loop without rounds being counted out, whatever the
length of the list, place by place: a **place** is a `var`, a field or the
state of the aggregate, or a field or the state of an entity at any depth.
What a loop does to one place does not hide what it does to another. After
the loop:

- *The list the loop goes through.* Each round changes only its own entity
  (§7.14.4, `E0235`), so the entity at a position is what the round at that
  position made of the one that was there. **[Lean: `Rounds.walk_items`]**
- *A place that adds.* As §7.46.1.
- *A list the rounds append to.* As §7.46.7.
- *A place that a round gives a value that hangs on nothing the rounds
  before left*, such as `found := true`, `self.status := Closed` or
  `last := line.price`: it holds what the last round that did so gave it,
  and what it held before when none did. **[Lean:
  `Rounds.written`]** What another place held before the round is such a
  thing the rounds before left: after `last := next`, where the rounds also
  change `next`, `last` is some value of its type (2026-12-26).
- *What the loop did not fail on.* When the loop has ended, every round
  passed its checks, so what the checks say holds for each.
- *A value the proofs know nothing of*, such as a text with names in it
  (`"{code}-1"`) or a count of the very list the loop is changing, is some
  value of its type, one for each round. So a field set to one is unknown
  after the loop, and nothing else is.
- *Any other place* holds some value of its type after the loop; an
  invariant that needs more is `E0311`.

The rounds before the one being read are known the same way: inside round
`i`, the entities at the positions before `i` are changed, the one at `i`
and those after it are as they were.

```entia
action Order.shipAll() {
    for each line in self.lines {
        if line.status is Open {
            line.status := Shipped
        }
        self.shipped := self.shipped + line.quantity
    }
}
```

keeps an invariant such as `shipped >= 0`, when the entity says `quantity
>= 1`, and every invariant of the lines.

7.46.11 **How much the proofs read.** What a long body leaves is written as
one term; a part of it that is used more than once is given a name, so the
term does not double at every line. What the two sides of an `if` have in
common is written once: after `if a > 0 { x := x + a }`, `x` is `x + (a, or 0
where a is not above 0)`, and not one of two values that each hold all that `x` was
before. A term that would still be longer than
50,000 characters is read as some value of its type, and what then cannot
be proved is `E0311`: a long action never makes the build hang.

7.46.12 **What a list holds follows from what made it (G16, 2026-12-27).** Niklas, 2026-12-27: "We
probably need some way of saying the elements are unchanged", "Same elements maybe we gave subset too?".
Nothing new is written. A list that rounds appended to (§7.46.7) holds the items of those rounds, each
as often as a round gave it, and the items it had before. So whatever is added up over the list is added
up over what made it:

- a sum over the items that rounds appended is the sum over those rounds, of the same term for the
  item of the round, where the round appends (`sumRange_made`);
- as many items were appended as rounds appended one (`made_count`);
- a sum over a list that had items before the loop is the sum over those and the sum over the
  appended ones (`sumRange_split`). Where a loop of a program writes such a range itself, `0 to k + count(kept) - 1`,
  that is so only where `k` is not below 0, and the proofs say so;
- a sum over a part of the places, as from the second one on, is over no rounds that are known: it is read place by
  place, and the sum over all places so read is the one over the rounds. So what a loop adds up of the last item of
  `kept` and then of the ones before it is what `sum` gives of `kept`.

A count is such a sum, so how often one item is in a list is known too. The rules are used again for the
list the rounds went through, until a list is reached that nothing is known of, so they hold for any number of
steps in a row, and for every loop that is read by §7.46.7: `where` and `select` of the
standard library, and those of a program. Together with §7.46.2 they give what a list has in common with the one
it was made from:

- *the same items*, in another order (`reversed`, two items that change places): every sum and count is the same;
- *some of them* (`where`, the first three): of numbers from 0 on, they add up to at most what all add up to,
  and an item that was there once is there at most once;
- *the same and more* (`append`, one list after another): the sums and counts add up.

```entia
action Order.dropCheap() {
    let cheap := self.lines |> where(lambda line => not (line.price > 3))
    self.lines := self.lines |> where(lambda line => line.price > 3)
    self.total := self.total - (cheap |> sum(lambda line => line.price * line.quantity))
}

function reversed<Item: Type>(items: List<Item>): List<Item> {
    var out: List<Item> := []
    for each i in 0 to count(items) - 1 {
        out := out |> append(items |> at(count(items) - 1 - i))
    }
    return out
}
```

After `dropCheap` the invariant `total = lines |> sum(lambda line => line.price * line.quantity)` is proved, and so is
`(result |> sum(lambda n => n)) = (numbers |> sum(lambda n => n))` of a function that returns `reversed(numbers)`.
What is not so is refused as before (§7.46.4): that `where` keeps the sum, or, of
numbers that may be below 0, that it adds up to at most as much.

Of a list that a proof reads, how many rounds appended is given only when the proof does not succeed without it
(§7.46.2): most need not read it.

Not yet, a step of its own in PLAN.md: loops that change a list they read, as in `orderBy` ("Prove loops one step at a time"). **[Lean: the facts named here are proved in `proofs/Entia/Core/Sums.lean` for every
commutative ring, for every `rank` and `place` of which the prover states what `picked_ranks` proves; that the
prover writes them is trusted, §7.19.4.]**

7.46.13 **Rounds that append several items (G16, 2026-12-28).** Nothing new is written. A round of a loop read by
§7.46.7 appends a *part*: any number of items, one after another. It may append twice, a second time only
under a test, on both sides of an `if`, or in a loop of its own, at any depth; a list of lists made one is such a loop:

```entia
function flat(rows: List<List<Int>>): List<Int> {
    ensures {
        count: count(result) = (rows |> sum(lambda row => count(row)))
        sum: (result |> sum(lambda item => item)) = (rows |> sum(lambda row => row |> sum(lambda item => item)))
        nothingNew: result |> all(lambda item => rows |> any(lambda row => row |> any(lambda one => one = item)))
    }

    var out: List<Int> := []
    for each row in rows {
        for each item in row {
            out := out |> append(item)
        }
    }
    return out
}
```

How many items round `p` appends, `size(p)`, is a sum of what its body appends: 1 for an `append`, 0 where a test
does not hold, and for a loop inside how many that loop appends. Beside `rank(j)`, the round that appended the item at place `j`, the proofs
name `spot(j)`, which of its round's items that is (from 0), and `place(p, k)` is the place of the item at spot `k` of
round `p`: the pairs of a round and a spot below its size, and the places, are one to one. The item at place `j` is the one
that round `rank(j)` appends at spot `spot(j)`. A round of at most one item is the same rule with a size of 0 or 1: it has one spot, which is not named.

So §7.46.12 holds as it is: a sum over the items is the sum over the rounds of the sum over the spots of a round
(`sumRange_parts`), and as many were appended as the sizes add up to. Where the spots are those of a loop inside or of a list, that inner sum is again one over
what made them.

A round may read how many items the list has so far (`count(out)`), in a test or in an item, in a loop at any depth. That count is what
the list had plus the sizes of the rounds before, so it is at least the one and at most the count at the end:

```entia
function firstOnes(rows: List<List<Int>>, most: Int): List<Int> {
    ensures {
        noMore: count(result) <= (rows |> sum(lambda row => count(row)))
    }

    var out: List<Int> := []
    for each row in rows {
        for each x in row {
            if count(out) < most {
                out := out |> append(x)
            }
        }
    }
    return out
}
```

Which items the list has so far a round may not read: `distinct`, which does, is "Prove loops one step at a time".

What a loop's own `invariants` say of it is known after the loop, also of a loop that is read exactly: it is proved where the loop is,
and reported there when it is not, and what follows from it is then not reported a second time (`rows/line-of-a-loop-wrong`).

**[Lean: `Entia.Sums.part_ranks` proves that such `rank`, `spot` and `place` exist for every size from 0 on, and `sumRange_parts` that
a sum over the items is the sum over the rounds of the sums over their spots; that the prover writes these facts is trusted, §7.19.4.]**

7.46.14 **Two lists compared (G16, 2026-12-28).** Nothing new is written. `=` on two lists means to the proofs what it means in a run: they have as
many items, and the items at each position are equal. That is so for lists however they are made, of any item type and at any depth, also inside
values, options and other lists.

For lists that rounds appended to, that needs the *place* each item comes from: a round, and for a round that appends several, the spot in it. The items are in
the order of their places, and there is one for each place that a test lets through. So:

- *The same places, the same list of places.* Where the same places hold an item in two lists, they have as many items, and the items at one position come
  from the same place. What is then left to compare is the item that each makes of it.
- *Through other lists.* A list made of the items of another (`where` of a `where`, all items of a list of lists) is one over the places of that other list,
  through any number of steps: a place then has the round of that list, the spot in it, and so on.
- *From either end.* The places counted from the last are the places in turn: `reversed(reversed(items)) = items`. How a loop numbers
  its rounds makes no difference: `1 to count(items)` that reads `items |> at(count(items) - i)` turns the list round as well.
- *One list after another.* Where the rounds before some round do one thing and those from it on another, the first items are those of the first rounds.
- *One item more.* The same where one list has some rounds more than the other, first or last: `big = (tags |> where(lambda n => n > 5))` stays true in an
  action that appends an item to `tags`, and to `big` where it is above 5; also for several items one after another.
- *In each item of another list.* Lists made for each item of a list, or in each round of a loop, are compared in every round, at any depth:
  `rows |> all(lambda row => (row |> where(f)) = (row |> where(g)))`, where `f` and `g` let the same items through; also with an item more in each,
  `(row |> append(n) |> where(f)) = (row |> where(f) |> append(n))` where `n` passes.

```entia
function longAndShort(words: List<Int>): List<Int> {
    ensures {
        inOneStep: result = (words |> where(lambda n => n > 5 and n < 9))
        eitherOrder: result = (words |> where(lambda n => n < 9) |> where(lambda n => n > 5))
    }

    return words |> where(lambda n => n > 5) |> where(lambda n => n < 9)
}
```

That the same places hold an item in both is a small proof of its own, and what follows of the lists a fact of the others, so it also holds where it is known only on
the way there: after `if items |> all(lambda n => n > 5)`, `(items |> where(lambda n => n > 5)) = items`.

Equal lists are one list to everything that reads them: their sums and counts are equal, so are the lists that a `where` keeps of each, also where they are equal
only because a `requires` or an `if` says so; a list that is equal to one written out has its sum and its count, however
it was made, and so do those it is made of (`(xs |> where(f)) = [1, 2]` says that the sum of `xs |> where(f)` is 3); and a function that is not known gives the same for
both (§7.43.5); for a list with `Decimal`s in it only where the digits are the same too (§7.30.5). A sum over the numbers up to `a` is the one up to `b` where `a = b`. And
a list made in a round of nothing that the round has (`items |> where(...)` with a test that does not read it) is the same list in every round.

What is not so is refused with an example where one is found (§7.46.4): that `reversed(items) = items`, or that two lists with the same sum and as many items are equal.
Where lists are compared item by item the solver looks for a proof first, and for an example only among lists of at most 3 items: looking among all of them can go on
long after the proof has failed, and finds no more. So a promise that cannot be proved is refused in seconds.

There will always be lists that are equal for a reason the proofs do not find, such as two whose items take a calculation of their own to be seen equal: `E0311`. Not yet, and `E0311` too:

- a list of trees (items that hold lists of their own type) whose children are made anew, `trees |> select(lambda t => Tree { n := t.n, parts := t.parts |> where(f) })`: it is
  equal to another only where that is made alike ("Let functions walk through trees"). Trees that are kept as they are (`trees |> where(f)`) are compared like any items;
- lists made by loops that change what they read, as `orderBy` does ("Prove loops one step at a time").

**[Lean: `Entia.Sums.same_places` proves the first rule for places of any kind with an order; `parts_listed` that the items of rounds are such a list,
`through_places` and `backward_places` that it stays one through another list and from the other end, `places_split` which items are those of the first rounds;
that the prover writes these facts is trusted, §7.19.4.]**

7.46.15 **An example is run before it is shown (G16, 2026-12-28).** Nothing new is written. What the proofs know of a body is less than what a run
makes of it: of a list that rounds appended to they know how many items it has and where each comes from, of a sum how it compares with others, and after a loop
that hangs on the rounds before only what its `invariants` say. That is enough for a proof. But values that fit all of it need not be those of a run, so an example found
that way may show nothing. Before, that a `where` keeps a sorted list sorted was "does not hold", which is wrong.

So there is one rule, for everything that is proved: promises, what a call `requires`, the rules of values, aggregates and entities, the `invariants` of loops:

- Where what is known is all that a run makes, an example of the solver is one.
- Elsewhere the body is *run* on the example's values: the values it is given, with each item of its lists, and every loop round by round, with the calls in it. Only where the
  rule breaks there too it is `E0310`, with that example. Otherwise it is `E0311`: nothing says that it is false.
- An example is also looked for where the solver gives none: by a run on lists of 1, 2 and 3 items each, whose items may be anything.

```entia
function above(marks: List<Int>, k: Int): List<Int> {
    requires {
        sorted: isUp(marks)
    }
    ensures {
        stillSorted: isUp(result)
    }

    return marks |> where(lambda mark => mark > k)
}
```

is `E0311` at `stillSorted` (it is true, and not proved yet), and with `marks |> select(lambda mark => mark * mark)` in its place it is `E0310` with `count(marks) = 2`. A rule in the
`invariants` of a loop that a round breaks has an example as well: the values with which the run comes to that round.

A run that comes to something unknown does not count: a call that is not read through its body, a kept function that the program does not have, a loop of more rounds than
are read one by one (§7.42.6). An example with more than 300 items in its lists is not run. So `E0311` still says only that nobody knows. For an
aggregate the run is that of the one action; whether the program ever comes to where it starts is §7.47.

Every value in an example is one that its type has. To the solver there is an `x` with `x * 3.0 = 1.0`, but no `Decimal` is that, and an `Int` above 9223372036854775807. Where its example
has such a number, another is asked for, of `Int`s in their range and `Decimal`s of at most three digits after the point, in lists of at most 3 items; where there is none it is `E0311`. What is
worked out on the way from such values is not looked at: a run that ends with `Overflow` (§7.62) may be the example.

**[Nothing here can make a proof hold: only what is not proved is asked. That a body with given values is read as it runs is trusted, as for `entia run` (§7.19.4).]**

7.46.16 **What stays true from round to round is guessed (G21, 2026-12-29).** Niklas, 2026-12-26: "We are really struggling proving all kinds of stuff for
lists it seems"; 2026-12-28, of rules for loops: "i don't want to have to express it in a proof language". Nothing new is written. A loop that hangs on the rounds before
it was read with what its `invariants` say and nothing more, so without them almost nothing about it could be proved (`E0311`):

```entia
function highest(marks: List<Int>): Int {
    ensures {
        notBelow: marks |> all(lambda mark => mark <= result)
    }

    var best := 0
    for each mark in marks {
        if mark > best {
            best := mark
        }
    }
    return best
}
```

is accepted now. The proofs guess that after each round `best` is at least every mark *walked so far*, prove that, and use it after the loop.

One rule, for every loop in every body (functions, commands, constructors, actions, deletions), written or read in a call, at any depth:

- **Where the guesses come from.** From what is asked: of the promises, of what a call after the loop or in it `requires`, of the rules of the value, entity or
  aggregate that is made or changed, and of what callers ask of the result. Each is read backwards from where it is asked to the end of the loop, and each part of it is a guess of its
  own. What says something of all the items of a list the loop walks is also said of the items walked so far, and what says something of the last number, or of how many items
  there are, of the number of the round. What is asked of the result of a call, or of what an action changed, is asked of the body that is called, whatever is written around the call and however many calls are between: each part
  of it there, without what that body does not know (`marks |> all(lambda mark => mark + bonus <= highest(marks) + bonus)` asks of `highest` that no mark is above what it gives). Of what a command gives, only
  what it promises is known (§7.52), so nothing is asked of it. With them how the numbers and the lengths of lists that a round changes compare with each other, with where they began and with the number of
  the round. Where that is not enough, also what a round needs of the one before it. And of a loop with a `return` in it, that what it returns is as asked.
- **Only what is proved counts.** A guess is kept when it holds before the first round and after every round that does not return, where *all* the guesses that are kept hold as the round
  begins. Those that do not are left out, and the rest is proved again without them, until all that is left is proved. A wrong guess costs time and can make nothing hold: most are
  left out before that, since the body, run on a few small values, shows them wrong. A run shows nothing from where something that is required does not hold: no run of the program is so.
- **What is kept is known** as the rule of an `invariants` block is (§7.19.7): as each round begins, and after the loop where a round ran and none returned. What says nothing of the number of the
  round, nor of the items walked so far, is known after a loop of no rounds too.
- **Only where it is needed.** The proofs guess when something was not proved without, and only for the loops that this reads. What was proved, or shown false, is not asked again.

`invariants` that are written stay what they were: each has to hold, and an error says which does not. They are given to the guesses, and the guesses to them. What the compiler tried for the
rounds of an action that calls actions (§7.13.5), every invariant of the aggregate, goes the same way.

Not guessed (`E0311`): anything that is neither asked nor needed nor one of the comparisons above, for which an `invariants` block says it. And not yet: what a function with such a loop gives for each
item of a list (`classes |> all(lambda marks => marks |> all(lambda mark => mark <= highest(marks)))`), where only what the function promises itself, in its `ensures`, is known.

**[Lean: `rounds_keep` (what is left, assumed together, holds after every number of rounds, and nothing is assumed of what was left out), `rounds_begin` (what is proved of a round from
them holds of each round that is reached) and `rounds_keep_more` (what was proved first is not proved again with more). That each script asks these is trusted, as for every
proof (§7.19.4).]**

7.46.17 **A list built anew may have the same items in another order (G24, 2026-12-29).** `orderBy` puts each item of a list in its place among those before it, so a loop builds
a new list in every round. That nothing got lost and nothing came twice had to be believed, or was `E0311`:

```entia
function inOrder(numbers: List<Int>): List<Int> {
    ensures {
        sameSum: (result |> sum(lambda number => number)) = (numbers |> sum(lambda number => number))
        hasAll: numbers |> all(lambda number => result |> contains(number))
    }

    return numbers |> orderBy(lambda number => number)
}
```

is accepted now, as for every loop that builds such a list, whatever it is called. One rule:

- **What is guessed.** Of every list that the rounds of a loop build and every list of the same type of items that they walk: that the first has the items walked so far, each as often as they came, in some
  order. Or those and one more, or without one, where a test that the rounds set says so: an item put in its place is there once `placed` is true. As all guesses these are only used
  where they are proved (§7.46.16).
- **What is asked for it.** That both lists have as many items, and that the items count for as much together *whatever an item counts for*: a function of an item of which nothing is known. Two lists for which that
  holds have the same items, each as often.
- **What is known then.** The list is the other one with its items at other places, each at one. So everything that does not hang on the order is the same: its count, its sums, `count` with a test, `all`,
  `any`, `contains`, and the same of what `where` or `select` makes of it. In no order that is known: that the first item is still the first is `E0310`. What is known of its order comes
  from other rules (§7.46.16).
- **What is asked of a list is asked of what a call makes of it.** A loop over `marks |> orderBy(...)`, `marks |> where(...)`, `marks |> select(...)` or any call that is given `marks`, itself or through others,
  is asked what is promised about all the `marks`: said of the items walked so far, or of those of a list in between. That is a guess like the others, so it is used where it is proved, only where nothing else that is
  guessed says it, and what is known of how the one list is made of the other says it of all the `marks`. So the highest of a sorted list is the highest of the list, also where a function that is called walks it.
  Which list is made of which is read from the calls, and from what the body has made so far (§7.46.19).
- **Items are the same** when all their fields are, also a `Decimal`'s number of digits. A list inside an item counts as the list it is.
- **Orders of a store** (§7.28.3): a list with the same orders in another order has each once, so a loop over `FileDb.all() |> orderBy(...)` may change and save them. It was `E0303`.

**[Lean: `same_items` (two lists that count for as much whatever each item counts for have the same items in some order), `same_items_placed` (then each item of the one is at a place of its own in the
other) and `same_items_sum` (and what is added up over them is the same). That each script asks these is trusted, as for every proof (§7.19.4).]**

7.46.18 **What plainly has no proof is not looked for (G25, 2026-12-29).** Niklas, 2026-12-29: "it took a really long time to prove some things, also the state check took forever even in this tiny
application". Nothing new is written, and what is accepted and refused is the same. A proof that exists is mostly found in few steps; what took the time was looking, with everything there is to
try, for proofs that do not exist. So the prover first asks the opposite question, whether there is an example, wherever that is cheap to know:

- **What an action needs and does not ask for itself** (§7.13.6) is tried in its own body, in case it follows there, and is asked of the callers where it does not:

  ```entia
  action Questionnaire.cancel() {
      self.status := Canceled
  }
  ```

  needs that `status` is `Open`, and nothing says so. That is seen from `status` alone: some value of it breaks what is asked and keeps all that is known of it, whatever the rest is. A fact is known
  to hold whatever the rest is where it holds with each test in it that reads something else taken for the worst; what a rule reads is what is written in it, as a function gives the same for the same.
  The tests that lead there have to hold for the same values, as everything follows where no run comes. Then no proof is looked for. Where that cannot be seen, it is looked for as before. Of anything else that is asked, the first look, with the constants as any values they may have, is left out
  in the same way.
- **That rules contradict each other** (§7.64) is looked for only where no small example keeps them: one where every list has 1, 0, 2 or 3 items.
  Each of them gets a fiftieth of the budget of steps, a fifth of what one try for the proof gets, and rules that read no list are asked once.
- **What two loops have in common** (§7.46.9) is proved in the order of how much it takes: first all that take few steps, as one may be what another needs.
- **An example of short lists** is asked for with what is said of every item written for each item, as far as that stays short: a model of that is found, or there is none, in few steps. It is
  the one way short lists are looked at, also for what always fails (§7.62) and for the examples of errors.

An example found this way is never a reason to accept anything: it only says that no proof is there to be found. So none of it is trusted, and the one thing it can cost is a proof that rests on
rules of the program that contradict each other, which are errors of their own (§7.64). There is no theorem to state in Lean. The check says `Checking that the rules can be kept` while it does the second of
these, which was part of `Checking the states` (§12.1).

7.46.19 **A list built anew may have only some of the items, and a loop may walk a list in another way (G28, 2026-12-29).** Both were `E0311`:

```entia
function without(marks: List<Int>, gone: Int): List<Int> {
    ensures {
        asOften: (result |> count(lambda mark => mark = 7)) <= (marks |> count(lambda mark => mark = 7))
    }

    var kept: List<Int> := []
    for each position in 0 to count(marks) - 1 {
        let mark := marks |> at(count(marks) - 1 - position)
        if not (mark = gone) {
            kept := putFirst(kept, mark)
        }
    }
    return kept
}
```

- **Some of the items, each once.** Where it is not proved that a list has all the items walked so far (§7.46.17), it is guessed that it has some of them, each at most as often as it came. What is asked for that:
  that it has at most as many items, and that they count for at most as much together *whatever an item counts for*, where no item counts for less than 0. Known then: the list is some items of the other one
  at other places. So it has at most as many, a `count` with a test is at most that of the other list, a sum is too where no item is below 0, what is so of every item of the other is so of each of its
  items, and an item that comes once there comes at most once here. All of this is known only where the loop is reached and where its rounds are places of the other list: of a loop that is in an `if`
  that is not so, or that would have fewer rounds than none, nothing is known by it, nor of what a function says of the items walked so far. Where the rounds are read exactly (§7.46.5), which items they are is known already and nothing of this is guessed.
- **Fewer rounds than items.** A sum of what is never below 0 is at most the sum of the same over more rounds. So the first `many` items, or the last ones, are some of the items of the whole list too.
- **Walked in another way.** A loop reads the items at a place that is worked out from the number of the round and from nothing else that the rounds change: from the end, from another number on, every second
  one, two lists at once, by a place that has a name. The items walked so far are those at the places of the rounds so far. What is asked of all items is said of those, proved from round to round, and says
  it of the whole list where the rounds reach every place: a loop that leaves out the last item, or reads every second one, has not read them all (`E0310`).
- **A place read another way round.** What is said of the item at `count(marks) - 1 - i` for each `i` of a range is said of the item at `p` for each `p` that this goes through, so that it is found where that
  item is read. So in `all`, `any`, a search, and a loop that returns.
- **Which list is made of which** (§7.46.17) is read from all that the body has made so far: from calls, from every value that a `let` or a `var` is given, in whatever `if` or loop, and from the lists that a loop
  walks as it gives a list its items. So a sorted copy written out in the body, `if up { use := marks |> orderBy(...) }`, `use := reversed(use)` and `joined(marks, others) |> orderBy(...)` are walked as
  `marks |> orderBy(...)` is. As it only says what to guess, a wrong one makes nothing hold.
- **A call is known where it was read.** The same call on the same arguments is the same list (§7.43.5) also within an `if` or a round, where the first was read under the same conditions, so what is
  known of the first is known of the second there.

**[Lean: `some_items` (a list that counts for at most as much as another, whatever each item counts for, has some of its items, each at a place of its own), `sumRange_more` (a sum over some of the rounds of
another is at most it, where each of its terms is and the other rounds are not below 0), `every_back` and `every_move` (what is so of
each place read from the end, or from another number on, is so of each of the places). That each script asks these is trusted, as for every proof (§7.19.4).]**

7.46.20 **Counts by key add up, and what a loop gives is known for every item (G30, 2026-12-29).** All of these were `E0311`:

```entia
function counted(words: List<Word>): Int {
    ensures {
        asMany: result = count(words)
    }

    return words |> countBy(lambda word => word.text) |> sum(lambda each => each.count)
}

function noneAbove(classes: List<List<Int>>): Bool {
    ensures {
        so: result
    }

    return classes |> all(lambda marks => marks |> all(lambda mark => mark <= highest(marks)))
}
```

- **A sum in a sum may be added up in the other order.** What each round adds up over a list is, for each item of that list, what the rounds add up for it. Whether it is written with
  `sum`, `count`, or as two loops in each other. Of three or more in each other only the outermost two are looked at that way.
- **Of what several rounds would add, only the first adds something**, where each asks that no round before did the same: that is added once, where one of the rounds does at all. So `countBy`, which counts a key at
  the first item with it, counts each item once, and its counts add up to how many items there are. The prover knows neither `countBy` nor any other name: a loop that does the same is read the same.
  The key may be of any type a value has: for one that may be `none`, two are the same where neither is there, or both are and hold the same; what the first of them says is so of each.
- **What is asked inside a `lambda` is asked of the functions it calls**, as elsewhere (§7.46.16): `highest`, which has a loop and no `ensures`, is asked that no item is above what it gives. That is guessed about its loop,
  used where it is proved, and known then for each item of `classes`, however deep the `all`, `any`, `sum` and `where` are in each other.
  The same in every place that asks: the `invariants` of a value that is made, `requires`, `ensures`, and a test in a round (`if mark > highest(marks)`), where what is asked of one item somewhere in a list is asked of each.
- **One thing or another, by a test that the rounds set.** Where a promise says that it is one of several things, with `or`, `implies` or `not`, and the rounds change a `Bool`, it is guessed which of them it is where that is
  true and where it is false. And a number that changes by a step in every round may do so in all but those that set such a `Bool`, or several. So a list without the first item that is `gone` has as many items, or one less:
  which of them, `found` says; and `count(result) >= count(items) - 2` holds of a list without two. A `Bool` that a written rule of the loop reads is left to that rule.
- **Items put first or last.** What an item of a list made of two others counts for (§7.46.17) is that of the one it comes from, by its place. So a loop may put an item first in one round and last in the next.

**[Lean: `sumRange_swap` (two sums in each other, either way round) and `sumRange_first` (what only the first of the rounds that keep something adds is added once, where one keeps it). That each script asks these is
trusted, as for every proof (§7.19.4).]**

7.46.21 **Loops in loops, and calls in calls (G31, 2026-12-29).** How deep loops are in each other changes what a proof has to say, not how often a body is read:

- **The body of a loop is read once for all it leaves**, whatever number of names changes in it. Before, it was read once more for each, so a loop took as many times longer as names were changed, and a loop
  in it that again: with one name for each loop, twelve in each other did not end. A name that a round gives something that has nothing to do with what was there is not asked what the rounds add to it.
- **What is not known of one name takes nothing from the others.** What the rounds add up to is known for `steps := steps + 1` also where another name in the same loop is given what no sum says.
- **A guess is read without the guesses of what it calls.** What is guessed about a loop (§7.46.16) may call a function with a loop. That loop is read there as it stands, and what was guessed about it is not
  known in the guess. It is known everywhere else. Read there too, each guess would read all of those again, and each of them those of the calls in it.
- **What was asked before and is not proved is not asked again**, where the same body is read for the next guesses.
- **An example is run only so far**: where a run on it (§7.46.15) comes to over 1000 loops that have too many rounds to run them all, it is given up and says nothing.
- The same holds of calls in each other, each given a list of what the one in it gives: `highest([highest([highest([mark])])])`.

What is asked of loops deep in each other may still take a proof more than it may use (`E0311`), as anywhere.

**[Lean: nothing new; the rules a proof uses are those of §7.46.8 to §7.46.20, read fewer times.]**

7.46.22 **The first items of a list, and the rule that is missing (G32, 2026-12-29).** Niklas, 2026-12-28: what a loop keeps may be written by hand "as long as they follow the expression syntax"; "an
ordinary function" for the items so far, called `take` ("yes", 2026-12-29). `take` is in `standard.collections`, written in Entia:

```
function take<Item: Type>(items: List<Item>, many: Int): List<Item>
```

It gives the first `many` items, in the order they have: all of them when there are fewer, none when `many` is 0 or less. So a rule of a loop says of the items so far what is promised of all:

```entia
for each i in 0 to count(marks) - 1 {
    invariants {
        highest: marks |> take(i + 1) |> all(lambda mark => mark <= top)
    }

    if marks |> at(i) > top {
        top := marks |> at(i)
    }
}
```

- The prover does not know its name. It is a loop like any other: a function of the program that does the same is read the same.
- **An `E0311` says what a loop would have to keep**, where one is in the way: at the loop, as another place of the error (§10.1), in ordinary Entia. It is what is asked after the loop, said of the rounds so far, that was guessed
  (§7.46.16) and not proved. What some run shows to be wrong is not said (the runs also try the numbers that the function writes, and those next to them), nor what a loop of `standard` would have to keep. So is it for a promise, for what a call or a value after the
  loop needs, for the invariants of what an action changes or a constructor makes, for a rule of a loop around it, and for a loop in a function that is called. At most two loops are named.

```
scored.function.List.entia:3:9: error[E0311] cannot prove that the promise `limited` of `scored` holds of what the function returns; ...
    scored.function.List.entia:9:14: for that, each round of this loop would have to leave `total <= ((i + 1) * 4)`, with `i` the position of the item, which is not proved; state in its `invariants` what else its rounds keep
```

  Here `invariants { small: step <= 3 and next <= 3 }` in that loop is what is missing, and with it the promise is proved.
- **What is said can be put in the `invariants` of the loop as it is written.** A `lambda` reads what is around it by its name there, and its own name gets a number where it is one already (`marks2`), as does `i`. Where the loop has
  no name for the position, the rule says which it uses, and the loop is then written over the positions. Three things are not said, as Entia has no words for them at that loop: what goes over a list in another way than from its first
  item on (`take` gives only the first ones); what only one caller of a function knows (`many` is 0 there, or `x + 1` for its `x`); and what only a proof has, as an entity halfway through a change.
- **What a round of a loop around adds is guessed as a part of its own.** Where a call gives a number of the items so far, it is guessed for a loop in the round that this number is that of the items before and that of the
  last one together, at every depth: what is walked so far may itself be in a list. So a list that a function of the program builds in loops in loops (`out := putFirst(out, mark)` for each mark of each class) has `classes |> sum(lambda marks => count(marks))` items.

**[Lean: nothing new. `take` is Entia, a guess is proved before it is used, and what an error says is used by no proof.]**

7.46.23 **As many pass as there are: all pass (G36, 2027-01-02).** Step 2 of the plan to close the gap between the language and the prover (Niklas: "Go"). Nothing new is written. All of these were `E0311`:

```entia
function ready(questions: List<Question>): Int {
    requires {
        given: questions |> where(isOpen) |> count() = questions |> count()
    }

    ensures {
        claim: questions |> all(isOpen)
    }

    return 1
}
```

- **The rule.** Where each term of one sum is at most the term of another over the same numbers, the first sum is not only at most the other (§7.46.2): it is so by no less than any one of their terms is. So where the two are as much,
  each term is as much as the other's. It is said, to a proof that reads two such sums or one sum and a number for each round, in place of the fact of §7.46.2, which is its first half.
- **What follows from it.** As many items pass as there are, so all pass; no item passes, so none does (also said of the items that do not: `questions |> where(lambda question => not question.open) |> count() = 0`); as many pass two tests as
  pass the first, so each that passes the first passes the second; items that are worth at most 3 add up to `3 * count(items)`, so each is worth 3 (and the same of `most * count(items)`, whose other way is that items worth at most `most` add up to at most that). `>=` says it as `=` does. The other way is proved too, in a list inside a list as well.
- **Wherever it is known**: in a `requires`, an `if`, an invariant, what an action or a loop leaves (`left = 0`, for a `var` that goes down by 1 for each item that passes), and for each list inside a list, at every depth.
- **What a proof is told of.** Which sums are compared followed from what is to be proved (§7.46.2); what is known of sums is now read the same way: each comparison in it that adds up sums over the same numbers, and a number for each,
  is one sum compared with the sum of 0s. All of them are, however many there are, so that the order of the rules decides nothing (§7.19.9). How often a sum or that number is added may be a name too: `most * count(items)`. What a list that `where` gives has as its count is read as the sum it is also where that list is inside another.
- It is a fact about sums: no function of `standard` is known by name for it, and a loop of the program that counts is read the same.

**Not yet**: a list that `orderBy` gives inside another list (`outer |> all(lambda o => o.items |> orderBy(...) |> count(isOpen) = ...)`): that it has the same items is known only of a list that is not inside another (§7.46.17).

**[Lean: `Entia.Sums.sumRange_le_by`; `Entia.Sums.every_counts` is it for a count.]**

7.46.24 **What the items of a list keep is known of each, whatever it reads (G37, 2027-01-02).** Step 3 of the plan to close the gap between the language and the prover (Niklas: "can that be written as `texts |> select(x => x.key) = option |> select(x => x.key)`?"). Nothing new is written. This invariant was proved of a `QuestionText` by itself, but was not known of one that is read out of a list:

```entia
value QuestionText {
    options: List<QuestionOption>
    texts: List<OptionText>

    invariants {
        sameOptions: texts |> select(lambda text => text.key) = options |> select(lambda option => option.key)
    }
}

function optionOf(texts: List<QuestionText>, position: Int, picked: Int): QuestionOption {
    requires {
        there: position >= 0 and position < count(texts) and picked >= 0 and picked < count((texts |> at(position)).texts)
    }

    return (texts |> at(position)).options |> at(picked)
}
```

- **The rule.** What a type promises holds of every item of a list of that type. Where such a promise calls a function whose result is made in a loop (`select`, `where`, one of the program's own), one that calls itself, or one that promises something of its result (§7.43.4), or needs a name for a value, it is read as a round of a loop over the items is
  (§7.46.6): what the call gives, and each name, is a function of the item's position, and what is known of it, such as the `ensures` of the function where its `requires` holds, is known at every position. Before, the call was there only as "the same function on the same arguments", of which nothing else was known.
- **Everywhere a promise is said of every item**: the invariants of a value, a refinement, a case of a choice, what an option holds and an entity in an aggregate; where an action or a constructor has to keep the invariants of every entity in a list; and
  a value that contains itself (§7.46.14), whose parts are at a position in each of several lists: what is named is then a function of all those positions.
- **So two made lists compared with `=`** say the same of an item as of a value by itself: as many items, and equal ones at each position, for any function that makes them and at every depth of lists in lists.
- **Only where it is needed.** A body is first read with such calls as the same function on the same arguments. What is not soon proved so is read again with what they give, then once more without it and with all the time a proof may take, and at last with guesses (§7.46.16), without it and with it.
  So what was proved without is still proved: what calls give can be much to read (that each key of a list comes once, said with `countBy`), and a proof that needs none of it may be lost among it. What was proved in one reading is not asked again in the next.

Unique keys said by position of a list inside another list: §7.46.26. A lambda that needs what is known around it: §7.46.25.

**[Lean: `Entia.Sums.every_item_named`, for one position or several; `Entia.Sums.made_equal` is what two equal made lists say.]**

7.46.25 **A lambda knows what is known where it is written (G38, 2027-01-02).** Step 4 of the plan to close the gap between the language and the prover. Nothing new is written. These were called false (`E0310`), since the expression of a lambda was proved for anything of its types:

```entia
function firstOpen(boxes: List<Box>): List<Item> {
    requires {
        some: boxes |> all(lambda box => box.items |> any(lambda item => item.open))
    }

    return boxes |> select(lambda box => box.items |> first(lambda item => item.open))
}

function firsts(rows: List<List<Int>>): List<Int> {
    return rows |> where(lambda row => count(row) > 0) |> select(lambda row => row |> at(0))
}
```

- **The rule.** What the expression of a lambda needs (the `requires` of what it calls, the invariants of what it builds, a position that is in a list) has to hold where the lambda is called, with what it is called with and with all that is known where it is written: what the body knows there from its `requires`, an `if`, a `let`, a loop,
  the left side of an `and`, `or` or `implies`, a check, and the invariants of what it reads. It holds the same for a function that is given by its name.
- **Everywhere a lambda can be written**: in functions, commands, actions, constructors, deletions, constants, and in the rules of a `requires`, an `ensures`, a loop, a value, an entity and an aggregate; in a lambda in a lambda, at any depth. A rule still knows nothing of the rules beside it (§7.19.9), in a lambda neither.
- **What it is called with** is read where the function that it is given to calls it: `select` with each item of the list, `twice` with `n` and with what that gives, one that calls it in an `if` only where the test holds, and one that gives it on to another where that one calls it. So that the item is one of the list's is not something the build knows
  of `select`, `where` or `first` by their names: it is the same for a function of the program. A rule of that function that calls the lambda, in its `requires`, its `ensures` or a loop, calls it as its body does: a promise of what the lambda calls is known only where it may be called. Where such a function builds a list of the items in its rounds and calls the lambda with those, they are items of the first list still (§7.46.16), as `orderBy` does.
- **A function that calls itself** and is given the lambda each time may call it with anything of its types: what it knows of what is around the lambda it still has. That is not followed further, so what is not proved so is `E0311`.
- **A lambda that is kept** (§7.50) is called later, by what is not known, with anything of its types. It has to be right for that, with what is known where it is written of what it reads: those are values, which do not change, so it is so whenever it is called. What a variable holds is what it held when the lambda was written. What it may be called with is known only of those calls: where no value is of its types, there are none, and nothing else follows from it.
  A lambda that is given to a function that keeps it has to be right for both.
- **First for anything.** A lambda is first proved for anything of its types, as before. What is proved so in few steps is not asked again where it is written, and only what is not is asked there. Only where that fails too is a longer proof for anything looked for. A lambda that nothing calls needs nothing.
- **The error** is at the place in the lambda, as before. Its example says what the lambda is called with and then what the function around it is given: `does not hold here when count(box.items) = 0, count(boxes) = 1`. Where the function is given by its name, the error is at that name, and the example says what its parameters are.
- **A constant** is proved for this as it is written, though it is worked out (§7.42.6): the run that works it out does not check the `requires` of what a lambda in it calls.
- **The run form** says of each use of a function which functions it was given, and where a name stands for one (§7.39.5); only the proofs read it.

**Not yet**, and `E0311`: a lambda that is called with what the rounds of a loop add up, where what it needs of that follows only from a rule about the items that the function around it has (`sumsSoFar(ns, lambda sum => rest(sum))` with every item above 5): the loop has no rule that says it, and the function with the loop cannot know it. And the lambda of a function that calls itself, where it is right only for what it is called with (`walk(ns, 0, lambda n => rest(n))` with every item above 5).

How what a function calls a lambda with is known once a call is proved only from promises is open (PLAN.md, step 7): today it is read from the body.

7.46.26 **At most one, and each one once, however it is said (G39, 2027-01-02).** Step 5 of the plan to close the gap between the language and the prover. Nothing new is written. That the keys of a list are unique was known where it was said with `areUnique`, and called unproved (`E0311`) where it was said another way that means the same, or was asked of a list inside another list:

```entia
function keysOnce(questions: List<Question>): Bool {
    for each i in 1 to count(questions) - 1 {
        for each j in 0 to i - 1 {
            if (questions |> at(i)).key = (questions |> at(j)).key {
                return false
            }
        }
    }
    return true
}

function save(forms: List<Form>): Int {
    requires {
        once: forms |> all(lambda form => form.questions |> areUnique(lambda question => question.key))
    }

    ensures {
        sameSaid: forms |> all(lambda form => keysOnce(form.questions))
    }

    return count(forms)
}
```

Each of these is now proved from each of the others, for any list and any key, at any depth of lists in lists, in a rule, a function, an action and what a value promises: `areUnique`, a count written out in `all`, `countBy`, two positions that differ and have different keys, two loops inside each other, and one loop that keeps a list of what it has `seen`, which returns or keeps its answer in a `var`. None of them is known by its name. There are two rules, and unique keys is one case of each.

- **The rounds of a count.** A count is at least 1 exactly where a first round counts: one before which the count is 0. It is at least 2 exactly where a second one does: one after the first, before which the count is 1. And what is counted before a round is at most what is counted in all. So "the count is at most 1" and "no two different rounds count" say the same. "The key comes once" is that for the count of the items with that key, and "at most one is open" for the count of the open items.
  The first two are named (`one`, `other`) as functions of what the count is told, such as the key, and not of the position that asks: then the second of two items with the same key names the same two, and the solver comes to an end. Before, it was stated only for one position around the count, and only for those that the goal names (§7.46.8, §7.46.9); now for any number of them, and in what is known as well.
- **What a round reads of the rounds before it.** A round of a loop may read what the rounds before it left in a `var`, in a test, a check, a `return`, or what it puts in another `var`. Where it is known what the whole loop leaves there, it is known what the rounds before this one left: what the same loop leaves that ends at the round before. So a loop that appends each key to `seen`, and returns `false` when `seen` has the key already, is read exactly, and so is one that counts as it goes and returns once the count is above 1.
  A `var` that is known only so may in turn be read by another, as far as it goes. Before, such a loop needed `invariants`.
- **In what order.** What is proved quickly without the rounds of a count is, as before; then the proof is tried with them and a twentieth of the budget, and later with all of it. An example that breaks a rule is looked for without them as well, as they follow from the rest.

A loop that says it in a way that neither rule reads needs its `invariants`, as before.

**Not proved**, and `E0311`: a key that is a list or has one in it, for most of these forms; that two such keys are equal is something to prove of every item in them.

**[Lean: `Entia.Sums.two_rounds`: the two rounds exist, for every value of what the count is told; `Entia.Sums.steps_two_points`: two rounds that count give at least 2; `Entia.Sums.steps_within`: what is counted before a round is at most the whole. That a loop that ends at an earlier round leaves what its rounds up to there do, and so what the loop returns: `Entia.Rounds.returns_known`.]**

**[Lean: `Entia.Given.runs_iff_called`: a body ends well exactly where the function it is given does for everything the body calls it with; `Entia.Given.runs_of_any` for one that is kept.]**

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

7.47.1 **A run that gets there.** For the example of a change action, and for an invariant on states
(§7.8), the proofs look for a run: a constructor, then at most three change actions,
then the action, each with arguments of its parameter types that keep
its `requires`, every invariant holding after each call until the last
one breaks the invariant of the example. Shortest first, every run of
one length is looked at in one formula that picks the constructor and
the action at each place, so a run of up to five calls is found when
there is one; numbers are first looked for from 0 to 100, so that what is shown
reads well. A formula over 4,000,000 bytes, as of many actions that each call others, is not
asked, nor any longer run: the search is then not complete (§7.47.3), and the build does not wait
for an answer the solver has no budget for. An entity given to a call is one a constructor of
its entity makes: in the states that constructor starts in, with fields
set as its parameters set them (one parameter that sets two fields makes
them equal) and that keep its `requires`. Where that constructor is given an
entity of the same kind (`Line.copy(line: Line)`), at any depth, the inner
one is made by a constructor that is not. A call in which a value is not
known exactly is not picked, so that every run shown is one: what the
steps do not follow (§7.44.5), an entity no constructor makes, entities
inside a value given to the call (their
constructor's call is not written out). A list of entities given to a constructor is
looked at with no entity in it, then one, then two, each made by a call of its own; so are the lists of
those. Then, and where a constructor was
left out of making an inner entity, the runs looked at are only some of them
(§7.47.3). A text is one the run makes up; where the proofs read what is in it (its `length`, an
order, a type with rules like `TrimmedNotEmptyString`), it is one the program writes, or one of a few others of
the lengths its rules name up to 200, some with spaces around them, so that it is what the run says it is (`states/broken-with-ruled-text`).
A `Date` is one of a few days, or one the program writes, or one up to 6 days before or after it, an `Instant` also up to
6 seconds (one day or second when the program writes more than 10; `states/broken-with-chosen-texts`). A run that needs any other text is not shown, nor one that is given a function whose answer the proofs read. The example of a run shows
every field (but the identity, which the constructor's call shows) and
every state of the aggregate it gets to, and the action's arguments. The run is `E0310`; its message shows the
example of §7.44.4 and the calls as a command writes them, so that they
can be pasted into one:

```
error[E0310] the invariant `closedIsEmpty` of `Account` does not hold after `Account.close` when key = "text 0", balance = 1, pending = 0, status is Frozen; this run gets there: `let account := Account.open("text 0", 1, 0)`, `account.freeze()`, `account.close()`
```

A text the run makes up is `"text N"`, a `Date` one like `"2026-01-01"`, a value with fields its literal,
over several lines, and a value of a choice that of its case (`states/broken-with-values`); an entity is made by a call of
its constructor in a `let` of its own just before the call it is given
to (`let orderLine1 := OrderLine.create("text 0", 1, 0)`, then
`order.addLine(orderLine1)` or `Order.create("text 0", [orderLine1])`), a call of the run as well (§7.16.2). Of
a declaration without a constructor, which no command can make, an invariant on states is
still shown broken from its start states, without a `let` for it. A list of values that a run needs items in is the one argument
that is not written out: it is its parameter's name, and how many items it has follows the call (`with
count(tags) = 2`), so such a call cannot be pasted as it is. In `--format json` the run is `calls`, a list
of `{ "action", "arguments", "text" }` (§10.1). A run on which the state checker found an invariant
broken (§7.8) is tried in the same formula, with its calls in place of the choice, so one of any
length is shown. **[Lean: the run is found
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
- a test of states, `dimension is State` with one or more states (2026-12-25);
- `field is none` or `field is not none` for an option field (V4b);
- a term the aggregate's invariants write over its fields that reads a
  list or calls a function, and the count of each list field (V4b): an
  `Int` one (`count(lines)`, `lines |> sum(lambda line => line.price)`)
  compared with such a number or with an `Int` field, a `Bool` one
  (`lines |> all(lambda line => line.price > 0)`) or `not` it;
- the same of every entity of an owned list, at any depth, written with
  `all` (`lines |> all(lambda line => line.status is Open)`), alone, after
  `dimension is State implies` of the aggregate, or inside the lambda after
  one of the entity (2026-12-25); where no state is left for such an entity, there is
  none, and it is written as a count (`count(lines) = 0`);
- what the solver found when it shows that no run of any length gets to
  the example (§7.47.4), where Entia can write it.

They are named so that they can be written as they are: the parameter of a lambda is the
name of the entity (`line` for `Line`), with a number where that is a word of
the language or a part of what has the list.

The search takes a fixed number of steps of the solver for each constructor or action,
the same on every machine; where it ends before it finds them, none is named
(`invariants/missing-rule-search-ends`). They keep every one of those that
every constructor makes true and every change action keeps when all of
them and the aggregate's invariants hold before it (the largest such
set: what a step can make false is dropped until nothing is). When the
action is proved with them, the ones its proof needs, and those their
own proofs need, are named in an `E0311` (one invariant where one does it, and
else none that can be left out; what the solver found only where the simple forms do not
do; `a = b` in place of `a >= b` or `a <= b` when both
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
list, at any depth (§7.45.3), is shown with a run as §7.47.1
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

Without a run the invariants that rule the example out are looked for as
§7.47.2 says, and named the same way (2026-12-25). Without those the message
is as §7.47.3 says, about the entity. Not
yet: runs longer than five calls to an entity that breaks a rule on data.

7.48 **Proofs re-checked by Lean (V5, 2026-12-13).** Niklas, 2026-12-13:
"lets do that too". Every proof of §7.19 and §7.43 to §7.46 is the
solver's answer that a formula has no counterexample, and that answer is
trusted (§7.19.4). With `--certify` it is not: Lean proves each formula
again, and Lean's kernel checks the proof. A mistake in the solver can
then not let a program through. Nothing a program says changes, and
without `--certify` nothing changes either; it is meant for release
builds, where the extra time matters less.

**On hold since 2026-12-27 (Niklas), until the incremental build**
(PLAN.md). `--certify` stays as this section says, and never accepts what
it did not re-check. But the project's checks no longer run it over the
suite, so it may refuse (`E0314`) or take long on a correct program,
most likely one that uses what was added since.

7.48.1 **What `--certify` does.** `entia check --certify` and `entia build
--certify` check the program as without it; when it has no errors, every
obligation the solver proved is stated as a Lean theorem: for all values
of the formula's constants and functions, its assertions together give
`False`. Lean proves each with its own decision procedures (`grind`),
helped by facts that it proves itself in the same file: each closed
`exists` of the formula is given a name, each product of two terms its
signs, and an `exists` over a few whole numbers written in the formula
its cases. Another try states only the assertions the solver needed (an
unsat core of the formula, made small): what follows from some of the
assertions follows from all of them, so which ones are left out is not
trusted (2026-12-26; before, all were stated and the rest cleared, and Lean
took minutes to read what it proves in a second). It has Lean's matching of
`forall`s a few steps deeper, and is the first try for a formula of 8,000
bytes or more. After it come three that read the kept `forall`s at places of
their own: at the position the goal is about and those after it, as an item
removed from a list moves the rest up; and at the places a `forall` compares
its position with, as those of the items appended. The last also reads them
next to the positions that an `exists` of the kept assertions gives. Such a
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
about them is needed. `scripts/check.sh certify` checks that every proof the
suite's accepted programs have is re-checked, and that every constant
of theirs whose run checks its rules is run again by Lean; it is run
by hand while `--certify` is on hold.]**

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

A formula about a list inside a list (§7.43.5) starts with the solver's
unsat core too (2026-12-24), then with §7.48.8, then with every way in
order. So does one about the rounds of a loop that may return (§7.43.5):
its core, then the core with each rule for every round read at the first
and at the last round the rule's own conditions allow, since a rule such as
"`n > 0` in every round that ran" names no round for Lean to read it at.
The core is made small by leaving out one assertion at a time: which ones the
solver keeps hangs on names, and one too many can keep Lean from a proof.

7.48.8 **A rule of a list in a list, where it would not hold
(2026-12-24).** "Every parcel of every line is above 0" after a change
follows from the same before it. Lean's `grind` reads the rule before at
the line that is asked about, but not at the parcel: nothing in the
formula names that parcel yet. So one more try gives the places at which
the asked rule would not hold names of their own, and reads every other
rule of the formula at them, to any depth of lists in lists. Each such
step is proved in the file, so none is trusted.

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
is declared once and is not a name that its file sees (`E0200`, §7.22.2). The
limits are `Type` and `Value`, which allow the same types here (§7.49.3) and
differ in what the rules may do (§7.49.2). A value holds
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
without types, or with another number of them, is `E0209`. A type given is
within the limit, as in a call (§7.22.4): `E0226` otherwise, at the type. So
a type parameter limited to `Type` of a generic function is `E0226` for one
limited to `Value`. Whatever the limit, a value holds only values:
`Box<Order>` is `E0226`, at `Order`, and so is `Box { item := order }`, at `Box`. A
function over an aggregate, `Box<function(Order): Int>`, is a value, and so is
`Reader<Order>` for `value Reader<Item: Type> { read: function(Item): Int }`: a value
holds what a type parameter stands for where that stands in a field on its own, in a
list or an option, or for one that another value holds, and not where it is only
what a function takes or gives or what an `Identity` is of. In the header of a
generic function `Box<Item>` may be written with `Item: Type`; the type parameter
then stands for values only (§7.22.4), and only there: a body that makes a
`Box` of an `Item` that no `Box<Item>` in its header names needs the limit
`Value` (`E0226`).
The import names the value as declared: `value Counted` (§1.5).

7.49.4 **Making one.** `Counted { key := "a"  count := 1 }` is a
`Counted<String>`: the field values say what each type parameter stands
for, by the same rule as the arguments of a generic function do (§7.22.4):
`Pair { first := Cash, second := payment }` is a `Pair<Payment>`. Two field
values that give a type parameter two types, neither of which both can be read
as, are `E0226`, at the one that is not of the first; when nothing says what a type parameter stands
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
value of the run form. It is also
there with `String` for each of them, used or not, as a function is (§7.22.6): its
rules are proved for every type. The code generator, the proofs
and the reference executor see only those values. **[Lean: nothing new
reaches the run form]** A program that makes more than 1000 values this way, or one for a
type with more than 32 types inside one another, is `E0900`, construct
`more than 1000 uses of a generic value`, at the value with type
parameters that would make another.

7.49.7 **Values that contain themselves.** §5.3 holds for values with
type parameters: one of which none can be made, whatever the types
(`value Wrap<Item: Type> { inner: Wrap<Item> }`), is
`E0208` at its name; and so is one that contains itself through a
value made for it (`value Tree { box: Box<Tree> }` with `value
Box<Item: Type> { item: Item }`), where that has no end either. `value Tree<Item: Type> { item: Item, left:
Option<Tree<Item>> }` has one. A value that holds itself with other
types than its own type parameters, in their order, would make ever
bigger types of itself (`value Grow<Item: Type> { inner:
Option<Grow<List<Item>>> }`): `E0900`, construct `value that holds
itself with other types`, at that use of its name, and nothing is made
from it.

7.50 **Functions are values (decided 2026-12-19, L7; everywhere 2026-12-25,
G4).** Niklas, 2026-12-19 (the questionnaire app): scoring is always a function
kept in the definition, and the rule for when a question is asked is a
lambda on the question. Niklas, 2026-12-23: any expression is written wherever a
value is expected, and any type wherever a type is. So a function is a value: it
is kept in a field, a `let`, a `var`, a list or an option, given to a function,
an action, a constructor or a command, given back, and called where it
stands. The rest of this section is Claude's choices (mechanics):
nothing new for the code generator or Lean, and no intrinsic.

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

/// compose.function.function.function.entia
function compose<From: Type, Middle: Type, To: Type>(first: function(From): Middle, second: function(Middle): To): function(From): To {
    return lambda item => second(first(item))
}

/// in any body
let steps := [double, lambda n => n + 1]
let both := compose(double, lambda n: Int => "{n} points")
return both((steps |> at(1))(10))
```

7.50.1 **The type.** `function(Types): Type` (§7.39.1) is written wherever a
type is. Two function types are the same when their parameters and results are. A
value of one fits where another is expected that is for narrower parameters or gives a
wider result (§7.63.2), as the name of a function does (§7.39.3).

7.50.2 **What is given.** Where a value of a function type is expected (an
argument, a field, a `let` with that type, an item of a list, a result, ...), one
of these is given:

- a lambda (§7.39.2); it reads the parameters and lets around it, also those
  that are functions, **as they are when the value is made**. A function that may
  give an aggregate holds it as a value does, and is out of date with it
  (`E0303`, §7.28.2); one that gives a number of it is not;
- the name of a function (§7.39.3);
- any expression whose type is that function type: a parameter, a `let`, a
  field, a call, an item of a list.

Anything else is `E0226` at it. Where nothing asks for a type, a lambda and a
name say it themselves (§7.39.2, §7.39.3), and a list is of the type its first
item that says one has: `[double, lambda n => n + 1]`.

7.50.3 **Calling it.** What gives a function is called where it stands, with
its arguments between `(` and `)`: a name, `next(3)`; a constant, `Int.small(3)`; a field,
`rule.score(3)`; a call, `pick(true)(3)`; anything between parentheses,
`(steps |> at(1))(3)`. The call is an expression of the function type's
result. It has as many arguments as the type has parameters
(`E0230`, at the `)`), each of its parameter's type (§7.17.5). What is
of another type before `(` is `E0226`, at it, also an `Option` that may be
`none`: ask that first (§7.61). In a value's own
`invariants`, where its fields are named alone (§7.19.1), the call is
written `field(arguments)`. A chain gives its left side to such a call as to any
other (§7.38): `value |> next()`, `value |> rule.score()`,
`value |> (steps |> at(1))()`.

7.50.4 **Inside the program.** Every function a value keeps is one written in
the program: data from outside holds none. So what keeps a function
somewhere in it (in a field, the items of a list, a case of a choice, a state) is
not a field of an aggregate or an entity, nor of a state one is in (`E0900`,
construct `value keeping a function as ...`, at the type), a command
that takes one runs only when another command calls it (§7.52.1), a command does not fail with it, and it is not written in a text
(`E0226`). Such a value is compared as §7.50.8 says, and so stands for a type
parameter limited to `Value` (`contains`, `Counted<...>`; §7.22.3, §7.49).

7.50.5 **In the run form.** There are no functions as values (§7.39.5).
Each function type that a value is of, as the checker has it (with its
refinements), is a **choice** of the run form (§7.29.8), named by the
type as written (`function(List<QuestionAnswer>): Bool`), listed after
the program's own choices. Each function kept as a value of it somewhere
in the program (a lambda of the run form, a function of the program, or
what a use of a generic function was given, §7.39.5) is one **case** of
it, in the order the checker meets them: a value of the run form, named
as that function is (`Step.twice.lambda1`, `double`), listed after the
shapes, whose fields are what the function reads of where it was
written (its captures, §7.39.5, by name and type). A place given a
function holds that case with the values its captures had (`Case
(choice, case, Record (...))`); one given a value of the type holds what
that one is. For each such type the run form has one function, named
by the type, whose parameters are the type's parameters (`argument1`,
...) and then the value of the choice (`function`); its body is a `when`
(§7.29.5) with one block per case, which returns the call of that case's
function with the arguments and then the captures read from the case. A function that was a value of another
type first is a case of its own, which holds the value of that type (§7.63.5).
`value(args)` is a call of that function with the arguments and
then the value; a value given where a parameter takes a function
gives that function, with the value as what its calls get after
their own arguments (§7.39.5). A type that no function is ever kept in
has no cases, so no value of it is ever made: its function's `when` has
no blocks, which the code generator compiles as a trap and the proofs
read as some value of the result. The code generator, the proofs
and the reference executor see only choices, values and calls. `entia
run` writes a kept function as the choice it is:
`{"above.lambda2":{"limit":3}}`. **[Lean: nothing new reaches the run form]**

7.50.6 **Proofs and ending.** The proofs read a call of a value as the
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
function, for every value of its names, with what is known of what it reads
where it is written, which stays so (§7.46.25). A
rule that needs more of an unknown kept function is `E0311`. Evaluation
still always ends (§7.17.6): a cycle of calls through the function of a
kept type (a kept function that may call, through others, a function
of its own type that is given to it or read from a value, as `lambda other => other.go(other)` in
a field `go: function(Loop): Int` does) is `E0248`, at the function or
constant the kept function is written in.

7.50.7 **Not yet.** A function in what is stored: a field of an aggregate or
an entity (§7.50.4).

7.50.8 **Comparing kept functions (decided 2026-12-21, L9).** Niklas,
2026-12-21 (the questionnaire app, where the texts of a questionnaire
should name the definition they belong to, `texts.definition =
definition`, not its name as a string): two kept functions are equal
when they are **the same written function**. It is never "the same
results for every input", which cannot be checked: `sumOfValues =
total` is false even where both bodies are the same, and a lambda
written out twice is two functions. The rest is Claude's choices
(mechanics); nothing new for the code generator or Lean, and no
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
  (§7.50.2) was equal then, a `Decimal` by its digits: `lambda n => "{n} of {limit}"` with the
  `limit` `12.50` is not the one with `12.5`, as it gives another text (§7.30.5). `lambda answer => answer > limit` made by
  `above(3)` and by `above(5)` is one written lambda that keeps
  different limits, so they are not equal: they may give different
  results. Made by `above(3)` twice, they are equal. A lambda written
  in a generic function (§7.22) is one function for each type its
  type parameters stand for, as the run form has it (§7.39.5): with
  `box<Item: Value>(x: Item)` keeping `lambda answer => answer`,
  `box(1) = box(2)` is true and `box(1) = box("a")` is false. A field given
  another field (`askedWhen := other.askedWhen`) keeps the same
  function as that field.
- Functions are compared themselves too, wherever values of one type are
  (§7.17.5): `rule.score = other.score`, `change = known`, `[f] = [double]`,
  `maybe = f` with an `Option`, `step = double` with a choice that has the
  function type as a case. A side may be the name of a function (§7.39.3),
  which is read for the type of the other: `rule.score = double`. A lambda written as a
  side is `E0226`, at the lambda ("a lambda written here is a function of its
  own, so it is never equal to another").
- **In the run form** a kept function is a case of a choice with the
  values its function read (§7.50.5), so `=` there is the `=` of
  choices: the same case, and equal values, where a `Decimal` at any depth is equal to one with the same
  digits only (`Value.eqBy` in `proofs/Entia/Core/Value.lean`).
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
  with lists, kept functions or not. Two lists are equal where they have as
  many items and the items at each position are equal (§7.46.14), so equal
  values give their kept functions the same arguments, but for lists with `Decimal`s in them, which are
  equal by their numbers and the same only with the same digits, §7.30.5.
  A list whose items hold lists of its own type (a tree) is the one that is not read so: it is
  equal to itself, equal ones have as many items, two of no items are equal, and one of
  known items is equal to another or not as a function of their counts,
  items and which list the other is. A run found through that last
  comparison, or through `=` on unknown kept functions, is shown as
  `E0310` only where it is one (§7.46.15): each kept function in it is one that the
  program has. So a test read twice (`where` keeps the items its test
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
them, until a `return` or a `fail` (§7.60.2) ends the command, or a call in
it fails (`EndOfInput` when an ask finds no line, §7.26.5). Nothing else ends the rounds, so a
`repeat` is a statement that returns (§7.17.2): a statement after it in its
block is `E0100`, at that statement ("nothing can follow a `repeat`: only a
`return` or a `fail` ends its rounds"). The formatter lays it out as it lays out `for
each`.

7.51.2 **Every round waits.** A command that has a `repeat` is no longer
proved to end: it ends when a person (or later another outside source) gives
an answer that leads to a `return`. So that the only thing it can wait for is
the outside, **every path through the block** must call an `immediate`
operation that gives a value (§7.32.1; today `Console.ask`), or end the
command, before the block ends. Precisely, a block waits when one of its
statements waits, and a statement waits when it is

- one in whose expression an operation is called whose word is `immediate`
  and that has a result type, wherever that call is always done
  (§7.26.4: not on the right of an `and`);
- a call of a command (§7.52.3) that always waits before it ends: every
  run through its body, to its end or to a `return`, passes a statement
  that waits in this sense first; its own `return` does not count, since
  it ends only the called command (a command whose body is a `repeat` that
  asks before each `return` qualifies, one that may return before it asks
  does not; commands that call each other in a circle are `E0248`, so this
  is well defined);
- `return`, `fail`, or another `repeat`;
- a call after `try` (§7.60.4), followed by what waits in the `when` over
  it: the block for what the call gives has waited when the call waits,
  and the block of a failure only when the call cannot fail with it
  before it waits. A failed `Console.ask` has not waited: with no line
  left it fails at once, every time, so a round that goes on after
  `EndOfInput` is `E0312`;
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

7.52.1 **Parameters of a called command.** A command may take a parameter of
any type, as a function may (§7.26.4): an aggregate, an `Unidentified<...>`, an
entity and a function among them. A
command that changes, stores or deletes the aggregate it is given does so for
its caller: what the caller holds by any name is then as after that change
(`E0303`, `E0244`, `E0289`, §7.28.2), and what the command gives back is the
one to go on with (`let confirmed := confirm(order)`). Given to two parameters
of which one is changed so, it is `E0303`, and so it is where two that may be the same are given (§7.28.2). Whether the command deletes with the
store or without it must fit what the caller gives (`E0299`, at the argument).
What a command does with its parameters is worked out from its body; nothing is
written for it. No store changes without the command that changes it naming it: one that only calls
an action on the order it is given has no store in its `uses` block and changes none, and
its caller goes on with the order it gives back and saves it (`let confirmed :=
confirm(order)`, `FileDb.save(confirmed)`); one that saves the order itself has the store in its `uses` block
(§7.26.3). A command
with a parameter of a type that is not typed in one word (§7.26.4) is not run
from outside, whether some command calls it or not: the compiled module does
not export it, the list of what can be run leaves it out, and `entia run` of it is a usage error
(exit 2, "`askOption` takes `question: Question`, which cannot be typed after
`entia run`", with the types that can). A command whose parameters can all be
typed runs from outside, and may be called too.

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

7.52.3 **Calling a command.** A call of a command that gives a value is an
expression of that type, like a call of an operation, and is done in the
same order (§7.26.4): `greet(askName())`, `return 2 * askNumber()`, `if
confirm("Sure?") { ... }`. One that gives no value is a statement of its own
(`greet("Ann")`). Its arguments are checked as a function's (count
`E0230`, types `E0226`). The call of a command that gives no value where a
value is needed is `E0226` ("the command `greet` gives no value; call it as a
statement of its own"), and calling a command that gives a value as a
statement of its own is `E0226` too, at the call ("the command `ask` gives
a value; name it: `let x := ask(...)`"): the value is never dropped. In a
function or an operator, and in what is only computed in a command (a
`lambda`, §7.26.4), it is `E0277` ("functions are pure: call it from a
command"). A command without a `uses` block calls no command.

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
read from outside has no `unreadable`. The Lean executor runs it as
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
a type whose values are one plain word (§7.30.2: `Int`, `Decimal`, `String`, `Bool`, `Date` or
`Instant`; only `Int` and `String` before 2026-12-27, G15), or a refinement of one, at any
depth (`DefinitionKey refines String`). A base that is no value (a `List`, an identity and the others of §7.23.1) is `E0260
invalid-refinement`, as for a refinement; any other value (a value with fields, a choice, a combination)
is reserved (`E0900`, construct `enumeration of T`, at the base). An
unknown base is `E0201`.

The body holds the **cases**, one per line, in the order they are written:
`name := literal`, a `lowerName` and a literal of the base's built-in type
(a text for `String`, `Date` and `Instant`, a number for `Int` and `Decimal`, `-` before a number
included, `true` or `false` for `Bool`), as a constant of the type is written.
Any other member (a field, `invariants`) is `E0100`. It is `E0297
invalid-enumeration`:

- an enumeration without cases (at its name);
- two cases with the same value (at the second value, naming the first
  case): `=` is true of them (§12.3.1), as of `0.5` and `0.50`.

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
the proofs, the run form or Lean is new:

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
  `AuditOption.never` as `"never"`; a `Decimal` that is the case `low := 0.50` keeps the digits it
  was written with, so a text may show it as `0.5` (§7.30.5);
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

7.53.5 **`when` and `is` on an enumeration.** An enumeration is asked which of
its cases it is as a choice is (§7.61). A case is named the way it is
written everywhere else, `is AuditOption.never` (decided by Niklas,
2026-12-21, over the short `is never`; `E0283` for an `is` without the
enumeration's name, whose message names the cases). In a block, and after
`is`, the place keeps the enumeration's type.

The checker writes the `when` as `if`s that compare the value with the
cases' values in the order the blocks are written, the last block as the
`else`: `if answer = "never" { ... } else if answer = "monthly" { ... }
else { ... }`. The last block runs when the value is none of the other
cases, which for a valid value (its rule `isCase`, §7.53.2) is exactly when
it is the last case; the proofs know that rule (§7.23.5), so they read the
same. Nothing new reaches the run form or Lean. **[Lean: the `if`
chain is Core; `Entia.Core.Enumeration.when_picks_case` proves that, for
distinct case values (a `Decimal` by its number) and a value among them, the chain runs the block of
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
values are not one plain word; rules of an enumeration's own beyond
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

7.54.2 **Making an entity.** `Entity.name(args)` calls the constructor `name`
of the entity, in any expression (§7.25.4): `Entity`
must be an entity of the program and `name` one of its constructors
(`E0228`, with a `fix`; a deletion is `E0243`). The arguments are
expressions, checked against the parameters as for a function call
(§7.17.5, `E0230`, `E0226`, refinement obligations of §7.23.3). Its
type is the entity.

7.54.3 **Using it.** An expression whose type is an entity, or a list of
entities, is given as an argument for a parameter of its type (of a
constructor or an action of an aggregate, or of another entity's
constructor), held in a `let` or a `var` of its type (`var lines:
List<OrderLine> := [first]`, `lines := lines |> append(line)`), and its
fields are read (`x.field`; a dimension is not a field, `E0224`). It is
not a value: `=` and `/=` on it are `E0226` ("an entity is not compared,
compare its identity or fields"), and so is text made from it.

7.54.4 **Running** (§12.3). The constructor runs as an aggregate's does
(§7.25.1): the values are worked out in order, an `Overflow` there ending
the command; then the entity is made, each dimension in the start state
the constructor names. Its rules are proved at the call, and so is, when
what a constructor makes holds entities (an entity's owned lists, or an
aggregate's, so an aggregate's constructor too), that they each have an
identity of their own for each entity type at every depth (§7.15.1). The
same entity given twice is two entities with one identity.

7.54.5 **Proofs.** Every constructor of an entity with invariants that
read data has its step (§7.45.3), now with its `let`s and values worked
out as an aggregate constructor's step (§7.44.3): the rules are known and
the invariants must hold of the entity it makes (`E0310` with the
arguments as the example, `E0311`). In the command, the entity a `let`
holds has the fields its constructor set from the arguments and the start
states it names (§7.16.4). The audit checks the entity it made as it
checks an aggregate (§12.7).

7.54.6 **Every command** makes its entities this way (§7.16). The older
commands of literals made them when they were checked and could not use a
constructor that works values out (`E0900`); that kind is gone.

7.54.7 **Run form** (§11.1). The constructors of an entity are functions, as
those of an aggregate are (§7.25.4).

7.54.8 **Not yet.** A copy of every entity of a list,
`lines |> select(lambda line => OrderLine.create(line.lineId, line.quantity))`,
is made, but the prover does not see that its identities differ as those of
`lines` do: put in an aggregate it is `E0311` (PLAN.md).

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
(2026-12-23, §7.58.1; `E0232` before). A field of a value stays `E0232`. The
file is named by the types as for any function:
`lineTotal.function.OrderLine.entia`.

7.55.2 **Where it is called.** Wherever an expression has an entity to give
it: in a lambda over an owned list in an invariant (§7.45.8); in an action,
on an entity it is given, both in its `requires` (`big: lineTotal(line) >=
7`, proved at the call) and in
the values it works out (`self.last := lineTotal(line)`, §7.12.11); and in a
command on an entity it made (§7.54) or a list read from an
aggregate (`orderTotal(order.lines)`).

7.55.3 **Proofs.** The entity a function is given keeps its type's
invariants, as every entity of an owned list does (§7.45.8); nothing else
is known of it. So `lineTotal(line) >= 2` is proved from `quantity >= 1`
and `price >= quantity`, and is `E0310` without the first.

7.56 **Conditions on data inside `for each` (2026-12-22, X1b).** Inside
`for each`, an `if` may test data (§7.14.6): its condition is an
expression of `Bool` (`E0226`) that reads what a value of the loop reads
(§7.12.13), the loop's entity included. Under it go values
(`line.field := expression`, `line.field := parameter`), states of the
loop's entity (`slot.status := Empty`) and edits of its list fields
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

    for each slot in self.slots {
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
    for each slot in self.slots {
        if slot.count = 0 and slot.status is Open {
            slot.status := Empty
        }
    }
}
```

7.56.1 **Meaning.** As §7.12.13 says for tests of states: the condition
and the values are read on the entity as it is on that line, one round per
entity in list order, and a round sees what the rounds before it changed
(§7.14.4). A condition is worked out for an entity only when the
conditions on the way to it let the entity through, and a value only when
all of them do; an entity a value does not reach keeps the
field. So a value whose condition is false for an entity can never make
the action fail for it (`Overflow`). Each entity takes the branch its own
condition picks: a line under it changes the entities whose
condition is true, and the members of `else` the others.

7.56.2 **Proofs.** As §7.12.13: a refinement of the field, and the
invariants of the entity and of the aggregate, are proved for every
entity, with each condition on the way to a value known true (or false,
in `else`). `E0310` gives a run that gets there. A state set under the
condition is proved with the condition known for that entity: with `if
slot.count = 0`, `slot.status := Empty` keeps `status is Empty
implies count = 0`.

The state checker (§11.2) does not see data: for each entity a condition
on data may be true or false, so entities in the same states may split
between the branches. An invariant of states must hold for every such
split.

7.56.3 **Run form** (§11.1). A condition on data is the condition of an
`If` like any other.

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
- A branch is a block like any other (§7.17.2); its `let`s are
  seen inside it only, so two branches may use one name. The `requires`
  block comes first in the body, never in a branch (`E0100`).
- Every return follows §7.25.1: every field once, one start state per
  dimension (`E0223`, `E0291`), and all of them `Type { ... }` or all
  `Unidentified<Type> { ... }` (§7.34.2; `E0267` for a mix).
- `E0267 constructor-return`: a body that does not return on every way
  through it, at the last `if` when that lacks an `else` or a branch of it
  goes on, else at the constructor's name. Anything after a member that returns on every way is `E0100`,
  as in a function.

7.57.1 **Running** (§12.3). The values are worked out in the order
written, along the way the conditions pick: a `let`, a condition, and the
values of the return reached. A value on a way not taken is never worked
out, so it never makes the constructor fail (`Overflow`).

7.57.2 **Proofs.** Each return is proved on its own: the refinements of
its values (§7.19) and the invariants of what it makes that read data
(§7.44.3, §7.45) hold with the rules and every condition on the way to it
known (true, or false for an `else` and for what follows an `if` without
`else`). The state check (§7.6) starts from the start states of every
return, so a run that breaks an invariant of states may start
in any of them (`E0300`).

7.57.3 **Run form** (§11.1). The body of a constructor is a function's:
`Let`, `Check`, `If` and `Return`. Its rules are read first; then its
statements run until a `return`. A failure while working a value out ends
the constructor.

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
a function, and in the types of a function a
parameter takes (`check: function(Order): Bool`), each itself or inside
any nesting of `List` and `Option` (`totals(orders: List<Order>)`,
`quantityOf(order: Option<Order>)`, `biggest(order: Order): OrderLine`,
`List<List<OrderLine>>`); in the body of a function, as any value
(§7.58.2); and in a command, where
`let`s hold aggregates (§7.28.2). Anywhere else, the name of an
aggregate is `E0298 misplaced-aggregate`, at the name, with a `fix` that
writes the reference `Identity<Order>` in its place: a field of an
aggregate, an entity, a value, a state case or a shape (also inside
`List`, `Option` or a value with type parameters, `Counted<Order>`), a
parameter of a constructor or an action, a constant (without the `fix`, §7.42.2), a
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
hold it (`let o := order`; in a command a `let` holds a new one, §7.16.2), and
the functions of `standard`
and functions with type parameters take and give it (`orders |>
where(...)`, `orderBy`, `at`, `first`, `firstOrNone`, giving an
`Option<Order>`, `same(order)`), and so do the functions of the
program: one may make one with a constructor
(`draft(note: String): Unidentified<Order>`), one may give it back
(`biggest(order: Order): OrderLine`, a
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
fields and its states (the run form, the code generator and the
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
`constants`, `compiler`, `code` or `host`), `what`
(plain words), `names` where the entry is about declarations, and
`until` (what would take it off). A rejected program has none. For
`examples/users`:

```
Taken on faith, not proved for this program:
  Z3's answers to 7 proofs (goes with --certify, which has Lean re-prove each)
  the length, trim and whole number of texts written in the program, as the compiler works them out (goes when Lean works them out)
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
     §7.23.7; the two facts of `trim`, §7.23.8; that each text has a place
     of its own in the order, §7.17.7) that names no Lean
     theorem. Every such fact names the theorem of `proofs/` that proves
     it, and a test has Lean check that each named theorem is there and
     rests on no `sorry`; today all five do (`Entia.Text.length_nonneg`,
     `trim_trim`, `trim_shorter`, `texts_in_places`, `instants_in_places`),
     so none is listed. Sums add no fact:
     what they use is proved in `proofs/Entia/Core/Sums.lean` (§7.46);
   - what the compiler works out of the texts written in the program:
     their length and trim (§7.23.7, §7.23.8), whether they say a whole
     number and which (§7.27.2), and their order (§7.17.7), stated in the formula or put in place of
     the call. The compiler computes them as the runtime does; with
     `--certify` they are hypotheses of the Lean theorem, so this stays.
     The formula says so in its first line, which is how the check
     finds it.
3. `constants`: the constants whose rules were checked by running them
   (§7.42.6.2), by name. With `--certify` they are run again by the Lean
   reference (§7.42.6.3), which is a second run and not a proof, so they
   stay, worded so.
4. `compiler`: reading the program into its run form, the proof steps
   the compiler makes from it and the formulas it gives the solver
   (§7.19.4, §7.48.4); Lean re-makes the steps only in the conformance
   runs (§12.7).
5. `code`: the compiled code of the whole program (§12.5), always: the
   code generator is tested against the Lean reference, not proved.
   `names` are the intrinsics it uses (§7.59.3).
6. `host`: Wasmtime and the `entia` host (its stores and terminal) that
   run the compiled module. It stays when the rest is proved, as Lean's
   kernel and the reference's definitions do: those are what "proved"
   means, and they are not listed.

The state checker is not among them: no proof assumes what it finds (§7.8).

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

7.60 **`fail` and `try`: failures are values (decided 2026-12-23, G2).**
What comes from outside may not be there, or may not be what it should
be. Decided by Niklas in the thread "Find gaps in the basic syntax": "the
way to deal with outside stuff is with failures", "in a command"; an
operation of an effect can fail too; and, 09:28Z, the two forms below.
The details are Claude's choices.

```entia
value OutOfStock {
    left: Int
}
```

```entia
command openOrder(number: String, quantity: Int): Int {
    uses {
        FileDb
    }

    if quantity > 5 {
        fail OutOfStock {
            left := 5
        }
    }
    let unidentified := Order.create(number, quantity)
    let order := FileDb.insert(unidentified)
    return quantity
}
```

```entia
command tryOpening(number: String, quantity: Int) {
    uses {
        Console
        FileDb
    }

    let opened := try openOrder(number, quantity)
    when opened {
        is Int {
            Console.write("opened {opened}")
        }
        is OutOfStock {
            let left := opened.left
            Console.write("only {left} left")
        }
    }
}
```

7.60.1 **A failure is a declared value** (§5) of the program or of the
standard library: a `value` with fields or without, one that refines a
built-in type (§7.23), or an enumeration (§7.53). There is no other
kind of failure declaration. What the operations of the standard library fail with is
declared there, in `standard.failures`, and imported like any value:

| value | from |
|---|---|
| `EndOfInput` | `Console.ask`, when no line is left (§7.27.1) |
| `NotFound<Id> { id }` | `get`, `save` and `delete` of a store without that identity (§7.28.3) |
| `AlreadyStored<Id> { id }` | `insert`, when the store has that identity |
| `BrokenInvariant { broken: List<BrokenRule> }` | `get` and `all`, when what the store has breaks rules (§7.37.2) |

`NotFound` and `AlreadyStored` are generic (§7.49) in the identity:
reading an order fails with `NotFound<Identity<Order>>`. Three things that
end a run are no values and no `try` catches them: `Overflow` and
`TooDeep` (§12.8), and a store file that is no database (`BrokenDatabase`,
§7.28.6). An action, a constructor or a deletion refuses nothing: what it
needs is proved at the call (§7.15.1).

7.60.2 **`fail value`** is a statement of a command: the command ends
there with that value. Like `return` it returns (§3, "What returns"): nothing follows it
in its block. The value is an expression whose type is a declared value,
a refinement of one with fields, which fails as the value it refines (as it
fits as that case, §7.29.4), a refinement of a built-in type or an
enumeration (`fail PaymentProblem.declined`), which fails with its own name,
a state (§7.1.3), which fails with its `state` (`is OrderStatus` in the `when`
that handles it),
or a choice of these (§7.29), which then fails with the case it
holds, and of a case that is a choice with the case that one holds; any other type is `E0226` (a built-in type, an identity, a list, an
optional: they do not say what went wrong), and a value that keeps a function is
`E0900`. In a function, an operator, an action, a constructor or a
deletion `fail` is `E0277`: what is computed there says what went wrong
in the value it gives.

7.60.3 **What a command can fail with is worked out**, never written: it
is every value a `fail` in it fails with, what each operation it calls
can fail with, and what each command it calls can fail with, except
where a `try` stands before the call; in the order the body first meets
them. (Commands do not call themselves, `E0248`, so this is well
defined.) A call of an action adds nothing: it touches no store.
`entia check` prints it for each command
that can fail, and the JSON report has it as `canFail` (§10.1):

```
openOrder can fail with OutOfStock
```

An operation of an effect is an `intrinsic`, so what it can fail with
cannot be worked out: its declaration says so, in the standard library
only, with a `fails` block of the names of values:

```entia
intrinsic immediate operation Console.ask(question: String): String {
    fails {
        EndOfInput
    }
}
```

7.60.4 **`try call`.** `try` stands before a call of an operation or a
command that can fail (`E0302 cannot-fail` before any other). What it
gives is either what the call gives, or one of the values it can fail
with, and a `when` says which:

- it is the whole value of a `let`, which a `when` then asks (`let found
  := try FileDb.get(id)`, `when found { ... }`), stands in the `when`
  itself (`when try pay(order) { ... }`), or stands where a choice is
  expected (below);
- **every run that goes on asks**: between the `try` and the end of the
  block its `let` is in, and before a `return`, every run meets a `when`
  on the name, so no failure is passed over unseen. A run that may not is
  `E0284`, at the `try`: no `when` at all, one in an `if` without the
  same in the `else`, one in a `for each` only (which may run no round),
  one after a `return`. A run that ends with a `fail`, or a failure
  passed on, has not gone on: its caller sees a failure;
- the `when` has one block for the type the call gives, or `Done` (of
  `standard.failures`) when it gives nothing, and one for every value the
  call can fail with, in any order. A missing one is `E0284`, one the
  call does not have or that is named twice `E0283`;
- in a block the name is that value, with its fields. A generic failure
  may be named without its types where only one case is made from it
  (`is NotFound`); where two are (`NotFound<Identity<Order>>` and
  `NotFound<Identity<Parcel>>`), the types say which (`E0283`);
- what `try` gives is "one of these types", which only a declared choice
  is the type of. So it means something in two places: before a `when`,
  as above, and where a choice that has every one of these types as a
  case is expected (§7.29.4: with `value Outcome is Int or OutOfStock`,
  `return try openOrder(number, quantity)` in a command that gives an
  `Outcome`): a `return`, a `let` or a `var` with that type, an argument, a
  field. The choice then holds what the call gave or the value it failed
  with, and nothing has to ask at once: the choice is a value like any other.
  It may have more cases; each type the call can give needs one.
  Everywhere else no type fits it and it is `E0226`: an
  operand, an argument or a field of another type, a `var` or a `let` with
  another type, a statement of its own. Each type is of the case that takes it
  by the rule of §7.29.4: with `value Answer is Bool or Payment`, what fails with
  the case `Cash` of `Payment` is in that; a type that several cases take is
  `E0226`, naming them;
- a call that gives a value of a type it can also fail with is `E0281`: a
  `when` could not tell which it is;
- for `try FileDb.all()` the case says which aggregates are read (`is
  List<Order>`), as the type of the `let` does without `try`;
- without `try`, a call that fails ends the command that makes it with
  the same value.

`try` in a body that is not a command's is `E0277`.

7.60.5 **What is undone.** A call after `try` that fails leaves the stores
as they were before the call: what it, and the commands it called,
inserted, saved or deleted is not kept, and its deferred calls (§7.32.3)
do not happen. What `immediate` operations did stays (§7.32.1): a line
written on the console is read already. The aggregates the command itself
holds are what they were before the call, and those that the call made are in
no result (§12.4.1). What the command
did before the `try` stays, and it goes on. A command that fails, with
nobody to catch it, keeps nothing (§7.28.4).

7.60.6 **As JSON** (§12.4) a failure is its name, without the types of a
generic one, and its fields when it has any, each as a value of its type
is written (§12.4): `{ "name": "OutOfStock", "fields": { "left": 5 } }`,
`{ "name": "EndOfInput" }`. A failure that is an enumeration or refines a
built-in type has no fields but a value: `{ "name": "PaymentProblem",
"value": "declined" }`. The failures of the standard library have no
form of their own. (Before G2 `BrokenInvariant` had its `broken` beside
its name; it is in `fields` now, and an entry of what a store has always
has all five members, with `null` for a part it does not have.)

7.60.7 **Proofs.**

- `fail` ends its path as `return` does. A command that fails gives
  nothing, so its `ensures` (§7.18) is proved only of the values it
  returns. Whatever a `return` in a place lets be proved after it, a `fail`
  there does, also in a loop: after `for each k in 1 to 3 { if n < k {
  fail Refused } }` it is known that `n >= 3`.
- The value of a failure is made like any other: its rules are proved
  where it is made, and are known where it is caught.
- After a call of a command, an obligation that is not proved is `E0311`,
  never `E0310`: for which arguments the call ends well is known only as
  far as its `ensures` says, so an example might be of a run that never
  comes that far.
- After `try`, nothing is known about which case it is; in each block of
  the `when` that case is. What the call gives, with what it promises, is
  known only in its own block.
- **What a call promises is known only where it ended well.** Without
  `try` that is everything that comes after the call, and nothing before
  it or beside it. This is a rule about every call of a command, also one
  that does not end (§7.51): `command never(): Int { ensures { no: 1 = 2 }
  fail Refused }` keeps its promise, since it returns nothing, and must
  not prove anything about the lines before a call of it. (Until G2 a
  promise was assumed in the whole body, so a command that repeats for
  ever and promises `1 = 2` made any rule of its caller hold;
  `conformance/failure/promise-only-where-it-ended`.)

7.60.8 **The run form and Lean.** A command has `fails`, the names of
§7.60.3, when there are any. `{ "fail": { "failure": name, "value": e } }`
is a `fail`; `{ "try": { "body": [ call ], "tag": slot, "failures": [ {
"failure": name, "slot": slot } ] } }` runs the call, which puts what it
gives in its own slot, and puts 0 in the slot `tag` when it ended well, or
the place, from 1, of the failure, whose value is then in that one's slot.
Any other failure goes on. The `when` is a test of the tag.
`Entia.Effects.cmdBlock` (`Effects.lean`) runs both (`fail`, `tryS`).
Proved there, without `sorry`: how a run goes on (`try_ended`,
`try_caught`, `try_passes`), that after a caught failure the deferred
texts kept are exactly those from before the call (`try_undone`), and
effect soundness with both (`run_effects`). After a caught failure the
stores and the aggregates of the run are those from before the call too
(`cmdAt_undone`, §7.28.8).

7.60.9 **Not yet.** Handling one failure and passing on the others
without naming them; a `when` over what `try` gives with a block for "any
other". Every case is named today, so that a new failure in a called
command is seen in each place that catches.

### 7.61 Which of a few it is (2026-12-24, G4)

Some things are one of a few: an option is `none` or what it holds (§7.27), a
choice one of its cases (§7.29), an enumeration one of its cases (§7.53), a
dimension in one of its states (§7.1), and what `try` gave is what the call gives
or one of its failures (§7.60.4). There is one way to ask which, and one rule for
what the answer tells. In the same way it is asked whether a value is one of a
refinement (§7.23), that is, whether it keeps the refinement's rules.

```entia
function owed(order: Order): Int {
    if order.payment is Card or Invoice and order.discount is not none {
        return order.total - order.discount
    }
    when order.status {
        is Draft or Cancelled {
            return 0
        }
        is Placed {
            return order.total + order.fee
        }
    }
}
```

7.61.1 **`is`.** `e is A or B` is an expression of type `Bool`, true when `e`
is one of those named. It binds as a comparison does and does not chain. `e` is
any expression that is one of a few; a dimension is named as in §7.7. What is
named, for

- an option: `none`, or the type of what it holds (`found is Order`);
- a choice: a case by its type's name (`payment is Card`);
- an enumeration: a case as it is written elsewhere (`answer is
  AuditOption.never`);
- a dimension: a state (`order.status is Draft`);
- what `try` gave: the type the call gives, or a failure;
- a refinement of what `e` is, or of one of the few it can be: see below.

Anything else after `is` is `E0283 not-a-case`, at that name, listing what there
is (`E0206` for an unknown state), and so is one named twice in one `is`. `is` on
something that is not one of a few is `E0226`, also where it is already known
which it is, so that its type is that one's (7.61.3).

**A refinement (2026-12-29, G33).** `e is R` may be asked wherever a call that takes an `R` takes `e`
if something is proved of it (§7.23.3, §7.63.1), and it asks just that: it is true when `e` keeps every rule that it
would be an obligation to keep. Mostly the type of `e` is one that `R` refines, directly or
through other refinements, and the rules are those of each refinement from `R` up to the type of `e`.

```entia
function shown(text: String): String {
    if text is OrderNo {
        return label(text)
    }
    return "no order number"
}
```

- This holds of every refinement: of a built-in type, of a value, a choice or a function type, of one
  with no rules of its own (then it is true), and of an enumeration, which is one of its base
  (§7.53.2): `text is AuditOption` is true when `text` is the value of one of its cases.
- It holds of all that becomes what `R` refines: with `value BigPay refines Payment`, a `Card` is asked `card is BigPay`,
  and so is a `payment` that is known to be a `Card`; a combination is asked for one of its sides (`employee is Adult` with
  `value Adult refines Person`); a dimension for a refinement of its `state`; and what is inside is asked too: of a
  `List<Int>` that would be a `List<PositiveInt>`, every item.
- What `e` can be is asked at the same time. Where `e` itself does not become an `R`, but some of the few that it can be do,
  it is true when `e` is one of those and that one keeps the rules: with `found: Option<Int>`, `found is PositiveInt` is true when
  `found` holds something and that keeps the rules; with `value GoldCard refines Card`, `payment is
  GoldCard` when it is a `Card` that keeps them; the same of what `try` gave.
- Several may be named with `or`, also beside the few: `found is none or PositiveInt`,
  `n is Small or Large`. It is true when one of them is.
- The rules are asked in the order they are written, those of the base first, and the first that is
  false ends it: a rule may need those before it (§7.37.1). `e` is worked out once. A rule
  that ends in a failure, as with a number that does not fit, ends the run with it, as the
  same rule written out does.
- Nothing is converted. Where no call takes `e`, nor one of the few it can be, as an `R`, no value of `e` can be one,
  and it is an error (`E0283`, or `E0226` where `e` is not one of a few), which says
  what `R` refines and what `e` is: `n is PositiveInt` with a `String`. So it is
  where `e` is an `R` by its type, since it always is one (`E0226`), and where `e` is of another
  refinement of the same base (a sibling, §7.23.3): it is viewed as the base first, by a `let`
  of that type. Where a rule would have to hold of all that a function gives, whatever it is
  given (a `function(Int): Int` as a `function(Int): PositiveInt`), no run can ask it: `E0226`.
- A rule of `R` that asks whether something is an `R`, itself or through what it calls or the
  rules of another refinement, would never be answered: `E0248`, at `R`.

**`is not` (2026-12-29, G26).** `e is not A or B` is the opposite of `e is A or B`, in every
place and for everything that `is` asks about: true when `e` is none of those named. So
`status is not Open or Picked` says that it is neither, `found is not none` that `found`
holds something. `is not` is written as two words and binds as `is` does, what may stand after it is
the same, and so is what is reported. Like `is` it is no operator, so nothing is
imported for it.

It is the only way to write it. A `not` whose operand is one test with `is` or `is not`
and nothing more, in parentheses or not, is `E0104 not-before-test` at the `not`, with a `fix`
where it stands on one line: `not (found is none)` is written `found is not none`, and
`not (found is not none)` is written `found is none`. The `fix` keeps the parentheses where
what follows would be read as one more name: `not (n is none) or Config.flag` becomes
`(n is not none) or Config.flag`. In front of anything else `not` stays:
`not (a is Busy and b is Busy)`, `not (lines |> any(lambda line => line.status is Open))`.

7.61.2 **`when`.** In every body:

```
when subject {
    is A or B {
        statements
    }
    is C {
        statements
    }
}
```

- `subject` is any expression that is one of a few (`E0282
  when-needs-a-choice`, at the subject, for anything else, also where a refinement is asked for: a value may keep
  the rules of several refinements or of none, so they are asked with `if`; one named in a block is `E0283`). It is worked out
  once, before the blocks, so a block that changes it does not change which
  block runs.
- Each of the few is named in exactly one block, as after `is`: one that is named
  again is `E0283`, and a missing one `E0284 missing-case` at `when`, naming
  those that are missing in the order declared. The order of the blocks is free.
  There is no `else`: a new case or state is so seen at every `when`. For the same
  reason a block names what it is for, and `is not` before one is `E0100`.
- Exactly one block runs. A `when` returns (§7.17.2) when every block does;
  what follows a `when` runs when the block that ran did not return.
- `when` is a statement, not an expression.

7.61.3 **What is known.** What a test tells of an expression is known wherever
it was told, until something the expression reads is changed.

- **Of what.** Any expression that is worked out from names (a parameter, a
  `let`, a `var`, a loop's or a lambda's name, `self`), literals and constants
  only: a name, a field, an entity by its identity (`self.lines[key]`), a call
  of a function (`last(order)`), an item of a list. It is the same each time it
  is worked out, so what is known where it is written once is known where it is
  written the same again. A call in which a `lambda` is written, and what a
  command or an operation gives, are none: name that value with a `let`.
- **Told** by an `is` or `is not` that is true or false where the line is reached: in the
  block of an `if` and in its `else` (and the `else if`s of it); after an `if`
  whose block returns or fails; on the right of `and` where the left is true, of
  `or` where it is false, of `implies` where it is true, in any expression;
  through `not`, `and`, `or` and `implies` around it; in a block of a `when`;
  in a body by all the rules of its `requires`, but by no rule in another one
  (§7.19.9); through a `let` of
  the test, or a `var` until it gets another value (`let open := order.status is
  Open`, then `if open { ... }`). So by setting a state (§7.12.3): in its braces the dimension is in
  a state with a transition to it, after it in that state. What both sides of an `if` tell is
  known after it. Where a side of `and`, `or` or `implies` is known already not to be so, the test tells
  what the other says: with `pay is Card` known, `pay is Card implies n is not none` tells that `n` holds
  something. The rules of a `requires` tell all that follows so from all of them, in whatever order they are.
- **Told by setting it (2026-12-27, G12).** What a place is set to tells as much as a test
  would: after `note := 3`, `note` holds something, and after `pay := Card { ... }` it is a `Card`.
  - *What sets*: a `let` or a `var`, and an assignment to a name or a field, one or
    several at once; the fields of a state that is set; and all that a new value, aggregate or
    entity is made of.
  - *What it tells*: which one the value is, as far as that is seen where it is written, and the
    same of every part of it: what an option holds, a case, a field, an item of a list
    (`[3, none]`), the state a new aggregate starts in. Of `x with { f := 3 }` it is what is known of `x`,
    but for `f`. Of `a else b` it is what is true of both. A place given as the value is copied (below). What
    a function, a command or a store gives tells its type only.
  - *It takes nothing away*: an expression is read first by what was asked alone, and
    only where it is not accepted so, also by what places were set to. So what may be written
    after a place is set is what may be written without that, with the same meaning, and more:
    after `note := 3` both `note + 1` and `note is none` are right, `var n := note` starts an
    `Option<Int>`, and of two functions `f(Option<Int>)` and `f(Int)`, `f(note)` calls the
    first. After a test, `note` is an `Int` and nothing else.
  - *In a function for any type* (§7.22.3) all this holds as in any other, also of a value or a
    condition with a call of another such function in it, or with what a shape asks for: after
    `if same(n) is none { return d }`, `same(n)` is a `T`.
  - Where a test says that a place is not what it was set to, no run comes, and the place is
    read there as the test says. What is known after such a block is what the other ways leave: after `note := 3` and
    `if note is none { ... }`, `note` is still a number.
- **A copy** (`let o := order`) is known to be what the other is known to be when
  it is made, as asked where that was asked; what is learned of the one after that is
  not known of the other. What a part of a new value is a copy of (`box with { ... }`) is told by
  setting it. A value may hold the same one in many places, and that one another, so
  of a copy all is known up to three steps deep (a field, or an item of a list), and of what is further in only as much as
  makes 1,000 parts, the least deep first; any other part is asked about.
- **What it gives.** An option known not to be `none` reads as what it holds, a
  choice known to be of one case as the value of that case (a state stays of its
  `state`, §7.1.3), and the fields of the
  states a dimension can be in are read (§7.12.12). Where two or more are left,
  the type stays, and a field of the cases that are left is read as one of the
  states that are left is: as itself where all have it, as an option where one
  has none or has an option, and not (`E0224`) where two have it with different
  types.
- **Of a refinement (2026-12-29, G33)** the test tells its rules, and nothing more. Where `text is OrderNo` is known to be
  true, `text` still is a `String`, and it fits wherever an `OrderNo` is asked for: that is an
  obligation (§7.23.3), and the test proves it. So one value can be known to be of several
  refinements, none in the way of another, and what the rules say (`length(text) >= 5`) is known as if they were
  written there. Where `R` is one of several of the few, the type stays too, and which of them it is, is asked first. This holds wherever the proofs know what a test told, so also for each item of `texts |> where(lambda text => text is
  OrderNo)`, which is a `List<OrderNo>`. Where the test is false, a rule is broken, and `text` is as much a `String` as
  before. Of one of the few, `found is PositiveInt` tells which it is too, so `found` reads as
  an `Int`; where it is false, that is not known (`found` may hold `-3`).
- **Until it is changed**: by an assignment to the place, to what it is a
  part of or to a part of it, by an action, a deletion or an
  action called that may change it. A change of another part changes nothing here: `self.total :=
  1` leaves the state of a line. Nor is anything known after setting the state of an entity whose key
  reads it: after it, the key finds another one. An action on
  what an `Option` holds leaves it holding something. What is
  known around a `lambda` is known in it, of the names it reads.

- **Through a loop (2026-12-27, G12).** Of what a round of a loop (`for each`, `repeat`) may change it is known at the
  start of every round, in the loop's `invariants` and after the loop, what is true both before the loop and at the end
  of every round that goes on to the next: no round may run, and one starts with what the one before it left. So where `note` is a
  number before the loop and every round leaves it one, it is one in every round and after the
  loop, whether that was asked or set, and of a choice or a state those are left that it can be before the loop or after a round. A
  round that ends with `return` or `fail` leaves nothing to the next.
  - *What a round leaves may hang on what it started with* (`note := note + 1`, `note := other` and later `other := 3`): it is
    what is left when each round starts with that itself. This holds of loops in loops, at any depth, and of what the
    actions called in them change.
  - *It takes nothing away*, as what a place is set to does not: what a round may change is known there as by
    setting it, also where a test told it, so `if note is none { ... }` in a round is right, and `note + 1` too.

```entia
function last(notes: List<Option<Int>>): Int {
    var last: Option<Int> := 0
    for each note in notes {
        last := note else last
    }
    return last
}
```

7.61.4 **Running, proofs and Lean.** `is` runs as a test: of the reference for
an option (§12.5), of the index for a choice, a dimension and a `try`, of the
value for an enumeration, and of its rules for a refinement: the run form has no refinements (§7.23.6), so each one that
is asked about is a function there, `is OrderNo`, with one parameter of the base's type that gives whether
the refinement's own rules hold, and `e is R` calls those that `e` has to keep, with `and`, what is
inside `e` first. The
proofs and Lean read it as they read any function. A `when` over a choice with one case per block is the
statement `Match` (§7.29.8), any other a chain of `if`s with those tests, the last
block as its `else`. What is known only picks how a place is read (`Held`,
`CaseOf`, `StateField`, §11.3); in the proofs and in Lean each of those is
meant only where the test holds, so a reading that nothing told would be a run
that is stuck there: it is what the type soundness of Lean rules out
(§7.23.5), and random programs are run against (PLAN.md).

### 7.62 What always fails is refused (2026-12-25, V7)

A run can end in a failure that no line of the program asks for: a number that does
not fit ends it with `Overflow`, a call too deep with `TooDeep` (§12.8). Where that
happens on some runs only, it is for the run to say. Where it happens on every one,
the line can never work, and the build says so.

7.62.1 **The rule.** What is certain to end in `Overflow` or `TooDeep` on every
run that comes to it is `E0305 always-fails`, at that place, with the name of the failure
as what was found. A place that no run comes to never fails, however long the proof of
that is:

```entia
function fee(total: Int): Int {
    requires {
        large: total > 10
    }

    return total * 9223372036854775807
}
```

```
fee.function.Int.entia:6:18: error[E0305] this always fails with `Overflow`: the result is too large or too small for an `Int`
```

What may end well for some value stays as it is: `a + b` of two parameters is
accepted, and fails when it runs with numbers that are too large.

7.62.2 **Where.** Wherever something runs: in the body of a function, an operator, a
command, a constructor, an action or a deletion, in a `lambda`, in every branch and every loop, and in the
invariants of values, entities and aggregates, which are worked out when data is
read (§7.37). `requires`, `ensures` and the `invariants` of a loop are proved and
never run, so nothing in them can fail; a constant is worked out when the program is built and has an
error of its own (`E0296`, §7.42.6).

- **A computation**: `+`, `-`, `*` and the negation of `Int` and `Decimal`, and the
  comparisons of `Decimal`s, at the operator.
- **A call** of a function, an operator, a constructor, an action, a deletion or a
  command, at the call: what is given to it is known in its body, so `grow(9223372036854775807)`
  is refused where `grow` adds 1, with that place as a related one ("fails here").
  What fails for every argument is reported in the called body and not again at
  its calls.
- **A loop** whose numbers are known, where one of its rounds is certain to fail though
  none of its lines fails in every round: `for each i in 1 to 19 { x := x * 10 }`. Of every other
  loop, a `repeat` among them, the first round is read as well: what holds before the loop holds in it. Where it is
  certain to fail, that is the error, at the line: after `var x := 9223372036854775807`, the
  `x := x + 1` of `for each i in 1 to n` ends every run that comes to it.

7.62.3 **What is known at a place** is what the proofs know there (§7.19.3): the
types with their rules, `requires`, the tests around and before it, and what the
calls and the known rounds of loops before it gave, their bodies read. What comes after a place counts on that it ended
well, so of a row of lines that fail together the first is
reported. Then:

- **What is known never to be reached is no error**: a line after a test that is known never to be
  true, a round a loop does not have. Where that is not found, the line is refused, as it does fail for
  whoever comes there: `if remainder(n * n, 4) = 3 { ... }` is a test no `n` passes, and nothing says so.
- **What stops the run before it** does not make it certain. An operation can fail with what
  is outside the program (§7.60.1), and what follows it runs only where it did
  not; so it is with a `fail`. Only where `try` catches such a failure does the run go on, and then what
  comes after that operation in the called command is not certain to be the end:
  `try taken(n)` is accepted where `taken` reads a store first, and then fails.
- **Calls nest** as in §12.8: a function that calls itself is read into as long as it
  is known whether it does, so `deep(5000)` is refused where the 1001st call is
  certain, and `deep(n)` is not.
- **A `Decimal`** has at least the digits that are known: those written (`1.00` has two after the point,
  `1` none) and what `+`, `-` and `*` make of them (§12.8). Of a parameter none are known.
- **There is an end to it.** A body is read through 40,000 expressions, those of the calls
  in it and of the rounds of its loops included, a long term counting as several; past that, the body is read
  without them, and what an `if` did to a list is not followed. And the solver answers within a limit of steps. What is not found so is left to the run: an error is
  never a guess, and what is accepted may still fail.

7.62.4 **Not found**, and left to the run: that a store always fails (it is the store that
decides, and nothing is assumed of how one works); a depth or a sum that takes a proof by
induction (`deep(n)` where `n > 2000`); and a round after the first of a loop whose numbers are not
known, as `x := x + 1` from 9223372036854775806 in `for each i in 1 to n` where `n > 1`, or of a `repeat`. Looking for
runs that end well takes at most half of the steps of one proof where the body reads lists
(2026-12-28). A call it did not get to is still reported where what is known when a run comes to
it says that it fails (an `Overflow` in the middle of 40 `if`s), and not where that takes a long proof.

7.62.5 **Proofs and Lean.** The reading is apart from the proofs, comes after them and
gives them nothing: no proof rests on it, and a mistake in it could only refuse a program, or
miss one, and never accept a rule that is false. So it has no counterpart in Lean. What it
takes an operator to need is what Lean proves of a run: `Int` arithmetic fails exactly where the result is
out of range (`arith_exact`, §12.8). It is tested against runs: of random functions
without parameters, those refused are the ones whose run fails.

### 7.63 A type that holds another (2026-12-26, G6)

A `Card` may be given where a `Payment` is expected. Until now a `List<Card>`
was no `List<Payment>`, and one had to write `cards |> select(lambda card => card)`.
Niklas, 2026-12-25: if a value fits somewhere, it also fits inside a `List` or
an `Option`, and the same for functions.

```entia
value Payment is Card or Cash

function totalAll(all: List<Payment>): Int {
    return all |> sum(lambda payment => amountOf(payment))
}

function ofCards(cards: List<Card>): Int {
    return totalAll(cards)
}
```

7.63.1 **The rule.** Whether a value of one type may be given where another is
expected is one question with one answer, whatever place asks (§7.17.5): an
argument, a result, a `let`, a field, an item, a side of `=`, a type argument.
The type found **becomes** the type expected in one of these ways, tried in this order:

1. it is the same type, or a refinement of it; or, with its rules to prove, it is
   refined by the type expected (§7.23.3);
2. it is a combination, and one of its sides becomes it (§7.31.4);
3. a choice is expected, and it becomes one of the cases: the case it is, or, where it is a
   choice itself and **each of its cases** becomes the choice expected, the case that its own case becomes; or else the only one
   that takes it (§7.29.4);
4. an `Option` is expected, and it becomes what that holds (§7.17.5);
5. a shape is expected, and it has the fields, each of which becomes the one of the shape (§7.18.3);
6. **both are the same type that holds others**, and what the one holds becomes what
   the other holds (§7.63.2).

What has to be proved on the way, of the value itself or of what it holds, is proved where the
one becomes the other (§7.63.7).

A type that **holds** others is a `List`, an `Option`, a value with type parameters
(§7.49) and a function type (§7.50). They hold each other at any depth:
`List<Option<Card>>` becomes `List<Option<Payment>>`, and `Box<List<Card>>`
becomes `Box<List<Payment>>`. The ways are also taken one after another: a
`List<Card>` becomes an `Option<List<Payment>>`.

7.63.2 **What the one holds and what the other does.**

- `List<A>` and `Option<A>` become `List<B>` and `Option<B>` where `A` becomes `B`.
- `Name<A>` becomes `Name<B>`, for a value `Name` of the program or of a library, where each field
  of the one becomes that field of the other. So it is the fields that say it, not the
  type arguments alone: with `value Check<Item: Value> { test: function(Item): Bool }`,
  a `Check<Payment>` becomes a `Check<Card>` and never the other way. A value that holds
  itself (`value Tree<Item: Value> { item: Item, below: List<Tree<Item>> }`) becomes
  one of the other type where everything else in it does. The invariants of the
  value are proved of the new one (§7.19.3), since they can say another thing of the wider type.
- A **function** goes the other way for what it is given: `function(A): R`
  becomes `function(B): S` where `B` becomes `A` and `R` becomes `S`. A
  `function(Payment): Int` can be called with every `Card`, so it is a
  `function(Card): Int`; the function that knows only a `Card` is no
  `function(Payment): Int`, as it may be given a `Cash`. And
  so for a function that takes functions, at any depth. A lambda may write the wider type itself: `cards |>
  select(lambda payment: Payment => payment)` gives a `List<Payment>`.

7.63.3 **What does not become another**, inside or not:

- the wider type the narrower one: a `List<Payment>` is no `List<Card>`;
- a refinement its sibling (§7.23.3): a `List<UserName>` is no `List<OtherId>`;
- an entity, an aggregate, an `Identity<...>`, `Unidentified<...>` or
  `Deleted<...>` another: each is that one thing, and what is stored or changed through it is
  the very one (`Identity<Order>` is no `Identity<Person>`, whatever fields the two have);
- a choice another choice that does not take each of its cases: a `Refund` that may be a `Voucher` is no `Payment`;
- a type where two cases of the choice expected take it, and it is neither.

What a **type parameter** stands for follows (§7.22.4): `pick(true, cards, payments)` is for two
`List<Payment>`s; and where another argument says the type, a function for a wider one is
taken: `cards |> select(amountOf)` with `amountOf(payment: Payment)`.

Of **functions that share a name** (§7.24.5) the closest is meant, as before: for a
`List<Card>` the one for a `List<Card>` comes before one for a `List<Payment>`, and that before one for a
`List<Refund>` where every `Payment` is a `Refund`. Where none of two is closer (`List<Payment>` and `List<Paper>`, each with a case
`Card`), it is `E0247`.

7.63.4 **When the program runs.** A value becomes another one, as `Cash` becomes a
`Payment` (§7.29.6); the one it was is as it was. Of an option what it holds is made again, and of a list every item, in a list
with as many items in the same order, which takes time that grows with the list.
Where nothing is to be done (a `List<Positive>` as a `List<Int>`) nothing is copied.
A value with type parameters is made again by a function of the run form with the
one as its parameter, named by both (`Box<Card> as Box<Payment>`). One that holds itself is made again by calls inside
calls, which count for the limit of §12.8: a `Tree<Card>` about a thousand deep ends with `TooDeep`. **[Lean: `listMap` gives a list of the type
that is stated, and evaluates wherever its item does, `Safe.mapM`]**

7.63.5 **Functions.** Function `f` as a value of another function type is `f`, called with its arguments
made what `f` takes, and its result made what is expected. In the run form it is a
case of the choice of that type (§7.50.5), which holds the function that it was. It is still **the
same written function** (§7.50.8): with `let narrow: function(Card): Int := amountOf` and `let wide: function(Payment): Int
:= amountOf`, a side `wide` is read as the type of the other and `narrow = wide` is true.
A `function(Option<Card>): Int` that is made a `function(Card): Int` over one or several
types is one function, whatever the steps were.
A function with type parameters is one function for each type they stand for, as a lambda written in it is (§7.50.8), since
it may do another thing for each (another `<`): `count` given as a `function(List<Card>): Int` is the one for
`Card`s, and not equal to the `count` for `Payment`s read as one of that type.

A function can get to itself so as well: what a lambda in a field `go: function(List<Loop>): Int`
calls may be that very lambda, through a list, an option or a wider type. This is found as before
(`E0248`, §7.50.6).

7.63.6 **Proofs** read a value that became another one as made from the first, field by field and case by case. So
of a list `all` made from `cards` they know that it has as many items, that each item
is that of `cards` at its place, and that the same list made the same way twice is equal. A call of
`f` made another type is a call of `f`: what `f` promises holds of it. A rule that takes more than
this is `E0311`: that two lists made from different ones differ, or that two unknown functions of two types that
are equal, one read as the other, give equal results.

7.63.7 **What a type holds is proved (G9, 2026-12-26).** Niklas, 2026-12-26, on what G6 had left out: "Queue all of them".
A `List<Int>` is a `List<Positive>` where every item is above 0, and that is proved where the one is given
for the other, as it is for an `Int` given for a `Positive` (§7.23.3). Nothing new is written:

```entia
function positives(numbers: List<Int>): List<Positive> {
    return numbers |> where(lambda n => n > 0)
}

function largest(numbers: List<Positive>): Positive {
    requires {
        some: count(numbers) > 0
    }

    return numbers |> max()
}

function largestOf(numbers: List<Int>): Int {
    requires {
        some: count(numbers) > 0
        positive: numbers |> all(lambda n => n > 0)
    }

    return largest(numbers)
}
```

- **What is asked**: the own rules of each refinement on the way, of everything inside that has to become one,
  at any depth: of every item of a list, of what an option holds where it holds something, of the field of a value,
  of a choice for each case. A value that holds itself is asked all the way down.
- **Of a function**, that it holds whatever it is given: a `function(Int): Int` is a `function(Int): Positive` where every result
  is proved to be above 0 for every `Int`. And as a function goes the other way for what it takes (§7.63.2), a `function(Positive):
  Int` would be a `function(Int): Int` only where every `Int` is a `Positive`, which is never so.
- **Where**: in every body and every place in it that can prove something else, in a constant (whose run tests it, §7.42.6.2),
  and in what is promised, required or an invariant.
- **What is known there helps**, as for any rule: a `requires`, an `if`, the invariants of a loop or a value, what a
  function promises, and what is written out (`where`, `select`, a loop, §7.46).

What can be false is `E0310` and what is neither proved nor shown false `E0311`, at the expression, as in §7.23.3:

```
error[E0310] the invariant `isPositive` of `Positive` does not hold here when count(numbers) = 1
```

In the example of a function, `argument 1` is the first that it is given.

In the run form this is a rule that the function which makes the one of the other `requires` (§7.63.4). Where only the
types change and no value does, as of a list of numbers, that is all that function does. A rule about whatever a function is given (`forEvery`) is only
proved: no run can ask it, so a constant that needs it is proved and not run. `entia run --audit` does not test it either.

**What is not proved** and is `E0311`, where it may be true:

- a rule about each part of a value that holds itself and is not written out in the body, such as a `Tree<Int>` that a function
  is given, or one whose children a `select` makes (nor can a function of the program say it in a `requires`: one that
  calls itself for the parts of a value is not known to end, `E0312`). One that is written out is read part by part, up to 1,000 parts in one proof;
- a rule about the functions in a list that is not known;
- a rule about what a function with type parameters made of what it was given, where it does not promise it: `numbers |> orderBy(lambda n =>
  n)` holds the numbers that it was given, and `orderBy`, which is for items of any type, has no `=` to say so with. Say the type first:
  after `let positives: List<Positive> := numbers`, `positives |> orderBy(lambda n => n)` is a `List<Positive>`.

### 7.64 Rules that contradict each other (2026-12-27, G11)

Niklas said yes to this on 2026-12-27, after the question whether rules that nothing can ever keep should be an
error. Until then such rules were accepted, and only what used them was refused: a value that
can never be made, or a function that can never be called and so may promise anything.

```entia
value Range {
    low: Int
    high: Int

    invariants {
        up: low > high
        down: high > low
    }
}
```

```
Range.value.entia:7:9: error[E0306] the invariants `up` and `down` of `Range` can never all be true, so there can be no `Range`
```

7.64.1 **The rule.** The rules of one declaration that can never all be true are `E0306
rules-contradict`. It is asked wherever rules are written that something else has to keep:

- the `invariants` of a value, a refinement, a combination, an entity and an aggregate, on data and on
  states;
- the `requires` of a function, an operator, a constructor, an action and a deletion.

One rule that is never true (`low > low`) is the same mistake. The promises of an `ensures` and
the `invariants` of a loop are kept by the body they are written in, which is proved (§7.19.3, §7.43): of those that contradict each
other one does not hold there, `E0310` or `E0311`.

7.64.2 **What counts.** Everything the types say: the rules of the types of the fields or the parameters, at any depth,
those of the base and of the sides, and the invariants of the aggregate an action is of. An `Int` is
one a run can have, so `n > 9223372036854775807` is never true. What a function in a rule gives is
known as in any proof (§7.19.3).

- **With type parameters**, the rules contradict each other only when they do for every list of types: `same` with `a = b` and
  `a /= b`. That is asked of the use with `String`, which a function (§7.22.6) and a value (§7.49.6) with type parameters has whether
  the program uses it or not. That the one use of it cannot keep them says nothing: a `Pair<Bool>` of three different items cannot
  exist, and an `Option` of it is `none`. With a type parameter that a shape limits nothing is asked yet, as no
  type stands for all that fit the shape.
- **With a function as a parameter**, only when they do whatever the function gives: `test(n)` and `not test(n)`. That
  is asked of the uses that give each parameter a `lambda` of its own: a function given by its name may be one that the rules call themselves
  (`t(n) /= half(n)`), and one given to two parameters is equal to itself.
- **A promise that is not kept** (§7.43) makes no contradiction: where the rules rest on one, only that is reported.
- **Where the solver finds no answer, the rules are accepted.** That is no error and no warning: as with §7.62, an error is never a
  guess, and a value that nobody can make is still refused where it is made.

7.64.3 **In the middle of a change** the invariants of an aggregate and of its entities need not hold (§7.13.5). So for an action or a
deletion that another action calls, and for a function or a constructor that is called from such a body, on the way
or directly, those invariants do not count: an action may be written for just the state that its caller makes in between
(`between: self.status is Closed and self.pay is Unpaid`, where a closed order is always paid). For
any other one they count, as every aggregate it is given keeps them.

7.64.4 **What is said.** The error is at the name of the last of the rules that contradict each other and names all of them
that are needed for it, the ones of other declarations too, each with its place in `related`; a rule that has no part in it is not
named. `rule` is that last one (§10.1).

```
Small.value.entia:3:9: error[E0306] the invariant `small` of `Small` can never be true together with the invariant `big` of `Big`, so there can be no `Small`
```

It is said once, where the mistake is. A declaration that has no rule at fault, as the types it reads have no value, has no
error of its own: where the rules of one of them contradict each other, that is the error. Where they do so for one use of it only
(a value that holds a `Triple<Bool>` of three different items), nothing says so yet. Nor is it said that one of these rules does not hold where a value is made or a function called
(`E0300`, `E0310`, `E0311`), or that an action with such rules never runs (`W0302`): one of them never holds.

7.64.5 **Proofs and Lean.** No proof rests on this: it only refuses programs. A proof
about a value that cannot exist was right before, and said nothing. So it has no counterpart in Lean.

7.64.6 **A line that never has what it needs.** What an action, a constructor or a deletion needs and does not
settle itself is left to its callers (§7.15.1). Where no caller can give it, because it is false on every run
that comes to the line, that is `E0310` in the body, at the line. So the rules of a body contradict what
its own lines need no more than each other:

```
action Order.reprice(line: Identity<Line>) {
    requires {
        empty: count(self.lines) = 0
    }

    self.lines[line].price := 1         // E0310: no line is there
}
```

(A state that no state the dimension can be in may become is told by its states alone: `E0294`, §7.1.1.)

- Asked of all needs of §7.15.1: a rule of an action, a deletion or a constructor that it calls, a state that is set, an identity that is
  looked up or appended, and the entities in what is made. What is known at the line is all that is known there in any proof: the
  `requires`, the `if`s and the loop around it, what the lines before it did, and the invariants, which do not count where
  the body may be called in the middle of a change (§7.64.3); nor does what a loop's rounds keep of them (§7.13.5).
- **Of a call**, it is the call that never works: whatever way what it calls takes, something it needs is
  false. A call that works on some runs is accepted, also when it never gets through one of the `if`s in what it calls; what
  those runs need is left to the callers as before.
- It is said once, where the line is ("the rule `small` of `Order.pay` never holds here"), without values, as they would show one run of many, and with the place of the need as a
  related place. A body that calls this one, and a command that does, has no error for it. Nor is the action a `W0302`.
- A function, a command and a rule leave nothing to their callers, so there it was `E0310` already.
- Where it is only so because of an invariant or a promise that is reported not to hold, nothing is said: that comes first.
- Where it is not proved to be false on every run the program is accepted, as in §7.64.2, and the
  need is proved at each call.

### 7.65 Values that contain themselves (2026-12-29, G22)

Niklas, 2026-12-25: "queue it". Until then a value could hold itself in a `List` and nowhere else: a menu with
submenus was a value, and a tree with a left and a right side was not.

```entia
value Tree {
    number: Int
    left: Option<Tree>
    right: Option<Tree>

    invariants {
        smaller: left is none or left.number < number
        larger: right is none or right.number > number
    }
}
```

```entia
value Sum is Int or Add or Twice
```

```entia
value Add {
    left: Sum
    right: Sum
}
```

7.65.1 **The rule.** A value may contain itself, in every place where a type of a value is written: a field, a `List`, an `Option`,
a case of a choice, a field of a state, a type argument, what a function takes or gives; directly or through others, at any depth. The one question is whether a value of it can be made,
that is, whether it can end. It is worked out from below: a value can be made when all it always has can be; a choice when one of its cases can be;
a `state` when what one of its states has can be; a `List`, an `Option` and a function can always be made. What is left when nothing more can be added is `E0208` (§5.3).

```
Loop.value.entia:1:7: error[E0208] no `Loop` can ever be made: it always holds another one; hold it in a `List` or an `Option`, or give it a case that holds none
```

7.65.2 **What a value is, is no part of it.** A refinement is one of its base, a combination each of its sides and a value
of a case is one of its choice. Going around there gives nothing new to hold, only another name for the same value, so a type that is itself that way is `E0208` too,
also where one could be made: with `value Ping is Pong or Int` and `value Pong is Ping or String`, `3` would be a `Ping`, and as a `Ping` a `Pong`, and as that a `Ping`
again, in as many ways as one likes. With an `Option`, a `List` or a value in between there is a part, and it is accepted: `value Maybe is Option<Maybe> or Int`.

7.65.3 **How it is used** is as any other value: `Tree { number := 2, left := one, right := none }`, `tree.left`, `with`,
`is`, `when`, `=` (equal when every part is, to the last), a constant, a field of an aggregate, an argument. It becomes one of a wider type as §7.63 says.

7.65.4 **Proofs.** The invariants of a value hold for every value of the type, so they hold for each part that is one, at any depth. The proofs
know them of a part from where the body reads it: after `if tree.left is none { return 0 }`, that `tree.left.number < tree.number`, and
of `tree.left.left` what the invariants say of `tree.left`. The same holds of the values in its own list (`for each child in tree.children`), and in a reading of all of them (`all`). What is written out is known part by part. Two equal values have equal parts, as far down as the body reads,
and a function gives the same for both. An example of a rule that is false shows the parts that the rule reads
(`tree.number = 5, tree.left is set = true, tree.left.number = 0`). What is `none` has no parts, and none is shown. Such an example (`E0310`) can be made, to its last part. Where only a value
without an end would break the rule, as `t.n > 5` for `last: left is none implies n > 5` and `smaller: left is none or left.n < n`, it is `E0311`: the rule is true, and it takes a proof over all depths.

What is said of **all** parts of a tree takes a function that calls itself for each, and such a function is refused for now, since
it is not known to end (`E0312`; "Let functions walk through trees" in PLAN.md). So a sum of a whole tree cannot be written yet; a way down one side
is a loop.

```entia
function smallest(tree: Tree): Int {
    var least := tree
    for each step in 1 to 1000 {
        if least.left is none {
            return least.number
        }
        least := least.left
    }
    return least.number
}
```

7.65.5 **When the program runs**, a value can be as deep as §12.8 says, and in the file of a store as §7.28.6 says.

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
  an `if` or `for each` block, and a state that is given
  fields (`self.lifecycle := Confirmed {`, `confirmedBy := by`,
  `}`) open `{` at the end of their header line, put each member on its own
  line with nothing after it, and close with `}` on its own line. An empty body is written open, the
  same way with no members (`Draft {` then `}`), so that adding the first
  member only inserts lines.
  (Every member on its own line, and every `{ }` open, keep diffs to the
  lines that changed: all code is AI-written, and diffs are what people
  read.)
- One-line constructs: a field, a type, a transition, a state that is set and has no fields, a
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
  `:` `)` `<` `>` `.`, none after `(` `<` `.`, none before the `(` of
  parameters or arguments (`Order.confirm(by: User)`,
  `lines.append(line)`, `pick(true)(3)`, `operator "+"(a: Money, b: Money)`).
  A `(` that groups an expression keeps its space after a marker word used
  as a keyword, as `not` does (`not (a and b)`, `if (xs |> at(p)) = 3 {`,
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
`event`, `screen`, `component`, `permission`), and any aggregate clause `in`,
`rule`, `scope` or `audit`, is reported as `E0900 not-yet-supported` with the
construct's name, at its keyword. (`audit` is not a keyword, §2.4: a member
starting with `audit` is the clause only when no `:` follows, so `audit:
Int` is a field.) The parser skips the construct and
continues: a reserved-concept declaration up to its closing `}`; an aggregate
clause up to the next `,` or `}` at the same depth. (Before A1 an action
clause after the parameter list was `E0900`; since A1 anything between the
parameters and the body's `{` is `E0100`, §7.12.1.) (D1 reserved
`start state of an entity`;
since 2026-12-12 an entity may start in any `start` state, §7.1.)
E5 reserves, with these construct names: `assign key` and `assign owned list` (§7.14.3); the
condition on data it reserved (`expression`) is allowed since A2 (§7.12.11),
which reserves `expression in constructor`, `expression in entity change`,
`data condition in for each` (since X1b only a nested `for each` under
it, §7.56; a condition on states and data both is allowed since
2026-12-22, §7.7) and data in a called action (allowed since 2026-12-24). W1 reserves `command parameters` (§7.16.1).
E7 reserves `more than 8 entity classes in for each` (§7.14.10).
X8 reserves `call of itself with other types` (§7.22), and `type parameter
limited to an entity`, since 2026-12-26 on a value only (§7.49.1). B1 reserves
`deployable kind server`, `deployable kind client` and `deployable kind
migration` (§13.2). U1 reserves `effect declared by a program`
(§7.26.1), `aggregates in a command with
effects` and, until 2026-12-27, `command parameter of type T` (§7.26.4); `command parameters`
now means parameters of a command without a `uses` block. U2 reserved
`is none on a var` and `is none on an expression` (§7.27.3), C1 `when on a
var` and `when on an expression` (§7.29.5); all four are allowed since
2026-12-22. X19 reserves `type parameter of a value limited by
a shape`, `type parameters on a refinement, a choice or a combination`,
`value that
holds itself with other types` and `more than 1000 uses of a generic
value` (§7.49). L7 reserves `value keeping a function as` a field of an
aggregate or an entity (§7.50.4); the others it reserved are allowed since
2026-12-25.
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
  take on faith (§7.59.1), and `canFail`: `{ "command", "with" }` for each
  command that can fail, with the values it can fail with (§7.60.3).
- `file` is relative to `<dir>`, using `/` separators.
- `expected`, `found`, `fix`, `related`, `path`, `rule`, `example` are
  optional. `path` is the
  counterexample for `E0300`: a list of steps `{ "action", "moves": [ {
  "dimension", "from", "to", "via" } ] }` (§7.8.1; `from` is absent in the
  moves of a constructor; `via` is present only on a move a
  called action wrote, §7.13.5). A change of an owned list has `list` and
  `entities` as well (§7.14.7).
- `rule` is present on `E0300`, `E0306` (§7.64.4), `E0310` and `E0311` (§7.19.3): `{ "kind", "name",
  "of" }`, where `kind` is `"invariant"` (`of` is the value, or the
  aggregate for an invariant that reads data, §7.44.4) or
  `"requires"` (`of` is the function called) or `"loop-invariant"` (`of` is
  the function that holds the loop) or `"ensures"` (`of` is the function
  that promises, §7.43.3), or for the other needs of a body (§7.15.1)
  `"state"` (`name` is the dimension, `of` the body that sets it), `"identity"` or `"needs"` (`name` is the constructor that needs
  something, `of` the one that calls it). `example` is present on an
  `E0310` whose rule fails only for some inputs: a list of `{ "name",
  "value" }`, the inputs that break the rule in the order of `found`,
  each `value` a string in Entia notation (`"0.0"`, `"\"SEK\""`,
  `"true"`). A state and any other choice has the name of its case (`to = Closed`,
  `pay = Card`), and only what that case holds is shown (`pay.size = 5`; 2026-12-28, before it
  was a number, `pay case = 1`). `found` and the message keep the same example as text.
  `calls` is present on an `E0300` (§7.8.1), and on an `E0310` of an action when a run gets to its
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
  first occurrence of a duplicate name, or what breaks a rule together with the
  place of the error (§10.4). As text each is a line of its own under the error, `file:line:column: message`.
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
| E0006 | invalid-text-value | 2.5, 7.30.1 | U3 |
| E0100 | unexpected-token | 3.3 | E1 |
| E0101 | missing-trailing-comma | 3 | retired 2026-12-09 |
| E0102 | old-invariant-form | — | retired 2026-12-09 |
| E0103 | comma-after-member | — | retired 2026-12-09 |
| E0104 | not-before-test | 7.61.1 | G26 |
| E0200 | duplicate-declaration | 1.5.4, 6.1 | E1 |
| E0201 | unknown-type | 5.2 | E1 |
| E0202 | duplicate-field | 6.1 | E1 |
| E0203 | duplicate-state | 6.1 | E1 |
| E0204 | duplicate-dimension | 6.1 | E1 |
| E0205 | unknown-dimension | 7.3 | E1 |
| E0206 | unknown-state | 7.3 | E1 |
| E0207 | guard-mentions-moved-dimension | — | retired 2026-12-23 (§7.12.11) |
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
| E0224 | unknown-field | 7.12.2–7.12.4, 7.12.12 | E3 |
| E0225 | unknown-parameter | 7.12.1 | E3 |
| E0226 | type-mismatch | 7.12.2–7.12.4 | E3 |
| E0227 | unknown-operation | 7.12.2 | E3 |
| E0228 | unknown-action | 7.13.2 | E4 |
| E0229 | calls-public-action | — | retired 2026-12-26 (§7.13.2) |
| E0230 | argument-count | 7.13.2 | E4 |
| E0231 | recursive-action | 7.13.4 | E4 |
| E0232 | misplaced-entity | 7.14.1, 7.42.2 | E5 |
| E0233 | invalid-key | 7.14.1, 7.33.1 | E5 |
| E0234 | several-entities-addressed | — | retired 2026-12-23 (§7.12.11) |
| E0235 | not-allowed-in-for-each | 7.14.4 | E5 |
| E0236 | reserved-failure-name | — | retired 2026-12-11 (A1) |
| E0237 | failure-shape-mismatch | — | retired 2026-12-11 (A1) |
| E0238 | undeclared-failure | — | retired 2026-12-11 (A1) |
| E0239 | state-in-value | — | retired 2026-12-25 (§7.1.3) |
| E0240 | unknown-name | 7.16.2 | W1 |
| E0241 | duplicate-let | 7.16.2 | W1 |
| E0242 | calls-private-action | — | retired 2026-12-26 (§7.13) |
| E0243 | action-form-mismatch | 7.16.2 | W1 |
| E0244 | used-after-delete | 7.16.2 | W1 |
| E0245 | invalid-literal | 7.16.3 | W1 |
| E0246 | duplicate-key | — | retired 2026-12-24 (`E0310`, §7.15.1) |
| E0247 | unknown-function | 7.17.4 | X1 |
| E0248 | recursive-function | 7.17.4, 7.52.4, 7.61.1 | X1 |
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
| E0282 | when-needs-a-choice | 7.61.2 | C1 |
| E0283 | not-a-case | 7.61.1, 7.61.2, 7.53.5 | C1 |
| E0284 | missing-case | 7.61.2, 7.60.4 | C1 |
| E0285 | parameter-names-a-field | 7.12.1 | retired 2026-12-24 (`self`, §7.12.11) |
| E0286 | not-stored | 7.28.2 | retired 2026-12-11 (I8) |
| E0287 | invalid-combination | 7.31 | X18 |
| E0288 | defer-not-immediate | 7.32.3 | K1 |
| E0289 | inserted-already | 7.34.4 | I5 |
| E0290 | no-start-state | 7.1 | A2 |
| E0291 | not-a-start-state | 7.12.4 | A2 |
| E0292 | misplaced-state | — | retired 2026-12-25 (§7.1.3) |
| E0293 | missing-transitions | 7.1.1 | A2 |
| E0294 | transition-not-allowed | 7.1.1 | A2 |
| E0295 | unknown-constant | 7.42.3, 7.42.5 | N1 |
| E0296 | constant-fails | 7.42.6 | N1 |
| E0297 | invalid-enumeration | 7.53.1 | N8 |
| E0298 | misplaced-aggregate | 7.58.1, 7.34.4, 7.28.3, 7.42.2 | step 3 (2026-12-23) |
| E0299 | store-deletion | 7.16.2, 7.28.3 | 2026-12-23 |
| E0300 | invariant-violated | 7.8 | E2 |
| E0301 | entity-not-new | 7.14.3, 7.16.2 | G1 |
| E0302 | cannot-fail | 7.60.4 | G2 |
| E0303 | out-of-date | 7.28.2, 7.52.1 | G2 |
| E0304 | too-complex | 7.9, 7.14.7 | V6 |
| E0305 | always-fails | 7.62 | V7 |
| E0306 | rules-contradict | 7.64 | G11 |
| E0310 | rule-broken | 7.19.3 | X3 |
| E0311 | cannot-prove | 7.19.3 | X3 |
| E0312 | may-not-end | 7.19.6, 7.51.2 | X4 |
| E0314 | not-rechecked | 7.48.1 | V5 |
| W0301 | unreachable-state | 7.9 | E2 |
| W0302 | dead-action | 7.9 | E2 (transitions until E3) |
| W0303 | unused-private-action | — | retired 2026-12-26 (§7.13) |
| W0310 | fragile-proof | 7.44.8 | V1c |
| W0304 | unused-failure | — | retired 2026-12-11 (A1) |
| E0900 | not-yet-supported | 9 | E1 |
| E0901 | not-read | — | G4 |
| E0999 | not-yet-implemented | — | retired in E1 |

`E0901` is a fault of the compiler, not of a program: it could not read a
declaration and has nothing to say of why. It is reported so that no
declaration is ever left out of a program without a word, and only when
nothing else is wrong.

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
(`E0100`, §3.4). `W0302` kept its meaning (a step that can never fire)
and was renamed when actions replaced transitions. `E0207` (a rule could
not test what the step moves) and `E0234` (one identity per list) were
retired on 2026-12-23, when a body started to run from top to bottom
(§7.12.11): they guarded changes made all at once.

10.4 **An error points at the part that breaks the rule (G19, 2026-12-28).** A rule on a value is often false because of
one part of it: one question of a questionnaire, or two that do not go together. The error is there:

```
constant Scores.levels := Scores {
    ranges := [
        Range {
            from := 0
            to := 7
        },
        Range {
            from := 7
            to := 15
        }
    ]
}
```

```
value Scores {
    ranges: List<Range>

    invariants {
        apart: ranges |> all(lambda one =>
            ranges |> all(lambda other =>
                one = other or one.to < other.from or other.to < one.from))
    }
}
```

```
Scores.levels.constant.entia:7:9: error[E0310] the invariant `apart` of `Scores` does not hold here
    Scores.levels.constant.entia:3:9: together with this
```

This holds for every rule, whatever it is written with, for every type and at every depth. Nothing
in the compiler knows what `all` or any other function does: their bodies are read.

1. *What decided it.* Once a rule is found false, the body it is checked in is run on its values again. Every value remembers
   which written parts it was made from, and which tests that came out true led to it; and, apart from those, which tests came
   out false where the other answer could have led to another result. The first are what the false answer was decided by; only where there are none
   the second. So where `any` finds nothing it is the value looked for, and where `all` finds one that is wrong it is that one, not
   those before it that were right. Where an answer hangs on several conditions, this is said of each on its own: in
   `closed implies ([1, 2] |> any(lambda each => each = size))` it is `size`, together with `closed`, as in `closed implies size = 1 or size = 2`,
   and so it is where a loop with `if ... { return true }` or a `var` gives the answer. This is so of answers only: of an item of an ordered list,
   the tests that put it there say which item it is, and the items it was compared with are not shown. What the statements of the body that is checked test
   themselves is shown only where nothing else is.
2. *Written here.* A part is something written in this body: a value, a field's value, an item, an argument. What a function or another constant
   made has its place at the call or the name in this body, since that is what is written here.
3. *Which part.* From the whole value (or call) down, as long as one part alone decided it. Where several items of a list did, each is
   pointed at, but where all the items did it is the list (too few of them, or a sum that is too large), unless they are two that the rule
   compares and that are written each. These are the items the list has when it is used, whether they were written out, appended or added in a
   loop; one that was built over several lines is the list at the name that reads it. Where several fields of one value did, it is that value; if one of them lies further in, or it is
   the value whose own rule it is, each of the fields. Below one of several items it stops at the first value where more than one part decided.
   A text or a call that is wrong by itself, and not only by the one name or argument in it, is where the error is:
   in `"far too long a text {Int.n}"` the text is too long, not `Int.n`. Only where a field or an item of that argument decided is it there.
4. *Several places.* The error is at the one deepest in lists, and of those at the last one written; the others are in `related`
   (§10.1), with the message `together with this`.
5. *With an example.* An error in a function, a command, a constructor, a lambda or a rule is found with values that break it
   (`found`, §7.19.3). The body is run on those: what it is given is what the example says, and
   the first place that comes to the rule with a false answer is the one that is read. What a parameter holds is not written in the body, so it is pointed at where
   it is read: `scale` in `scale with { ... }`. So is what a name was set to, except an item or a field that is written there: `let ranges := [ ... ]`
   and then `ranges := ranges` points into the list, and an item that `ranges := ranges |> append(...)` put there is one of its items. Where all the places are in what names were set to, the place where the rule is checked is in `related` too, `the rule is asked here`.
   What is not known in the run (a value a store or the user gives) decides nothing; where a test is not known, the run goes the way that comes to the rule.
6. *What is asked.* What a call needs is asked of its arguments, so the error is at those, also where the constructor or action that is called needs it for a
   call of its own; what the rule itself writes, as the 100 of `amount < 100`, is no part of the call. So it is for what a line never has (§7.64.6), which any run that comes there shows. A refinement that the items of a list become is asked of each item. A promise (`ensures`) is asked of what is returned: the error is there, with the name of the promise in `related` as `promised here`.
7. *After a change.* An invariant that an action or a constructor breaks (§7.44.4, §7.8), and one that does not hold where an action calls another
   (§7.13.5), is asked of the aggregate as it is there. What was in it before is not written in the action, so the error is at what the action changes: what is given to a field
   or a state, the entity or the item that is appended, or the `remove` or the deletion that takes one away. Of what was set more than once it is the
   last. An `if` around the change is not shown, since the change is what breaks the rule, unless the change says nothing itself. What a called action changes counts as changed by the call, so it is at what the call is given, or at the call where that is not what breaks the rule. Two entities with one identity are both shown.
8. *Not known.* Where the run cannot tell (the errors of one body together take more than 50 million steps, it nests more than 10,000 deep, or it reads something it does not follow), the error is where the rule
   is checked: the value that is made, the call, or the name of the action or the constructor. This only places an error: whether there is one, and what
   it says, never depends on it.

```
function scale(most: Int): Scale {
    let ranges := [
        Range {
            from := 1
            to := 5
        },
        Range {
            from := 6
            to := 9
        }
    ]
    return Scale {
        ranges := ranges
        most := 7
    }
}
```

```
scale.function.Int.entia:9:19: error[E0310] the invariant `atMost` of `Scale` does not hold here
    scale.function.Int.entia:14:17: together with this
```

```
action Plan.replace(n: Int) {
    self.steps := [
        Step {
            from := 1
            to := 2
        },
        Step {
            from := 3
            to := n
        }
    ]
}
```

```
Plan.replace.action.entia:7:9: error[E0310] the invariant `forward` of `Plan` does not hold after `Plan.replace` when ...
```

Limits there will always be: an `E0311` has no
values that break the rule, so it stays where the rule is checked; and a run ends at the first rule that is false, so of several mistakes that one rule
finds one after another the first is reported.

## 11. The run form and the state checker

The compiler turns an accepted program into its **run form**: the same
program with every name an index, every literal typed, and one language
for every body. The code generator compiles it (§12.5), the prover proves
it (§7.19, §7.44), the state checker follows it (§11.2), and the Lean
reference runs, types and checks it (§12.7). There is no second form for
actions, and no second one for what is proved of them.

11.1 **One body.** A function, a command, a constructor, an action and a
deletion are each a `Function`: parameters, a result type and a body of
the same statements (`FnStmt`) over the same expressions (`Expr`). They
differ only in what their statements may do (§7.12.11):

- An **action** and a **deletion** take the aggregate, or the entity, as
  parameter 0 and the declared parameters after it. An action's first
  statement puts parameter 0 in let slot 0, **the aggregate now**. Every
  change is a `Let` of slot 0 whose value is the aggregate now with one
  part made new (`EntityWith`, `EntityMove`), so every line reads what the
  lines above it made. It returns slot 0. A deletion only checks.
- A **constructor** returns a new `Entity` with its fields and start
  states; a draft is one that leaves the identity out (§7.34.2).
- What a body needs (§7.15.1) is a `Check`, a condition that is proved: each
  rule of `requires`, that a state is set from one with a transition to it, that an entity that is looked
  up is there, or, with the expression `Distinct`, that no two entities of one
  type in what
  was just made (an append, a constructor's value) have one identity. A
  line that reads `list[identity]` has a `Check` in front of it for each
  one, with the conditions under which it is read. The
  generated code has nothing for either. In the Lean reference a `Check`
  that is false is no failure but the error `unproved`, which no accepted
  program gives. What a constructor needs that a body calls is a `Check` of its
  own, whose condition calls a function that says whether that need holds of
  the arguments; these functions come last and no run calls them.
- An entity named by its identity, `self.lines[line]`, is found once per
  statement: `ListFind` in a slot, a `Check` that it is there, and then
  `ListUpdate` or `ListRemoveAt` at that position, at any depth.
- What §7.17.3 says of the order is set here, so that every reader of the run
  form has it alike: the parts of an expression of the run form are worked out
  in the order they stand in it, and `Once` works `of` out before the parts of
  `item`, which read it. It is used only where the order written is another
  than that of the form (the fields of a `Record`) or one part is read more than
  once (`IsCase` of two cases). A part that calls nothing and has no arithmetic
  stands where it is read.
- `for each line in self.lines` is a `For` over the positions of the list, from
  0 to its count less one, and `line` is `ListAt` of the list now at the
  position of the round.
- A call of an action from another one is its body in the caller's (§7.13.3), its
  parameters in slots of their own, then a `Check` for each invariant
  (§7.13.5).

11.2 **The state checker.** What §7.4–§7.9 say of states is found by
running the bodies themselves, with values of which only the states are
known. There is no translation into another machine first.

*What is known.* One thing is followed, the **root**: an aggregate, or one
entity of it. Of the root the checker knows, for the question it answers (§7.14.7), the state of every dimension the question depends on
and, per owned list it depends on and combination of states, a set of numbers that says how many entities may
be there: none, one, more (§7.14.7). Of any other value it knows a `Bool` or an
`Int` it can work out, that it is the root, that it is an entity in given
states, the position of an entity followed one by one, or that it was
**made outside** the root, so that every entity in it is as a constructor
made it. Otherwise it knows nothing.

*Running a body.* A statement is run on what is known and gives every way
it may go on. An `if` whose condition is not known goes both ways, and in
each the part of the condition that is about states is known from then on.
A `Check` goes on where its rules may be true. A state or a list that is set, an
appended, changed or removed entity change what is known exactly as they
change the root. A position looked up by an identity takes, one after the
other, an entity of every combination the list has. A loop over an owned
list takes each entity once; any other loop runs until a round gives
nothing new. A call of `all` or `any` of the standard library on an owned
list reads the numbers; where they do not say, the state is split in one with none there and
one with some, for that combination alone. The function is recognised by its body, not by its name. A
change of an owned list the checker does not know is refused, never passed
over.

*The states an aggregate can be in.* It starts as each constructor makes
it (in every combination of its `start` states when it has none), with its
owned lists as the constructor fills them. Every action is run from every
state found, until no new one is found or the program is given up
(§7.14.7). What was found before it was given up is found all the same (§7.9). A state that another one found covers is not new, and two that differ in one number
become one. An invariant without data that is false in one of them has a run
to show if its proof fails (§7.8); a state no aggregate is in is
`W0301`, an action that ends well from none of them `W0302`.

*The entities.* An entity of an owned list, at any depth, is followed the
same way: the body of each action is rewritten so that **one** entity of
the aggregate, the one with given identities along a path of owned lists,
has a slot of its own, and the rewritten body is run with that entity as
the root, beside the states of the aggregate. It may not be there yet, or
no longer. Only an entity that owns lists needs this: of any other the numbers of the
list it is in say as much.

*A run to try.* For a rule that is false in a state found, the calls that lead there
are kept, by their names, one per rule and last call; the prover looks for arguments with which they are
a run that breaks the rule (§7.8).

It is `states.rs`, `asked.rs` (what a question depends on), `counts.rs`, `track.rs` and `model.rs` in
`crates/entia_check/src`. **[Lean: none,** an exception to
"Lean for everything" (2026-12-25). Until then the checker was written a second time in Lean and proved to leave no state
out. That mattered while the proofs assumed the states it found. Since the proofs assume only the invariants that
are written (§7.8), a mistake in it can lose a warning, give a wrong one or lose a run to show, and accept
nothing that is wrong. What is shown is checked instead: every run by the solver before it is
shown, and in the tests by the Lean executor (§7.8), and every warning against the runs of random programs
(`run_differential.rs`). What the *proofs* take of entities that are made outside an aggregate (§7.14.3) is
proved in Lean, in `proofs/Entia/Core/Outside.lean` (`outside_eval`, `call_outside`, `Program.made_outside`): a
value made outside an aggregate has only entities in states they may start in.]

11.3 **What the run form is made of.** `entia core <dir>` prints the run form of an
accepted program as JSON (exit 0), or the diagnostics as text (exit 1):
an object with `values`, `choices`, `entities`, `aggregates`, `functions`,
`commands`, `invariants`, `refinements`, `members` and `bodies`, where `choices`, `commands`,
`invariants`, `refinements`, `members` and `bodies` are there only when there are any. The
declarations of each are in path order; the shapes (§7.18) follow the
values, so that a ValueIndex can name one. Indices are from 0. It is
defined in `crates/entia_check/src/run.rs` (Rust, which writes it) and in
`proofs/Entia/Core/Eval.lean` (Lean, which says what it means).

```
Type      ::= bool | int | decimal | string | date | instant
            | list Type | option Type | valueRef Name | choice Name
            | entityRef Name | aggregate Name
            | unidentified Name | deleted Name          -- §7.34.2, §7.28.3
Field     ::= (name, type : Type)
ValueDecl ::= (name, fields : [Field])
Choice    ::= (name, cases : [Type])                    -- §7.29.8
State     ::= (name, fields : [Field])
Dimension ::= (name, states : [State])                  -- its first state is the one it starts in when none is said
EntityDecl::= (name, fields : [Field], key : FieldIndex, dims : [Dimension], starts : [[StateIndex]])
Aggregate ::= (name, fields : [Field], key : FieldIndex, dims : [Dimension], lists : [FieldIndex])
Invariant ::= (value : ValueIndex, name, expr : Expr)   -- of a value, §7.19.1; Param k is its field k
            | (value : RefinementIndex, refinement : true, name, expr : Expr)   -- of a refinement, §7.23; Param 0 is the value
Refinement::= (name, base : Type)
Members   ::= (name, fields : [Type], states? : [[[Type]]])     -- §7.37.1: the types inside a value, a choice (its cases), an
                                                        -- entity or an aggregate, with their refinements; per dimension and state
Bodies    ::= (owner : Name, lists : [FieldIndex],      -- of an aggregate or an entity; its owned lists
               creates, drafts : [FunctionIndex],      -- drafts: those that leave the identity out
               actions, deletions : [Function],
               invariants : [(name, expr : Expr, data : Bool)])   -- Param 0 is the aggregate or the entity;
                                                        -- data: it reads data, so it is proved (§7.44), not followed (§11.2)
Function  ::= (name, params : [Field], result : Type, requires : [(name, expr : Expr)],
               standard? : Path,                        -- the file, for a function of the standard library
               letTypes : [Type], body : [FnStmt], commits : [Name])   -- commits: §7.32.2, only for a command
Command   ::= (name, params : [BoundaryParam], uses : [Name], letTypes : [Type], body : [FnStmt])   -- §7.26
BoundaryParam ::= (name, type, checked : Type, typeName : Name, unreadable? : Name)
                                                        -- checked: with its refinements, whose rules it must keep (§7.37.1);
                                                        -- unreadable: what a word that is no value of the type breaks
                                                        -- §7.26.6; without it only another command can give it (§7.52.1)

FnStmt    ::= Let (slot : LetIndex, value : Expr)       -- a `let`, a `var`, an assignment, a change
            | For (slot : LetIndex, from, to : Expr, invariants : [(name, expr : Expr)], body : [FnStmt])
            | If (cond : Expr, then, otherwise : [FnStmt])
            | Match (of : Expr, arms : [[FnStmt]])      -- `when`, one block per case (§7.29.5)
            | Return Expr
            | Check (cond : Expr)                       -- proved to be true (above)
            -- only in a command:
            | Write Expr | Ask (slot, question : Expr) | Stop | Defer FnStmt | Repeat [FnStmt]
            | Command (slot?, command : Name, args : [Expr])            -- §7.52
            | Make (slot, value : Expr)                 -- a `let` that holds a new aggregate, §7.16.2
            | Act (slot, aggregate, action : Name, args : [Expr])       -- an action or a deletion, on the aggregate in slot
            | Identify (slot, source, aggregate, identity : Expr)       -- withIdentity, §7.34.7
            | Store (store, op : insert | assign | get | exists | all | delete, slot, aggregate, id? : Expr)    -- §7.28.3

Expr      ::= Bool b | Int n | Text s | Dec s           -- Text: a String, Date or Instant; Dec: its digits as written
            | None (of : Type) | Some Expr | List (element : Type, items : [Expr])
            | Record (value : ValueIndex, fields : [Expr]) | With (base : Expr, value, fields : [(FieldIndex, Expr)])
            | Field (of : Expr, value, field : FieldIndex)
            | Shape (of : Expr, shape : ValueIndex, fields : [FieldIndex])      -- §7.18.5
            | Case (choice, case, of : Expr) | IsCase (choice, case, of : Expr) | CaseOf (of : Expr, case)         -- §7.29
            | At (site, of : Expr)                      -- means `of`; a place where something is proved (§7.19.3)
            | Param ParamIndex | Let LetIndex | Call (function : FunctionIndex, args : [Expr])
            | Neg (dec, of : Expr) | Arith (op : add | sub | mul, dec, left, right : Expr)
            | Order (op : lt | le | gt | ge, dec, left, right : Expr)
            | TextBefore (instant, left, right : Expr)  -- `<` of texts and dates, or of instants, §7.17.7
            | Equal (ty : Type, left, right : Expr)
            | Not Expr | And (left, right : Expr) | Or (left, right : Expr) | Implies (left, right : Expr)
            | Choose (cond, then, otherwise : Expr)
            | Length Expr | Trim Expr | Join [Expr] | IsInt Expr | ToInt Expr | Remainder (left, right : Expr)
            | IsNone Expr | Distinct (entity : Name, of : Expr) | Held Expr | Else (of, otherwise : Expr, keep : Bool)
            | ListCount Expr | ListAt (element : Type, of, position : Expr) | ListAppend (element : Type, of, item : Expr)
            | ListMap (from, to : Type, of, item : Expr)          -- §7.63.4: `item` reads one of `of` as parameter 0
            | ListFind (of : Expr, element : Type, field : FieldIndex | null, key : Expr)
                                                        -- the first item whose `field` (null: the item itself) is key; -1: none
            | ListUpdate (of, position, item : Expr)    -- in item, Param 0 is the old item, the others one further on
            | ListRemoveAt (of, position : Expr)
            | Once (ty : Type, of, item : Expr)         -- of worked out once; in item, Param 0 is it, the others one further on
            | Entity (entity : Name, fields : [Expr], start : [(StateIndex, [Expr])])
            | AggregateField (of : Expr, aggregate, field) | EntityField (of : Expr, entity, field)
            | EntityState (of : Expr, entity, dim)      -- the state it is in, as a number
            | StateField (of : Expr, entity, dim, state, index)     -- §7.12.12, read only where it is in that state
            | EntityWith (of : Expr, entity, fields : [(FieldIndex, Expr)])
            | EntityMove (of : Expr, entity, dim, target : StateIndex, fields : [Expr])
```

An entity and an aggregate are read and changed by the same expressions.
`Let` slots are numbered in the order the names are written; an assignment
is a `Let` of the slot of its `var`. In JSON an expression or a statement
is an object with one member, its name in camel case, and the members
above; `Bool`, `Int`, `Param` and `Let` hold the number itself. What a run
is proved to do and what only the prover reads (the places
of the source) is not printed. The types are without their refinements but in
`refinements` and `members`, where a type that is a refinement is `{ "refined": name }`.

An **action** in the run form, `quantity := quantity` on a line it names:

```entia
action Order.changeQuantity(line: OrderLine.identity, quantity: Int) {
    self.lines[line].quantity := quantity
}
```

is `let 0 = param 0`, `let 1 = listFind(lines of let 0, line)`, a check
that `let 1 >= 0`, `let 0 = let 0 with lines = listUpdate(lines
of let 0, let 1, item with quantity = quantity)`, `return let 0`.

11.4 (Another checker beside the compiler's, `--model-checker`, is gone since 2026-12-25; §11.2.)

11.5 **The proofs read the run form too.** An invariant is
proved of the body of each constructor and of each change action (§7.44.3):
no obligation is written down in the run form, because the body, the
invariants and the types say it all.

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
work goes on: `Checking`, `Checking the states`,
`Checking that the rules can be kept`, `Working out the constants`,
`Proving 12 of 40` (the declarations whose proofs are done, of all), `Re-checking the proofs with Lean` (`--certify`), `Compiling`,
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

- A call of a constructor runs it as the function it is (§7.25.4): its values,
  then the aggregate or the entity is
  made with every field, the identity among them, and every dimension in
  the start state the constructor names (§7.54.4). An `Overflow` ends the
  command.
- `let x := value` of a new aggregate works
  the value out and holds it.
- `x.name(args)` runs the action on the aggregate `x` holds (§12.3). When
  it succeeds, its result replaces the aggregate, or, for a deletion,
  the aggregate is gone.

Each `let` that holds a new aggregate a constructor made, and each call of an
action or a deletion, of the command or of
a command it calls (§7.52), is a **step**, numbered from 1 in the order
the steps run. A constructor's call inside a larger expression is none:
`[Order.create("A-1", 5), makeOrder("A-2")]` has the one step of `makeOrder`. (Until 2026-12-24 each constructor's call was one, an entity's
too.) When a step fails, the command ends at once, its result is
`failed`, and **nothing is kept**: a command is all or nothing; nothing
is stored and no deferred call runs (§7.32.3).

12.3 **Running an action** (refines §7.12.5, §7.14, §7.15). An action is a
function from the aggregate `a` it is called on and its arguments to the
aggregate after it. It runs as a function body does (§12.8), with `a` in a
slot of its own that every change sets anew. That its rules hold on `a`,
that a state is set from one with a transition to it, that `list[k]` names an entity
and that what is appended is new is proved (§7.15.1): nothing of it is
tested here, nor worked out, so a rule whose numbers grow past the
largest `Int` on the way (`requires { more: n + 1 > n }`) ends no run. The
Lean reference does work it out, to show a wrong proof. Where a limit of
the machine keeps it from that and the statements after it end with a limit too, as
where they work out the same number, the run ends so. Otherwise it does not say how the run ends:
`entia-ref run` stops with exit code 2 (the error `unchecked`). Only `Overflow` and `TooDeep` can end it, and `a` is then what
the caller still has:

1. Its statements run in order. Below, "now" is the aggregate as the
   statements before left it.
   - `f := e` sets the field to `e`; when `f` is an `Option<T>` and `e` a
     `T`, the option holds it. `f.append(e)` adds `e` at the end of the
     list. `f.remove(e)` removes the first element equal to `e` (§12.3.1);
     when no element is equal, the list stays as it is.
   - `d := T { ... }`: the fields in the braces are worked out, then `d`
     becomes `T` with them (§7.12.3).
   - `list[k]`, at any depth: the entity the list has now with identity
     `k`.
   - `list.append(e)`: `e` is added at the end.
   - `list[k].d()`: the body of the deletion `d` runs for that entity; then
     the entity is removed and the others keep their order.
   - `for each x in list`: the rounds of §7.17.2 over the positions the
     list has when the loop starts; after each, the list has `x` as the
     round left it at that position.
   - A call of another action runs its statements on the aggregate now,
     and gives the aggregate it left.
2. The result replaces `a`.

This section is `runAction` in
`proofs/Entia/Core/Body.lean`: the body of the run form (§11.1) run by
`evalBlock`, the evaluator of every function. A `Check` that is false is the error `unproved`, and so is, right where it is made, an aggregate or an
entity in which two
entities of one type have one identity (`Distinct`,
§11.1). An action has no
executor of its own. What is proved of it, all without `sorry`:

- `fail_unchanged` (`proofs/Entia/Core/Commands.lean`): when a command's
  body fails, its run ends with that failure and nothing else: no
  aggregate is kept and no deferred write happens; `fail_unchanged_act`:
  an action that fails gives its failure to the statement and no let
  slots; `result_unchanged` and `resultOf_failed`: the aggregates of the
  result (§12.4, `runResult`) are none when the run did not end well.
- `eval_sound`, `block_sound` (`proofs/Entia/Core/Types.lean`): a
  well-typed body never gets stuck, and what it returns has its type, so a
  successful action leaves every field and every state's fields with
  values of their types (`Program.Runs.hasTy`).
- `check_ok`: a body that goes on after a `Check` found it true, so an
  aggregate that a constructor or an append made has no
  two entities of one type with the same identity, at any depth.
- Of the state checker (§11.2) nothing is stated: no program is accepted or refused by it (§7.8).

12.3.1 **Equality.** `Bool` and `Int` are equal by value; `String`, `Date`
and `Instant` by their text; `Decimal` by numeric value (`12.50` equals
`12.5`, though a text shows each as it is written, §7.30.5); a value when all its fields are equal; lists element by element;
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
- `failure`, only when failed: `{ "step", "action", "name", "fields" }`: for a
  step that overflowed, its number (§12.2) and its name: the action's
  (`Order.ship`), or of a `let` the function its value calls (`Order.create`,
  `draft`), `let` when the value is no call; then the failure's name and its
  payload
  (`fields` is absent when the failure has none; one that is an enumeration
  or refines a built-in type has `value` instead, §7.60.6). A failure that is a value (§7.60.6), and
  `Overflow` in an expression, have no `step` and `action`.
- `trace`, only with `--trace`: one object per step that ran, `{ "step",
  "action", "aggregate" }` with the aggregate as it is after the step, or `{
  "step", "action", "deleted": identity }` for a deletion,
  with the identity of the aggregate that is gone. A failed command keeps
  the trace up to the failing step.
- `aggregates`: every aggregate the run made that no store was given and
  that was not deleted, in the order they were made, each as it is now
  (§12.4.1). Empty when the command failed.

The result is printed when the command failed, when `aggregates` is not
empty, or with `--trace` (§7.26.6). A command that ended well, made no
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

12.4.1 **What a run made (2026-12-25).** A run makes an aggregate where a
constructor gives it, wherever that call is written: in a `let`, a `var`, a
list, an `Option` or a choice, an argument, a condition, a lambda, a loop at
any depth, a function, an action's body, and in every command the run calls
(§7.52). A constant holds none (§7.42.2). So:

- What holds the aggregate afterwards does not matter, nor does whether
  anything does: one of an earlier round, one in a list, one that a called
  command made and kept to itself and one that was made only to read
  something of it (`Order.create("A-1", 5).total`) are all in the result.
- It is one aggregate however many names hold it, and the result has it once,
  as the last change left it: `order.confirm()` changes it, whichever name it
  is called on (§7.28.2). One that `withIdentity` gave an identity (§7.34.7)
  is shown with it; an `Unidentified<...>` without, by the name of its
  aggregate.
- An aggregate that was given to a store's `insert` or `save`, or deleted, is not in it.
  One whose `insert` or `save` failed after `try` is: no store has it. Nor is one that a store gave
  (`FileDb.get`): the run did not make it.
- A command that failed after `try` made nothing, and what it changed or
  deleted is as before the call (§7.60.5). Its arguments were made before the
  call, by the command that calls it, and stay.
- An `Order { ... }` in a constructor's body is not made by being written:
  the constructor makes the one it returns, whose rules are proved
  (§7.15.1).
- What is worked out only to check something makes nothing: the rules of an
  argument (§7.26.6), of what a store gives (§7.28.6), and `requires`,
  `ensures` and invariants, which no run works out.

```entia
command demo() {
    for each step in 1 to 2 {
        let order := Order.create(step, 10)
        order.add(step)
    }
    let more := [Order.create(3, 10), Order.create(4, 10)]
}
```

gives the four orders 1, 2, 3 and 4, the first two as `add` left them. (Until
2026-12-25 the result had only what a `let` of the command held at the end:
here order 2.)

**[Lean:** `resultOf` and `runResult`
(`proofs/Entia/Core/Commands.lean`): the aggregates kept by
`Entia.Run.Keeping` while the run evaluates. An aggregate has a number from
the moment its constructor gives it (`made`, `Value.entity`, which no program
reads); its actions keep it, so what is kept under the number is what the last
one left (`isNow`), and a deletion leaves none. Proved, without `sorry`:
`callFn_keeping` (`proofs/Entia/Core/Keeping.lean`): a function gives the same
value whether what it makes is kept or not, so what is proved of functions
holds of what a run computes; `made_new`: a constructor's aggregate is kept as
it is, after those made before it; `cmdAt_undone`: after a command that failed,
what is kept is what was before it; `result_unchanged` and `resultOf_failed`: none when
the command did not end well.**]**

12.5 **The compiled module.** One WebAssembly module per program, using
the garbage collection proposal (struct and array types); it imports only
the host functions of the effects its commands use (§7.26.6). It exports
its memory as `$memory` (no command can have that name) and, per command, a
function with the command's name of type `(trace: i32) -> i32`. Calling it
runs the command and returns 0 when there is nothing to print (§12.4), and
otherwise the length in bytes of the UTF-8 JSON result, which then lies in
the memory from address 0. Each
call is a fresh run. The module holds only the functions that its exports
use, through any number of calls. `entia run` makes one that exports
only what it runs, and working out the constants (§7.42.6) one that exports
only those, so machine code is made only for what a run uses; what the run
gives is the same. The program is checked whole either way.

How Entia data is represented (not normative for hosts, which see only
the JSON):

| Entia | WebAssembly |
|---|---|
| `Bool` | `i32` |
| `Int` | `i64` (a reference or an identity is its base) |
| `String`, `Decimal`, `Date`, `Instant` | `(ref $bytes)`, an `array (mut i8)` of UTF-8 text |
| a value | a struct with one immutable field per field |
| an aggregate | a struct: the fields, one reference per dimension, and its number among those the run made (§12.4.1), 0 for one a store gave |
| an entity | a struct: the fields, one reference per dimension |
| a dimension | an empty struct type with one final subtype per state, which holds that state's fields; `is` is `ref.test` |
| `List<T>` | an array of `T` (never changed after it is built) |
| `Option<T>` | a nullable reference to `T`; for `Bool`, `Int` and a nested option, a nullable reference to a box |

An action or deletion is a function from the aggregate and the
arguments to the new aggregate or null (a deletion: to 1 or 0); a
constructor a function from the arguments to the aggregate. Nothing is
changed in place: an action builds new structs and arrays, so a failed
action leaves no trace. (Only an aggregate's number is set once, when its
constructor gives it. The module keeps a table from the number to the
aggregate as it is now, which is where the result is written from; a call after
`try` that fails sets back what it changed there.) The failure is left in a global. The JSON text is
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
--folder <dir> [--arguments <argument>...]` gets, as the first line of its stdin, the
run form (§11.3) as compact JSON, and the rest of its stdin is what the
command reads; it writes to stdout as the console host does (§7.26.6),
the result included, and exits with 0 when the command ended and 1 when
it failed. `entia` copies its own stdin to the executor's as it comes
and takes over its exit code. `proofs/Main.lean` (`entia-ref run`) is the
reference executor: it runs `Entia.Effects.runResult` (the command's
run, `runCommand`, and which aggregates its result names, §12.4.1) with the
operations on its own terminal and the statements about aggregates and
entities, and the operations of stores, of `Entia.Run.aggRun` (`proofs/Entia/Core/Commands.lean`, on
top of `runAction` and `evalBlock`, §12.3); `FileDb` keeps its file in the
folder given (§7.28.6). Reading the text of JSON and printing (the
trace) are not part of the verified definitions. Every command runs so. A function without
parameters runs as `<command> run <name>` (§12.8).

With `entia --audit --executor ...` the executor is started with `--audit`
before `run`, and also checks the program and the run. Before the run:
every function, command, constructor, action and deletion is well-typed by
the rules proved sound (§12.8), and what a command keeps in a new `let` is made outside an aggregate, as the
theorem about it asks (`Program.made_outside`, §7.14.3); and commands name the
effects they use (`wellUsed`, §7.28.8). During it: every invariant of every
aggregate that a statement about aggregates or a store leaves (a `let` of a new one, an
action, `withIdentity`, `insert`, `get`) and of every one in the
result, and of every entity in it at any depth, on states and on data, is true. Of an `Unidentified<...>` those that read its
identity are left out, also through a function: they are checked where it gets one. A run that contradicts one of these prints
what it found on stderr and exits with 3.

The conformance suite runs every run case on both executors, with the
audit; `crates/entia_cli/tests/run_differential.rs` does the same for
random programs and commands, `store_differential.rs` for the cases with a
store on a `db.json` changed at random, its text included, and `state_differential.rs` runs every run that an error of a
random program shows.

12.8 **Running a function (X1).** `entia run [<dir>] <name>` also takes
the name of a function without parameters or of a constant (§7.42.6); commands, functions and
constants on their own share one set of names (§7.17.1). Without a name, the list that is printed names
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
- `<` of two texts, dates or instants compares their characters
  (§7.17.7) and never fails.
- `=` is §12.3.1 and `/=` its negation.
- `a and b` is false when `a` is false, otherwise `b`; `a or b` is true
  when `a` is true, otherwise `b`; `a implies b` is true when `a` is false,
  otherwise `b`. The right side is not evaluated when the left side
  decides.
- A call evaluates its arguments and then the function's body with them.
  Calls nest at most 1000 deep, the function that is run being the
  first: a call that would be the 1001st fails with `TooDeep` (X4).
- A value may contain itself (§7.65) to any depth that the machine can follow. Two values are compared, and one is written,
  read or given to a store, by going into it part by part; one that nests too deep for that ends the run with `TooDeep` too.
  At least 10,000 values inside one another are not. (Before 2026-12-29 the run stopped with an error of the machine.)
  `entia run` prints lists and objects that are more than 2,000 levels deep on one line, as `--compact` does.
- What is certain to fail so on every run is refused before it runs (§7.62).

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
type or fails with `Overflow`, `TooDeep`, `Unproved` or, in an action's
body, `Unchecked` (§12.3); it never gets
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

