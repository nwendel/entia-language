# The standard library

Everything Entia provides, written in Entia (SPEC.md §7.21). These files
are built into the `entia` tool; a program never names this folder.

A declaration that starts with `intrinsic` is provided by the compiler:
its braces are empty because there is nothing to write there. Only this
folder may use the word.

A declaration without `intrinsic` is plain Entia built on the others:
`/=` (`notEqual.operator.Item.Item.entia`), which is `not (a = b)`, the shape
`Ordered`, and `>`, `<=` and `>=` for every type that fits it
(`greaterThan.operator.Item.Item.entia`: `b < a`).

Folders (SPEC.md §7.21.0): the basics stand here at the top, imported as
`import standard { ... }`: `Bool`, `Int`, `Decimal`, `String`, `Option`,
`Primitive`, `Ordered`, `Addable`, `constantsOf`, the shapes `Type` and `Value`
(SPEC.md §7.21.6), their operators and constants, and the
operators written once for any type. The rest is in a folder by topic,
imported by its path (`import standard.text { ... }`):

- `collections`: `List` and the list functions;
- `text`: `length`, `trim`, `isInt`, `toInt`, `TrimmedNotEmptyString`,
  the `StructuredString` values;
- `time`: `Date`, `Instant` and their `<`;
- `entities`: `Identity`, `Unidentified`, `Deleted`, `withIdentity`, and the shapes
  `Entity` and `Aggregate`;
- `console`: the effect `Console`;
- `failures`: the values the operations can fail with (`EndOfInput`,
  `NotFound`, `AlreadyStored`, `BrokenInvariant` with its `BrokenRule`s),
  and `Done`, what `try` gives for a call that gives nothing;
- `storage`: the effects `FileDb` and `MemoryDb`.

What is here:

- the types `Bool`, `Int`, `Decimal`, `String`, `Date`, `Instant`;
- `List` and `Option`, which take a type (`intrinsic type`);
- the operators on `Int`, `Decimal` and `Bool`, one file each, named as
  in a program (`plus.operator.Int.Int.entia`);
- `=` and `/=` for every value, written with a type parameter (`Item`);
- the constants `Int.zero` and `Decimal.zero` and the shape `Addable`
  (anything with `+` and a constant `zero`), written in Entia (SPEC.md
  §7.42.7);
- the function `constantsOf()`, every constant of the type its place
  asks for (`let languages: List<Language> := constantsOf()`, SPEC.md
  §7.42.9): intrinsic, since the compiler fills in the list for each
  type (flagged as compiler magic, provisional);
- the shape `Ordered` (anything with `<`), and `>`, `<=`, `>=` written
  once for it: `a > b` is `b < a` for whatever operands that has a meaning
  (SPEC.md §7.24.4). `Int` and `Decimal` keep their own
  intrinsic ones, which the compiler's tests prove equal to these;
- the function `length(text: String): Int`, the number of characters
  (SPEC.md §7.23.7);
- the function `trim(text: String): String`, the text without spaces,
  tabs and line breaks at its ends (SPEC.md §7.23.8);
- the functions of every list, `count(items)`, `at(items, position)` and
  `append(items, item)` (SPEC.md §7.40): the built-in core that the
  other list functions are to be written with, in Entia;
- the list functions `where`, `select`, `any`, `all`, `sum`, `min`,
  `max`, `minOrNone`, `maxOrNone`, `orderBy`, `contains`, `count` with a
  test, `firstOrNone`, `first` and `take` (SPEC.md §7.41, §7.43.6, §7.46.22), written in Entia with those three and a
  parameter that takes a function: a program has them as if they were
  its own files;
- `countBy(items, of)` and the value `Counted<Key>` (`key`, `count`) it
  gives one of for each key (SPEC.md §7.41.5), written in Entia;
- `areUnique(items, of)`: whether no two items give the same key (SPEC.md
  §7.41.5), written in Entia: `questions |> areUnique(lambda question =>
  question.key)`;
- `allPaired(items, others, test)`: whether two lists have as many items
  and `test` holds for the items at each position (SPEC.md §7.41.6),
  written in Entia;
- the value `TrimmedNotEmptyString`, a `String` with at least one
  character and nothing to trim, the first value written in Entia: a
  program has it as if it were one of its own files (SPEC.md §7.21.5);
- `StructuredString` (`String and StructuredStringTemplate`), with
  `StructuredStringTemplate`, `StructuredStringPlaceholder` and the choice
  `Primitive` (`String or Int or Decimal or Bool or Date or Instant`): what a text with `{names}` inside
  is (SPEC.md §7.31.7). Plain Entia, nothing intrinsic.

Intrinsic for now: `length`, `trim` and `<` on `String`, `Date` and
`Instant` (SPEC.md §7.17.7) are `intrinsic` only because a text cannot yet be cut or indexed in Entia. Once it can, they are to be
rewritten here in Entia, and the intrinsic core gets smaller. Every
intrinsic is to be reviewed when the language is more complete (Niklas,
2026-12-13): a new one is a last resort. `any` and `all` are not
intrinsic: the proofs read their loops (SPEC.md §7.43.5).

The compiler has a test that these files and what it provides are the
same, in both directions, and that the body of `/=` is what it makes of
`a /= b`. It does not read the files when it checks or runs your
program: it uses its own table, which that test keeps equal to them.
