# The standard library

Everything Entia provides, written in Entia (SPEC.md §7.21). These files
are built into the `entia` tool; a program never names this folder.

A declaration that starts with `intrinsic` is provided by the compiler:
its braces are empty because there is nothing to write there. Only this
folder may use the word.

A declaration without `intrinsic` is plain Entia built on the others:
`<>` (`notEqual.operator.Item.Item.entia`), which is `not (a = b)`, the shape
`Ordered`, and `>`, `<=` and `>=` for every type that fits it
(`greaterThan.operator.Item.Item.entia`: `b < a`).

What is here:

- the types `Bool`, `Int`, `Decimal`, `String`, `Date`, `Instant`;
- `List` and `Option`, which take a type (`intrinsic type`);
- the operators on `Int`, `Decimal` and `Bool`, one file each, named as
  in a program (`plus.operator.Int.Int.entia`);
- `=` and `<>` for every value, written with a type parameter (`Item`);
- the shape `Ordered` (anything with `<`), and `>`, `<=`, `>=` written
  once for it (SPEC.md §7.24.4). `Int` and `Decimal` keep their own
  intrinsic ones, which the compiler's tests prove equal to these;
- the function `length(text: String): Int`, the number of characters
  (SPEC.md §7.23.7).

The compiler has a test that these files and what it provides are the
same, in both directions, and that the body of `<>` is what it makes of
`a <> b`. It does not read the files when it checks or runs your
program: it uses its own table, which that test keeps equal to them.
