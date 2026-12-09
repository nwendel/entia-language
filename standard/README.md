# The standard library

Everything Entia provides, written in Entia (SPEC.md §7.21). These files
are built into the `entia` tool; a program never names this folder.

A declaration that starts with `intrinsic` is provided by the compiler:
its braces are empty because there is nothing to write there. Only this
folder may use the word.

So far it holds the built-in types that take no type argument and the
operators on them. `=` and `<>`, `List` and `Option` need stand-in types
and come later (PLAN.md X8).

The compiler has a test that these files and what it provides are the
same, in both directions. It does not yet read the files to check a
program; that also comes with X8.
