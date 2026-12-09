# Ordered

Shapes that ask for operators and functions (SPEC.md §7.24).

- `Weight` declares only `<`. That makes it fit `Ordered` of the standard
  library, so it has `<=` and `>=` too.
- `greaterThan.operator.Weight.Weight.entia` writes `>` out anyway. It is used for
  `Weight`, and it is proved to give what `standard` gives (`b < a`).
  Change its body to `a.grams >= b.grams` and `entia check` says where
  the two differ.
- `largest<Item: Ordered>` works for `Weight`, `Int` and `Decimal`.
- `describe` is two functions, one for `Weight` and one for `Int`; the
  shape `Described` asks for it, and `label<Item: Described>` calls the
  right one.

```
entia run main
```

gives `"a weight"`.
