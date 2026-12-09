# Refinements

A refinement is a value that *is* another one with rules added
(SPEC.md §7.23).

- `PositiveInt` is an `Int` above 0, `ShortText` a `String` of at most 20
  characters (`length` comes from the standard library).
- `makeLine` turns a plain `String` and `Int` into them; its `requires` is
  what makes that provable. Without it the build fails, naming the rule
  that may not hold.
- `twice` doubles a quantity: `item.quantity * 2` is an `Int`, and the
  prover shows it is still above 0.

```
entia run main
```

gives `12`.
