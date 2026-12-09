# Stand-in types

Functions written for types they do not name (SPEC.md §7.22).

- `pick<Item: Type>` returns one of two of any type.
- `same<Item: Value>` compares two values of one type; `Value` is what
  allows `=`.
- `pair<Item: Type>` builds a list and calls `pick`.
- `repeat<Item: Type>` has a `requires` and calls itself; both are proved
  for every type.

```
entia run main
```

gives `27`.
