# Operators on your own values

`Money` gets `+`, `*` and `<` (SPEC.md §7.20). Each operator is a file
named after what it is for: `plus.operator.Money.Money.entia` holds
`operator "+"(a: Money, b: Money)`.

```
entia run demoTotal
```

prints `price * 3 + fee`. The rules in each `requires` are proved at every
use: change `fee` to another currency and `entia check` reports that
`sameCurrency` of `<` for `Money` and `Money` does not hold.
