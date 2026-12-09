# Programs the compiler rejects

`entia check` in this folder reports two errors (SPEC.md §7.19):

- `subtract.function.Money.Money.entia`: `a.amount - b.amount` can be below zero, which breaks
  the invariant `notNegative` of `Money`.
- `mixCurrencies.function.entia`: the rule `sameCurrency` of `add` requires both amounts in
  the same currency, and this call gives it SEK and EUR.

The working versions are in `../money`.
