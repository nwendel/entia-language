# A loop that needs an invariant

`takeMany` takes `each` from the stock `times` times, in a loop. The new
`Stock` must have a count of at least 0 (`notNegative`). The proofs do not
run the loop, so the loop says what every round keeps true:

    invariants {
        tracks: left = stock.count - each * step,
    },

Remove those lines and `entia check` rejects the function: it cannot prove
`notNegative` any more (SPEC.md §7.19.7). `entia run demo` takes 3 from 10
three times and prints a count of 1.
