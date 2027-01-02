# How much of ordinary code is proved

Programs as people write them, each with something that is true of it. The count says how many of them
`entia check` proves. It is there to see the prover get better from one pull request to the next, and to
see at once when it gets worse (PLAN.md, working rule 12).

It is not the conformance suite: that one says what Entia means, and all of it must pass. Here a program
may be right and still be refused; `record.txt` names those.

| Set | What is in it |
|---|---|
| `rewrites` | two ordinary ways to write one rule ("every item is open" as `all`, as a count, as a loop): given the one, prove the other. In three places. `rewrites.py` |
| `select-where` | what a check on the result of `select`, `where`, `sum` or `areUnique` says of the original list. In seven places. `select_where.py` |
| `loops` | what loops, functions that call themselves and list functions give, with no `invariants` in any loop. `loops.txt` |
| `lambdas` | a lambda that needs what is known where it is written, or that the item is one of the list's: given to list functions, to own ones, and kept. `lambdas.txt` |
| `app` | each rule and function of a whole app, rewritten another way. Not in this repository, see below |

A program that is in two sets counts in the first one only. 195 of the programs claim what is false. They are not part of the number: each must be refused,
and one that is proved is an error in the prover, to be fixed at once.

## Run it

Needs Python 3 and `cargo build --release -p entia_cli`. All of it takes four to five minutes on four processors.

```
count/count.py                              # compare with record.txt
count/count.py --only 'rewrites/unique'     # some of it, with the errors
count/count.py --show loops/tree-size       # print one program
count/count.py --write                      # write record.txt
```

On GitHub two jobs beside the others each run half of it (`scripts/check.sh count-1`, `count-2`). They fail when

- a program is proved that `record.txt` says is not, or the other way round: run `--write`, so that the pull request shows
  what changed, and say in its description what the count was and is;
- a false promise is proved;
- `record.txt` is not what `--write` would write for the programs there are, also in its totals: a program that was
  added or taken away is in the diff;
- a program stops before the proofs, for example because a function it uses got another name: change the program.

`called false` in the record is worse than `not proved`: the error says that something does not hold, and it does.

## More programs

Add what Niklas is likely to write and what a real program ran into, not what only a test would do.
A new program counts from then on, so the description of the pull request says how many came in.

## An app outside the repository

The questionnaire app is kept out of git by Niklas. Its rewrites are counted by hand from a folder that has the app in
`program/` and the changes in `rewrites.json`, and its record is kept there:

```
count/count.py --app <folder>
```

It takes about ten minutes. It is run for every pull request that changes the prover.
