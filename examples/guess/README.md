# Guess the number

A command with effects (SPEC.md §7.26, §7.27, §7.29, §7.30): `play` says in its `uses` block
that it uses the `Console`, writes to the terminal with `Console.write` and
reads what a person types with `Console.ask`. Functions stay pure:
`secretFrom` computes the secret from the seed with `remainder`, and the
prover shows that `remainder(seed * 37 + 11, 100) + 1` is always a `Guess`,
a number from 1 to 100.

- `Console.ask("Your guess?")` gives what the person typed, as text.
  `isInt(text)` says whether it is a whole number; the game says `Please
  type a number.` when it is not, and `Between 1 and 100, please.` for a
  number outside the range, in its own words. A wrong answer uses up a
  try.
- `toInt(text)` gives the number. It requires `isInt(text)`, so it is
  called in the `else` block of `if not isInt(text)`; anywhere else the
  prover would refuse it.
- After `if number < 1 or number > 100 { ... } else {`, `number` is from 1
  to 100, so passing it to `hintFor`, which takes a `Guess`, is proved.
- `hintFor` gives a `Hint`, a choice (SPEC.md §7.29): `value Hint is TooLow
  or TooHigh or Correct`, each case a value without fields in its own file.
  `play` branches on it with `when hint { is TooLow { ... } ... }`, which
  must name every case; the `is Correct` block ends the game with `return`.
- The game tells how many guesses it took with a name inside the text
  (SPEC.md §7.30): `"Correct! It took {attempt} guesses."`, where `attempt`
  is the name of the `for each`.
- The seed is the command's argument, checked before the command starts.

```
entia run examples/guess play 42
```

```
I'm thinking of a number between 1 and 100.
Your guess? abc
Please type a number.
Your guess? 150
Between 1 and 100, please.
Your guess? 50
Higher.
Your guess? 75
Lower.
Your guess? 62
Higher.
Your guess? 68
Lower.
Your guess? 65
Higher.
Your guess? 66
Correct! It took 8 guesses.
```

When the input ends before the game does, the run fails with
`{ "command": "play", "result": "failed", "failure": { "name": "EndOfInput" } }`
and exit code 1.