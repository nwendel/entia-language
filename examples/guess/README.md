# Guess the number

A command with effects (SPEC.md §7.26): `play` says in its `uses` block
that it uses the `Console`, writes to the terminal with `Console.write` and
reads what a person types with `Console.ask`. Functions stay pure:
`secretFrom` computes the secret from the seed with `remainder`, and the
prover shows that `remainder(seed * 37 + 11, 100) + 1` is always a `Guess`,
a number from 1 to 100.

- `let guess: Guess := Console.ask("Your guess?")` reads a line as a
  `Guess`: an answer that is not a whole number, or that breaks
  `atLeastOne` or `atMostHundred`, is asked again.
- The seed is the command's argument, checked like an answer before the
  command starts.

```
entia run examples/guess play 42
```

```
I'm thinking of a number between 1 and 100.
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
Right!
```

When the input ends before the game does, the run fails with
`{ "command": "play", "result": "failed", "failure": { "name": "EndOfInput" } }`
and exit code 1.