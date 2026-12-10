# Users

Text rules built on `TrimmedNotEmptyString` from the standard library
(SPEC.md §7.21.5, §7.23.8).

- `ExternalId` and `UserName` each refine `TrimmedNotEmptyString` with a
  maximum length, so they are never empty and never start or end with a
  space, tab or line break.
- `makeName` turns any `String` into a `UserName`: it trims the text and
  checks the length. Leave out the check and the build fails, naming the
  rule that may not hold (`notEmpty` or `maxLength`).
- `User` keeps an `ExternalId` and a `UserName`; `User.create` makes one.
  A command cannot make a `User` yet, because a command cannot prove a
  refinement's rules yet (SPEC.md §7.23.9).

```
entia run main
```

gives `1207`: `"  Ada Lovelace \n"` becomes `"Ada Lovelace"` (12
characters), and `"   "` becomes `"unknown"` (7).
