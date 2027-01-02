# Entia — Build Plan

Working rules, phases, and exit criteria. The AI builds; the human steers by
taste, acceptance-by-use, and the phase gates. Nobody reads the compiler code,
so the spec, the conformance suite, and the diagnostics ARE the quality system.

## Working rules

1. Spec first: no feature is implemented before its SPEC.md section exists.
2. Tests are memory: every behavior lands with conformance tests; every bug
   becomes a regression test before it is fixed.
3. One milestone per working session, ending green.
4. Fresh-eyes review: every change is reviewed by an agent that did not
   write it (a separate review thread reads the diff fresh) before it
   merges to main; the two agree before the merge.
5. Performance budgets are CI-tested invariants, not intentions:
   check after body edit p95 < 200 ms at 5,000 declarations; impacted-test loop < 2 s;
   incremental relink measured from day one.
6. The AI edit->check loop is the product. The production backend (full WASM
   link + deploy) is never in that loop.
7. Proofs are memory too: every soundness-relevant SPEC section gets a Lean 4
   theorem statement. Unproved obligations (`sorry`) are tracked like failing
   tests. Theorem statements and trusted definitions (Core semantics, WasmGC
   semantics, host axioms) get fresh-eyes review; proofs themselves need no
   human reading.
8. The plan is memory too (Niklas 2026-12-22: "it is very unfortunate when
   it isn't" up to date): every pull request updates PLAN.md in the
   same pull request: tick what is done,
   say what is still open, and keep "Now and next" below true (what is
   running, the queue in order, what is noted for later). New decisions
   and newly queued work go in when they are made. The reviewer checks
   it.
9. One concept has one form (Niklas 2026-12-22: "we really need to
   avoid these kinds of things in the future"), in the language and
   inside the compiler, prover and Lean reference. Before building, find
   everywhere the concept is used and make the new feature work in all
   of those places through the same path. When something new replaces or
   widens an old form, move everything over and remove the old form in
   the same work. If a place really has to be left out, tell Niklas
   plainly before merging and add it to this plan. The reviewer looks for
   second variants and missing places, and does not approve while there
   are any Niklas has not been told about.
10. Build the general rule, not the case that came up (Niklas 2026-12-22:
    "we have failed a number of times now where we have made very narrow
    solutions rather than general ones"; "it is a programming language we
    are building after all"). Each step starts by writing down the general
    rule its case is an example of, and builds that rule everywhere it
    applies: no limit on depth, count or place that the rule itself does
    not need. The reviewer tries variations nobody asked for and does not
    approve a special case.
11. The syntax is the rule (Niklas 2026-12-23: "this should have all
    been obvious from the language syntax", "i think that is ok"). Every
    build and every review is checked against these four rules, with no
    special cases:
    1. One body language: functions, commands, actions, constructors and
       deletions are written the same way; they differ only in what they
       may do (only a command uses effects).
    2. Every call gives a value: it can go in a `let`, inside another
       call, in a list, in a condition or in a `return`.
    3. An expression works anywhere a value is expected, and a type
       works anywhere a type can be written.
    4. Something is not allowed only because of a rule about what it
       means, never because of where it is written.
    A place where the compiler does not follow them yet is a gap listed
    in "Now and next", not a design.
12. The proofs are improved for ordinary code: what a real program runs into, and what Niklas is likely to write (2026-12-30: "as soon as i write some new code
    the prover cannot handle it", "closing the gap and not widening it is critical"), not what only a made-up test program does (2026-12-29: "I am worried that we are spending
    too much time on the guessing stuff for the rules"). How much of ordinary code is proved is counted (`count/README.md`). Every pull request says in its description
    what the count was and what it is, and its reviewer checks that; a program that is no longer proved is told to Niklas before the merge.
    A new or changed part of the language is not done until the prover handles it together with what is already there.
    This is about proving more programs that are right; a
    false promise that builds, or a crash, is still fixed at once. A loop that cannot be proved first gets the
    rule that is missing written by hand in its `invariants` (Niklas: "I don't mind us
    having to help with the guesses with invariants etc in loops"). The prover is changed only
    where that does not help, or where the same rule has to be written again and again (this last
    sentence is Claude's).
13. The compiler and the prover may know a function by its name only if it is declared `intrinsic` (Niklas 2027-01-02: "For now intr I don't want name magic outside intri").
    Everything else is known by its promises, or by the shape of its code. A new `intrinsic` needs Niklas's yes. The reviewer looks for names.

## Now and next (kept current; last updated 2027-01-02)

Work runs one piece at a time (Niklas), each in its own thread, each
merged only after an independent review. Since 2026-12-28 two at a time, as a trial (Niklas: "can some stuff be done in parallel and still avoid too
much merge conflicts?"): the list work, which is in the prover, beside a build that keeps out of it. Each merges in small pieces and brings in main before it does.

Running: the plan "Close the gap between language and prover" (Niklas 2027-01-02: "Go", for steps 1 to 6), in the order of "Next" below.

Done of it, the newest first:

- Step 5, "Prove unique keys everywhere" (G39, SPEC §7.46.26): that each key comes once is known however it is said. `areUnique`, a count, `countBy`, two different positions, two loops in each other, and a loop that keeps what it has `seen` (with `return`, or with the answer in a `var`) each give the others, for any list and key, in lists in lists, in rules, functions, actions and commands.
  Two rules, neither about keys. A count is at least 1 exactly where a first round counts and at least 2 exactly where a second does, so "at most one is open" is the same case. And what a round of a loop reads of what the rounds before it left in another `var` is known where what the whole loop leaves there is, one `var` after the other.
  No name of a function is known for it. The older, narrower form of the first rule is gone.
  The second rule reads more than unique keys: several test programs about a rule that a loop was missing are now proved without one, and those tests ask for another.
  The count: 1,418 of the 1,429 programs there were, from 1,351, with each of the 67 it was about; 96 more are in it now, also about "at most one is open", of which main proved 12. Together 1,514 of 1,525 (99 %), from 1,363. None is lost, none that is false is proved. @APP@
  Left, limits there will always be: two `var`s that each read the other, such as two that change places every round, need the loop's `invariants`; a key that is a list or has one in it, since that two such are equal is itself something to prove of every item (also so before, for `areUnique`); a key that is multiplied (`item.size * 3`), only from a loop that keeps what it has seen; and loops so many in each other that reading them again and again would take too long are read as before.
- Step 4, "Know more inside a lambda" (G38, SPEC §7.46.25): what a lambda needs is proved with what is known where it is written, and with what it is called with. `boxes |> select(lambda box => box.items |> first(lambda item => item.open))` is proved where each box has an open item, and so is
  `rows |> where(lambda row => count(row) > 0) |> select(lambda row => row |> at(0))`. Everywhere a lambda can be written, at any depth, for a function given by its name, and for functions of the program that take one, also through another or by themselves. No name of a function is known for it.
  A lambda that is kept and called later still has to be right for anything of its types, with what is known of what it reads, as values do not change. An error now says what the lambda is called with.
  The gap was larger than the count showed (four programs): of the 54 right programs written for it main proved 2. They are a set of their own now, `lambdas`, with 22 that claim what is false. The count: 1,351 of 1,429 (95 %) in the repository, from 1,290 of the same programs, and the questionnaire app's 46 of 50 as before (the four left are for other steps); a loop of the app may now be a `select` (`answeredValues`); none is lost, none that is false is proved, and no right program is called false any more.
  Left, two: a lambda that is given to a function that calls itself has to be right for anything of its types, also where it is called only with what is right (`walk(ns, 0, lambda n => rest(n))` with every item above 5 is `E0311`). And a lambda that is called with what a loop of another function adds up, where only a rule about the items says that it is right (`sumsSoFar(ns, lambda sum => rest(sum))`): no loop knows what its callers know. Limits there will be as long as what a function calls its lambda with is not written at it (the open question of step 7).
  Its follow-up: what is known in a lambda costs as much to use as in a `for each`. The questionnaire app with `answers |> select(lambda answer => answeredValue(definition, answer))` is checked in 12 seconds, from 23; with everything written inside the lambda in 12, from 37; with the loop in 12, as before. A wrong program (a rule taken out of `answeredValues`) is refused as soon as before, in about 40.
  The build looked long for a proof of the lambda for anything of its types, which there is not, before it looked at where it is written. Now it does so only where the lambda is not proved there. A test says that lambdas take no longer than loops (`lambdas_take_no_longer_than_loops`). Nothing is left of it.
- Step 3, "Prove lists with equal keys" (G37, SPEC §7.46.24): `sameOptions` may be written as `texts |> select(lambda text => text.key) = options |> select(lambda option => option.key)`, and is then known of a value that is read out of a list as it was of one by itself. The rule is not one about
  keys: what a type promises holds of every item of a list, whatever function the promise calls: one with a loop, one that calls itself, or one known by its `ensures`. So any two made lists compared with `=`, by `select`, `where` or a loop of the program's own, in lists in lists, options, choices, entities of an aggregate and values that contain themselves.
  The count has a new place for it, a value read out of a list: 55 of its 66 programs are proved, 32 before. With it 1,288 of 1,375 (94 %) in the repository, from 1,265, and 46 of 50 of the questionnaire app, from 45: 1,334 of 1,425 together, from 1,310; none is lost. The app written so checks in 11 seconds (9 with `allPaired`).
  A body is read with what such calls give only when it is not soon proved without, so that nothing that was proved is lost among it.
  Left: what a function that calls itself promises, used inside `all` in a body of its own (step 7). (Unique keys by position in such a list: done in step 5.)
- Step 2, "As many pass as there are" gives "all pass" (G36, SPEC §7.46.23): `questions |> where(isOpen) |> count() = questions |> count()` gives `questions |> all(isOpen)`, and `= 0` that none is open. The rule is one about sums, not about
  `all` or `count`: where each term of a sum is at most the other's and the sums are as much, each term is as much. So it also gives "each open one is late" from as many of both as of the first, and holds for any list and test, the other way round,
  in lists in lists, in an `if`, an invariant, an action and a loop that counts. The count: 1,233 of 1,309 (94 %) in the repository, from 1,163, and the questionnaire app's 45 of 50 as before (the five all fail in `answer`): 1,278 of 1,359 (94 %) together, from 1,208. Checks take about as long as before.
  Left out: a list that `orderBy` gives inside another list, of which the build does not know that it has the same items, for this rule or any other (step 10).
- Step 1, "Count what the prover can prove": the programs of the trials are in `count/`, and a job beside the others in the GitHub checks says when one of them is proved that was not, or no longer is,
  and fails when a false promise is proved. On main e3714688: 1,163 of 1,309 (89 %) in the repository, and 45 of 50 of the questionnaire app's own rules and functions, each rewritten another way; 1,208 of 1,359 (89 %) together.
  The trials said 1,251 of 1,406 for the same compiler: of the same programs, 48 were in it twice (44 of them proved) and one was forgotten.
  All 150 programs that claim what is false are refused. Four right programs are called false (`E0310`), all because a lambda did not know what is known around it (step 4, now done).
  Left out, as Niklas keeps that app out of git: its rewrites are in the project's files and are counted by hand (`count/count.py --app`), not by the checks on GitHub.

Done before the plan, the newest first:

- "Check unique keys with `areUnique`" (Niklas 2026-12-30: "maybe some kind of areUnique/isUnique (x => x.key) function to avoid all of that?", then "yes"; G35, SPEC §7.41.5). The rule: "each one once" is
  written in one way, for a list of anything and any value as the key: `questions |> areUnique(lambda question => question.key)`, `tags |> areUnique(lambda tag => tag)`. Done, in one pull request: one line of Entia in
  `standard/collections`, nothing new in the language, the prover or Lean. `countBy` stays, for the counts themselves. Twelve test programs that said it with `countBy` went over, and five that wrote the count out inside `all` though they are about something else; those about `countBy` (`standard/count-by*`) or about a
  count written out inside `all` (such as `constants/known-*`, `invariants/counts-for-every-item-*`) keep it, as that is what they test. No example used it.
  What was said with `countBy` is proved as before and mostly faster (a test program 0.1 seconds, was 1.3), and more is: what `where`, `orderBy` and a `distinct` of one's own give. The questionnaire app, with its five uses changed, takes as long to check as before (8 seconds).
  Limits, as before it: keys of a list that `where` picked, where each key is a list itself, are `E0311`, and so is that at most two items can have different `Bool`s; by working rule 12 left until a real program needs them. On a list
  written out in a function one proof reads up to 315 items; with `countBy` it was about 440, so lists between the two are now refused there (`E0311`). A constant's own rules have no such limit.
  Not in this repository: the AUDIT and SDQ app, which goes over in "Rework the AUDIT console app".
- "Let list functions say what they give" (Niklas 2026-12-29: it "should have been there from the start"; G34, SPEC §7.43.6). The rule: every function of `standard/collections` with a body promises, in ordinary Entia,
  what is true and useful of its result, unless that makes programs slower to check without helping any. Done, in one pull request: `max`, `min`, `maxOrNone`, `minOrNone`, `firstOrNone`, `take`, `contains`, `allPaired`, `orderBy` and `countBy`
  promise something, beside `where`, `select` and `first`, which did. All are proved without a guess: `max` and the three like it and `orderBy` have the `invariants` for it written in `standard`.
  `max` or `min` of a type whose `<` is no real order is a build error (Niklas: "Yes, make it a build error"), reported at that `<`, as is anything `standard` promises that does not hold for what a program gives it.
  The questionnaire app takes as long to check as before (8 seconds).
  A limit there will always be: a `<` that is a real order may be one that is not proved to be, and `max` and `min` with it are then `E0311`, which says what to do. Found so: lists compared with the answer kept in flags, or with a position
  counted beside `for each part in a.parts`; the same by position with `return` is proved, and so is `f(a) < f(b)` whatever `f` does.
  Left out, limits there will be as long as a promise costs more than it gives: what each count of `countBy` is, that each of its keys comes once, and how many items `where` keeps (with them the questionnaire app takes over 30 seconds, was 8, and
  that of `where` is not proved in every use); that `count` with a function is from 0 to the number of items (known from its loop anyway; a tenth slower where a program is refused); that `max` gives one of the items, as an `Ordered` type has no `=`,
  and said with `<` it is not proved for a `<` that adds up a list. Nothing for `all` and `any`, in which promises are written, and `sum`. That `orderBy` is in order: "Noted for later".
- "Test a value's rules with `is`" (Niklas 2026-12-25: "queue it"; G33, SPEC §7.61.1). The rule: `e is R` asks whether `e` keeps the rules of the refinement `R`, for everything that `R` refines
  and in every place where `is` can be written, and where it is true `e` counts as an `R`. Done, in one pull request: `if text is OrderNo { ... }`, `n is not PositiveInt`, `n is Small or Large`, an enumeration
  (`text is AuditOption`), a refinement of a value, a choice, a state or a function type, a `Card` asked for a refinement of `Payment`, an `Employee` for one of `Person`, and one of the few things that something can be (`found is PositiveInt` for an `Option<Int>`, a `GoldCard` that refines a case, what `try` gave). It works in
  rules, tests, lambdas and loops of every body; `texts |> where(lambda text => text is OrderNo)` is a `List<OrderNo>`. Nothing is converted: `n is PositiveInt` with a text is an error (Niklas: "perfect").
  The prover and Lean needed nothing new for it: such a test is a function of the program there.
  Limits there will always be: `when` does not take refinements, since a value may keep the rules of several or of none; and a refinement whose rules ask for itself is `E0248`; and what a function gives for everything it can be given cannot be asked in a run.
- "Let constants hold only values" (Niklas 2026-12-29: "not sure if we should allow non-value constants tbh", then "yes"; G29, SPEC §7.42.2). The rule: a constant is a value or a function and holds
  nothing else, however deep; never an aggregate or an entity. Done, in one pull request, for a constant on its own, of a type, with its type written or not, and one that a shape asks for:
  `constant firstOrder := Order.create(1)` and `constant all: List<Order> := []` are `E0298` (`E0232` for an entity). `Identity<Order>`, functions that take or give an order, and `Order.create(1).total` stay allowed.
  A function that keeps an order it read where it was written (`nextAfter(Order.create(1))`) is refused too, when the constant is worked out. So every constant is a value that is known when the
  program is built, and what there was for constants made anew at each use is gone from the compiler, the check with Lean and the specification. `constantsOf()` for a `List<Order>` is `E0226`.
  Two test programs had such constants, no example, nothing in `standard`, and not the AUDIT and SDQ app, which builds as before.
  Found on the way and fixed: in a constant, an option that holds `none` became `none` (`Option<Option<Int>>`), so a rule or a run that asked got the wrong answer.
- "Let the order of rules never matter" (Niklas 2026-12-29: "i think order should not matter", then "Yes"; G27, SPEC §7.19.9). The rule: no rule of a `requires`, an `ensures` or an `invariants` is
  read with what another rule of its block says, so moving rules around never changes whether a program builds. Done, in one pull request, for every block of everything that has one, in the checker
  and in the proofs: with `n: Option<Int>`, `big: n > 3` is an error above and below `there: n is not none`, and the message says to write `big: n is not none implies n > 3`. The same for which case
  or state something is, and for what a call in a rule needs (`count(sizes) > 0 implies at(sizes, 0) > 0`). The body still knows what all the rules of its `requires` say, now also what follows from
  two of them (`a is not none implies b is not none` beside `a is not none`), in whatever order.
  Three of the 1,260 test programs leaned on the order, and no example and nothing in `standard`. With the rules of every block turned round, all 278 programs with several rules have the verdict they had.
  Found on the way and fixed: `entia run` crashed where `db.json` had `null` in a field that one rule says is there and the next one read; every rule is worked out on its own now, and the broken ones are listed.
  The same crash one level out: `0` for a `Ten` that refines a `Pos` (`value > 0`) and divides by it. A value's own rules are worked out only when all that is inside it is sound (SPEC §7.37.1), in the
  compiled code and in Lean, for refinements, values, entities and aggregates; so a rule of an order is listed only once nothing inside the order is broken.
  Left: where a call breaks several rules, which of them are named may hang on their order, as one that follows from another that is reported need not be reported too. A rule, not a gap (SPEC §7.19.9).
- "Write `is not` for what a value is not" (Niklas 2026-12-29: "Yes queue it"; G26, SPEC §7.61.1). The rule: `x is not y` is the opposite of `x is y`, in every place and for everything
  that `is` asks about (`none`, what an option holds, a state, a case of a choice or an enumeration, what `try` gave), and the only way to write it. Done, in one pull request: `n is not none`,
  `self.status is not Open`; with several names, `status is not Open or Picked`, it is none of them (Niklas 2026-12-29). What is known after it is what was known after `not (x is y)`, in both branches. The old form is
  `E0104`, which says how to write it; the examples, the test programs, the specification and what the build suggests (`status is Held implies seat is not none`) went over. Nothing is
  imported for it: `is` is no operator, so 32 programs lost an import of `not`. `not` stays in front of everything else. A `when` has no `is not`, since it names every case (SPEC §7.61.2; a rule, not a gap).
  Left: the prover knows an enumeration's case by its value only, so a suggested invariant says `size = 1` where a program would write `size is Size.small`, as its
  examples do too. Right and accepted as it stands, but less clear; noted, not queued.
  Not in this repository: the AUDIT and SDQ app, which goes over in "Rework the AUDIT console app".
- "Prove loops one step at a time" (step 2 of the list work, Niklas 2026-12-27; G21, SPEC §7.46.16). The rule for the whole build: for every loop in every body the prover
  guesses what stays true from round to round, from what is asked, proves each guess, and uses those that hold, with no name of a function in the prover; `invariants` are written only
  where nobody can guess. In six pull requests:
  1. Done: the guesses, for every loop in functions, commands, constructors, actions and deletions, in loops in loops, and in functions that are called: the highest of a list, running totals,
     a sorted list that a `where`, an insert or `orderBy` leaves sorted, what a call in a round needs of the rounds before, what a round returns, how the numbers and lengths of lists
     that a round changes compare, and a list that some rounds make empty (`count(result) <= count(items)`). With no `invariants` written, 136 of the 172 true promises of the trials about loops that
     change what they read are accepted, was 87. The one way the prover had for an aggregate's invariants in an action's loop is the
     same path. What is asked is read through fields that are changed (also of the lines of an order, a state, `with`), through conditions and sums around a call, into the
     functions, actions and constructors that are called, however many calls are between. A promise that cannot be proved takes longer to refuse: up to four times for a loop on its own (0.5 to 1.2 seconds, 1 to 4),
     five to six for three loops in each other (0.8 to 4.9, 1.2 to 6), a third longer for a large program.
  2. Done (G24, SPEC §7.46.17): a list that rounds build anew has the same items as another in a different order: `orderBy`, also of a sorted list, a list turned round, an item put in its place. So its
     sums and counts are those of the list, a promise about all `marks` is found for a loop over `marks |> orderBy(...)`, `|> where(...)` or `|> select(...)`, and changing orders in a loop over `FileDb.all() |> orderBy(...)` is no `E0303` any more. 161 of the 172 trials' promises are accepted. With it: a call on known
     values with a list that every round makes longer took time for every item in every round: 20,000 rounds took 34 seconds and take 0.2, and a list that doubles did not end.
  3. Done (G28, SPEC §7.46.19): a list that rounds build anew with only some of the items of another, each at most once; a loop that reads its list in another way than one item after the other (from the end,
     from another number on, every second one, two lists at once); and which list is made of which is read from all that the body has made so far: a sorted copy written out in the same body, a `var` that is set
     twice, a list that an `if` picks, both lists of `joined(marks, others) |> orderBy(...)`, a sorted list inside an `if` or another loop. 164 of the 172 trials' promises are accepted.
  4. Done (G30, SPEC §7.46.20): the counts of `countBy` add up to the count of the list, also by key, for what `where` leaves and for a list that got one more item, and two sums in each other are the same either way
     round; a function with a loop that is called for each item of a list needs no `ensures` of its own (`classes |> all(lambda marks => marks |> all(lambda mark => mark <= highest(marks)))`); a list without the first
     item that is `d` has as many items or one less; and a loop may put an item first in one round and last in the next. The same questions in a value's `invariants` and in the test of an `if` in a loop; keys that may be `none`; several tests in one loop.
     Fixed on the way: a false promise about how many items are equal to a `Decimal` was proved. 165 of the 172 trials' promises are accepted.
     Left, a limit there will always be: what the counts of a `countBy` written by hand with `contains` add up to, those of `joined(marks, others) |> countBy(...)` where no function in between promises them of its list, and that the highest of two lists that have the same items in another order is the same.
  5. Done (G31, SPEC §7.46.21): loops in loops and calls in calls are read once, not once more for each name that changes: twelve loops in each other, each passing on what the one around it set, take 0.3 seconds
     (did not end in a minute), sixteen 1.7; `highest([highest([...])])` fourteen deep takes 1 (did not end in a minute). Two budget cases in one test. A random program with six loops that is refused takes 16 seconds, was over 60.
     Left, a build of its own, "Prove more about loops in loops" ("Noted for later"): three sums in each other, and what the loops of one long command have in common.
  6. Done (G32, SPEC §7.46.22): `take` in `standard`, written in Entia, so that a written rule says "the items so far": `marks |> take(i + 1) |> all(...)`; and an `E0311` that says, at the loop, what each of its rounds would
     have to leave. The rule can be put in the loop as it is written. Also a list that a function of the program builds in loops in loops
     (`out := putFirst(out, mark)`, tried up to five deep), with no rule written.
     The build is done with this piece.
- "Make the state check and proofs faster" (Niklas 2026-12-29: "it took a really long time to prove some things, also the state check took forever even in this tiny application"; G25, SPEC §7.46.18), put
  before the queue. The rule: what costs time is looking for proofs that do not exist, so the prover first asks whether there plainly is none, wherever that is cheap to know. In one pull request, done:
  - What an action needs and leaves to its callers (`self.status := Canceled` needs `Open`) is seen from the state and what is known of it alone, however much else the program says. Eight such actions
    took 11.7 seconds and take 1.3 (a budget test). That rules can be kept is seen from a small example, what two loops have in common is proved in the order of how much it takes,
    and examples of short lists are read in one way everywhere. The AUDIT and SDQ app: 23 seconds before, 8 after, on the same machine. More questionnaires do not make it slower, nor did the latest merges.
  - The time that showed as "Checking the states" was mostly the look for contradicting rules; it has a line of its own now.
  Left: where a rule goes through a loop that makes a list (`followQuestions` calls `askedQuestions`), what an action needs is still looked for with everything (`Sent.submit` in
  `commands/form-rules-as-data-proved`, 5 seconds), and what the loops of `fill` there have in common takes 6. Both are in "Prove more about loops in loops" ("Noted for later").
  Remembering proofs between builds belongs to the incremental build ("Noted for later").
- "Let values contain themselves" (Niklas 2026-12-25: "queue it"; G22). The rule for the whole build: a value may hold itself, directly or through others,
  wherever a value of it can be made, that is, where it can end: an empty list, a `none`, another case, another state. One that can never be made is refused.
  One rule for a `List`, an `Option`, a choice and a state. In three pull requests:
  1. Done: whether a choice takes a value is asked of each choice once, in every place that asks. Before it, a choice that reaches itself
     (`value Own is Own or Int`) made `entia check` end with a stack overflow, and `entia run` in a folder with one crashed.
     Found on the way and fixed: a value that was of the choice expected already could change its case when it was given back (`value Basic is Bool or List<Basic> or List<Int>`,
     `value Wide is List<Basic> or Basic`: a `Wide` holding a `List<Basic>` became one holding a `Basic`, not equal to the one it was). And checking two groups of choices
     that hold each other took longer for each way from one to another; each pair of types is asked of once now.
  2. Done: the rule itself, in the checker, the run, the prover and Lean (SPEC §5.3, §7.65). Such a value works everywhere a value does: made, read, compared, in a
     constant, kept in an aggregate and in `db.json`. Values may be thousands of levels deep; one too deep for the memory of a run ends it with `TooDeep`, in place of a crash,
     and `db.json` takes 2,000 levels (it was 128).
  3. Done: an entity that owns itself (`inner: List<Task>` in `Task`), which is refused (`E0900`), made `entia check` end with a stack overflow
     where a body needed its rules, as an action with a loop over them does. The rules of the entities in an entity are gone into once for each type.
     And a value that holds the same one twice, and that one another twice (`let b := Tree { left := a, right := a }`), took three times as long to check for each level,
     ten levels 20 seconds; now ten take 1, sixteen 6.
     Found on the way: which state a state in a field of a state is, was not known from what it was set to (`a2.inner.inner` after three `let`s), nor what a value in an optional field of a state holds; both are now.
  Left, each for good reason:
  - A type that is itself by what it *is*, not by what it holds, stays refused (`E0208`; `value Ping is Pong or Int` with `value Pong is Ping or String`): a limit there will
    always be, as `3` would be a `Ping` in as many ways as one likes.
  - What is so of every part of a tree, and any function that calls itself for each part: a big piece of its own, queued as "Let functions walk through trees" (15 below).
- "Let constants stand on their own" (Niklas 2026-12-28: "the idea that constants always hang off a type is probably a mistake since i am forced to have empty types
  just to hold some of them", 2026-12-29: "yes go with this"; G23, SPEC §7.42). The rule for the whole build: a constant is declared, imported, used, checked and run in one
  way, and the type before its name is optional. Done, in one pull request: `constant workingDays := [1, 2, 3, 4, 5]` in `workingDays.constant.entia`, used as `workingDays` in every
  body and rule, imported as `constant workingDays`. It shares its name with no function or command. What is nearer goes first (a parameter, a `let`, a field in a rule),
  by the rule there was for a function given by its name. With it: a constant of a type that is a function can be called, `Int.small(2)` and `2 |> Int.small()`, as every other value that is one, also one that a shape
  asks for, whose type may have the type parameter in it (`constant Item.next: function(Item): Item`). A constant and a constructor of one name (`Order.create`) are `E0200`.
  Found on the way and fixed: a constant of a type with the name `constant` (`Cup.constant`) was not seen as one, so its rules were not checked.
  `constantsOf()` still gives the constants that belong to the type. The AUDIT and SDQ app has four empty values that only hold constants; they go in "Rework the AUDIT console app".
  Limit there will always be: like functions, two folders cannot each have one of the same name (SPEC §1.5.6).
- Before that: "Speed up the GitHub checks" (Niklas 2026-12-27: build speedups "should have been prioritized sooner"; the checks went from 7 to 14.5 minutes in a day and take 7 to 8 now). The rule for
  the whole build: look for work that is done for nothing and take it out, so that `entia check` and `entia run` are faster too, and drop no test and no check. In
  three pull requests:
  1. Done: a run makes machine code only for what it uses. Of a small `entia run` two thirds of the work was making it for the whole program,
     so it took longer for each command, action and function in the program; working out the constants did the same. A built module holds only what its commands
     and functions use (SPEC §12.5). The checks use a build with some optimization, and Wasmtime no longer checks itself at every step in it.
     The tests still ask of every program they run that the module of the whole program is valid.
  2. Done: each conformance case is checked once and its commands are run both by the compiled code and by Lean; two jobs proved every program each. The suite is
     divided in two halves, the cases with most runs are started first.
  3. Done: the four longest tests that compare with Lean run in two jobs, so that no job is much longer than another.
     Jobs now: `reference-tests`, `reference-long-1` and `-2`, `reference-conformance-1` and `-2` (`scripts/check.sh`). Every test and case runs as before.
  Left to the builds in the prover: most of what remains is the solver looking for proofs that do not exist. Remembering proofs between runs belongs to the
  incremental build (Niklas 2026-12-15 and 2026-12-25).
- Before that: "Point errors at the wrong list item" (found in the AUDIT and SDQ definitions, 2026-12-28; G19, SPEC §10.4). The rule for the whole build: an error of a
  rule points at the written parts that make it false, for every rule, type, depth and place, read from the bodies of the functions the rule calls, with no name of a
  function or a type in the compiler. In three pull requests:
  1. Done: constants, whose values are all known. The error is at the item, field or argument that breaks the rule, and the others that do it together with that one are listed
     under it, as text too (`file:line:column: together with this`; so is the first of two declarations with one name). Time: a list of 1,000 keys whose last two are alike is reported in
     about two seconds; from about 2,000 the error is at the whole value, as before.
  2. Done: functions, commands, constructors, lambdas and rules, where the rule is false for an example: the same run, on the example's values
     (`Unit::values` in `crates/entia_prove/src/example.rs`). What a call needs is shown at its argument, also when a constructor or action that is called needs it for a call of its own; a promise at
     what is returned. The errors of one body share how long this may take, about three seconds at most.
  3. Done: an invariant that an action or a constructor breaks, on data and on states: the error is at the change that breaks it (what is given to a field or a state, what
     is appended, the `remove` or the deletion), also through lists of entities at any depth. An error with a run (`E0300`) was at the invariant; it is at that change too, with the
     invariant under it. The run's own values are used, or an example with short lists where the one that is shown has too long ones. Two entities with one identity are both shown.
     With it, for constants and functions too: "one of these" (`any`, `contains`, or a loop with `if`) beside another condition points at the value that is none of them,
     as the same tests written with `or` do.
  What decides the place is a reader of its own, `crates/entia_check/src/decided.rs`: the compiled run and `Runs` tell that a rule is false, but not what of; it decides nothing but the place.
  Limits there will always be: "cannot be proved" (`E0311`) has no values to point at, and one rule reports its first wrong item, not all.
- Before that: "Prove that the same call gives the same" (Niklas 2026-12-28: gaps the AUDIT app finds go "high up in the queue"; G20, SPEC §7.43.5). The rule for the whole build:
  the same function called on the same values gives the same result, however its body and its loops are read, and a proof that needs only that is not lost, or slower,
  because the body can be read or because more is known. No name of a function or a type in the prover. Done, in three pull requests:
  1. Done: a list made in the same way from the same parts is one list wherever it is read (the list a state holds, an item appended, what an option holds else
     `[]`), so a call on it is the same call. A function that `requires` `sheet.life is Closed` may use what the aggregate's invariants say of `sheet.life.answers`.
     With it an older mistake, found by the build's random programs: a loop that makes a list empty in some rounds (`if d { lines := [] }`) was read as one that leaves it as it
     was, so a false rule about its count or its items could be proved, also an invariant of an aggregate (`functions/list-emptied-in-a-loop-unproved`).
  2. Done: a proof is tried first with what each call gave as a plain value and with each constant as a value of which only its type's rules are known, and only then with
     more. So `firstOrNone` in a round of a loop is proved, a rule beside the one that matters changes nothing, and `definitionOf(key)`, which finds one of the program's
     constants, takes the same time for any number of them (the app with 18 definitions 20 s, was over 100; a program with 42 forms is a budget test).
     A call made for every item of a list, or in the rounds of a loop, is the function on its arguments, and is one with the same call elsewhere: so skip rules can be data,
     with a command's loop that asks the same as a function's. The same `lambda` written twice is one function; a list that a loop over written numbers makes is one list
     each time; and under an `if` a call on what other calls gave is the same call. The cap of 64 remembered calls in a proof is gone.
     Equal values are the same arguments, whatever they are called and wherever the calls are written: `if xs = ys { return total(xs) = total(ys) }`.
     The four programs of the AUDIT app that were refused are accepted: skip rules as data, `firstOrNone`, `definitionOf(key)`, and a function over what a state holds.
  3. Done, a follow-up: rules that have nothing to do with what is asked neither win nor lose a proof. The whole AUDIT app was still refused (each part of it was accepted alone), since a
     rule on its cut-offs used up what a proof about its questions needed. Now it is asked first whether two calls were given the same, and that, and every step on the way of a proof, is tried
     first with the facts nearest to it. The whole app is accepted in 25 seconds (it was refused after 60), with skip rules as data or as functions. With it: questions the solver could not read, which counted as
     "cannot be proved", are gone, and a test build stops at one; and an action that sets a list of 300 items is as fast as before piece 2.
  Limits there will always be: a proof that needs more than "the same call" may still be too much work (`E0311`), such as a rule on a list of 320 texts written out in a
  function (`constants/known-past-budget`; the same list as a constant is accepted).
- Before that: "Know where a list's items come from" (step 1 of the list work, Niklas 2026-12-27; G16, SPEC §7.46.12). The rule for the whole build: what is
  known of a list follows from the rounds that made its items, for every loop that makes one, with no name of a function in the prover. In five pull requests:
  1. Done: a sum or a count over a list is one over what made its items, through any number of steps (`where`, `select`, one list after another, a list
     turned round, the first three, two items that change places, one list split into any number of them), also in an action that sets an aggregate's list; and a sum is at
     most another where each of its terms is, so some of a list of positive numbers never add up to more than all of them,
     and items of at most 10 to at most 10 times how many there are. Of the 122 true promises of the
     trial 64 were accepted, was 40.
  2. Done: a round may append several items (SPEC §7.46.13): two appends in a round, a second one only for some, a loop in the round, so a list of lists made one,
     at any depth, with items before or after each row. With it: a sum is at most another in lists of lists of any depth; what a loop's own
     `invariants` say is known after it, also of a loop that adds or appends; and a promise that cannot be proved is refused faster (`functions/first-rounds-unproved`
     in 11 s, was 15 s before this build). Of the 122 true promises of the trial 66 are accepted.
  3. Done: two lists are compared item by item (SPEC §7.46.14): `reversed(reversed(items)) = items`, a `where` that keeps all, two tests in either order or at once, rows
     joined in one loop or in two, also in lists of lists and where that is known only after an `if`; what is known of a list is known of one equal to it. With it: the same `where` in
     every round of a loop keeps as many each time, and how many items the list has before a round is known at any depth (`if count(out) < most` in a loop in a loop,
     an item that is `count(out)`). An action that appends an item to a list and to the `where` kept beside it keeps the two alike; lists made for each item of another
     list are compared too; a list equal to `[1, 2]` has its sum. Of the 122 true promises of the trial 70 are accepted.
  4. Done: a true promise never gets "does not hold" (SPEC §7.46.15): the body is run on the example, every loop round by round, before it is shown, in functions, commands,
     constructors and actions. With it, false ones that were "cannot be proved" have an example: the `invariants` of a loop, what is asked after a loop, and lists that the
     solver gave up on (45 rules in 26 of the test programs).
     How a body is run on an example is in one place, `crates/entia_prove/src/example.rs` (`Runs`: the inputs with their values, and what a run leaves): "Point errors at the
     wrong list item" takes its values there too.
  5. Done, the last: one item more inside each item of another list, and rounds `1 to a` against `0 to a - 1` in a loop in a loop; a list equal to one written out has its sum and
     count however it was made, and so do the lists it is made of; every value in an example is one that its type has (`not (x * 3.0 = 1.0)` is true of every `Decimal`,
     and got "does not hold" with a third); and refusals that took over 10 seconds take less: of 562 random programs that
     compare what two loops made, checked four at a time on 4 cores, 9 take more, 19 seconds at most (it was 29).
     Left: a list of trees whose children are made anew is compared only by how it is made, in "Let functions walk through trees" (item 15).
  The rest of the trial's promises are about loops that change what they read (`orderBy`, `distinct`, `countBy`, a running total): step 2 of the list work.
- Before that: "Change states with an assignment" (Niklas 2026-12-25: "something that looks more like an assignment"; G18, SPEC §7.12.3). The rule for the whole
  build: a state is a value like any other, and a dimension is a place like any other, so a state is set by `:=` alone, on every place and at every depth, with any
  expression that gives a state; `transitions` say which changes are allowed, and the build proves that. Done, in two pull requests:
  1. Done: `self.lifecycle := Confirmed { ... }` for a state that is written out, of the aggregate, of an entity by its identity or in a loop, several at once, and as
     the start state in what a constructor makes. Every field is written; a field of the state before is no longer taken along by itself ("lets go with write
     them out"). A loop no longer skips the entities that are in another state: it asks. `self.lifecycle: Draft to Confirmed` and `lifecycle: Draft` are gone. A change
     that is never allowed where it stands, also in a loop because of what stands before it, is `E0294`.
  2. Done: any other expression that gives a state: one that was kept (`self.lifecycle := before`), a parameter, a field of a value, what a function gives, another
     dimension of the same `state` (two trade places in one line), also as a start state. What a test or an `ensures` says of the value counts; what is not known is asked of
     the call (SPEC §7.15.1). With it: an example names the case a value is (`to = Closed`; it was `to case = 2`), of every choice. Time: a state of 8, set
     from a value 8 times in one action, is checked in under a second, and so is a constructor that is given one of 8 states in each of eight dimensions (a budget test).
  Left: a parameter's state that the action asks nothing of is an error at the call, not in the action (a rule, not a gap: SPEC §7.15.1).
- Before that: "Make an order loaded twice the same" (Niklas 2026-12-28: "loading the same order twice in one command should resolve to the same instance?"; G17,
  SPEC §7.28.2). The rule for the whole build: within one command, and those it calls, an order of a store is one, however it was reached (`get` twice, `all()` and
  then `get`, `insert(order)` and then `get(order.number)`, in a loop, in a called command), and after a change by one name every other name that may hold it
  is out of date (`E0303`; Niklas: "ok, keep the build error"), unless the program shows that the two are different orders. One path for every way that two names come
  to hold one order, and for every store. In two pull requests:
  1. Done: what is loaded again is the order as the command left it, saved or not, in called commands too; what a caught failure changed is undone. Lean runs
     the same (`asNow_changed`). With it: an order can go from one store to the other (`MemoryDb.insert(order)` of one `FileDb` gave was `AlreadyStored`).
  2. Done: `E0303` (and `E0244` after a deletion) for every pair of names that may hold one order of a store, by `get`, `all`, `insert`, `save`, in lists, loops,
     options and called commands, unless the build proves the two different: from a test (`if fromId = toId { fail SameAccount }`), from an `insert` that did not fail,
     as items of one list or of a list divided in two. What a called command changes is read from its body. What is known of an order stays known when it is loaded
     again, by the command or by one it calls, also where another order was changed on the way. Time: 40 names of orders, or 500 calls that each change one, take under two
     seconds (a budget test); past 1,000 calls for one call it is `E0303` at once. A `db.json` written by hand with one identity twice is `BrokenDatabase` where it is read (`all_apart`).
  Changing the items of a list in another order (`orderBy`) in a loop was `E0303` until G24 (SPEC §7.46.17). The test has to come before the change, since that is where the build asks (a rule, not a gap).
- Before that: "Save changed orders explicitly" (Niklas 2026-12-25: "explicit saves i think"; SPEC §7.28.3, §7.52.1), in one pull request, done:
  `FileDb.save(order)` is the only way a change is kept, for both stores and wherever the order comes from (a loop, a list, an option, another command); an action changes
  what its name holds and no store. A command that changes a store names it in its `uses`, always. `save` replaces the order the store has with that identity and fails with `NotFound` where
  there is none. Lean runs the same (`act_keeps_stores`: an action, a constructor and `withIdentity` leave every store as it was).
- Before that: "Allow dates and decimals in texts" (Niklas 2026-12-25: "queue it"; G15, SPEC §7.30), in two pull requests:
  1. Done: a `Date`, a `Decimal` and an `Instant`, and their refinements, go into a text as an `Int` does (`"Total: {price}, due {day}"`), wherever a text can be
     written, as a store keeps them: `99.50`, `2026-12-25`. What goes into a text and what can be typed after `entia run` is one rule. `Primitive` in `standard` has a case for each.
     With it: the proofs no longer take two equal numbers for the same number written alike (`12.5` and `12.50` are equal and their texts are not), and two
     functions made by a `lambda` are equal only where the decimals they read have the same digits (SPEC §7.30.5, §7.50.8).
  2. Done: an `enumeration` may refine a `Decimal`, a `Date`, an `Instant` or a `Bool` as well as an `Int` or a `String` (`enumeration Rate refines Decimal { low := 0.50 ... }`,
     SPEC §7.53.1), or a refinement of one, so that its cases go into texts too. Two cases that are the same number, `0.5` and `0.50`, are `E0297`.
- Before that: "Let commands take any argument type" (Niklas 2026-12-25: "queue it"; G14, SPEC §7.26.4, §7.26.6), in one pull request, done: a command started from the terminal takes
  everything that is one word there: `Date`, `Decimal` and `Instant` as well as `Int`, `String` and `Bool`, their refinements and enumerations, and an
  identity that holds one of them (`entia run report 2026-12-25 99.50`). An argument is read and checked by the code that reads and checks what a store
  gives, in Lean too; the reader of its own is gone, and a broken rule is reported with the type whose rule it is. Any type may be a parameter of any command,
  called by another one or not.
  Left out for now by Niklas ("lets skip that support for now, the program level command don't need to support it for now"): typing a value with several fields, an
  identity of several fields, a choice, a list or an option. Starting a command that needs one is an error that names the parameter.
- Before that: "Allow identities with their own rules" (Niklas 2026-12-25: "queue it"; G13, SPEC §7.35.1), in two pull requests:
  1. Done: an identity, and each field of one of several fields, may be a refinement or an enumeration, through as many refinements as there are
     (`identity number: OrderNo` with `value OrderNo refines String { ... }`), for aggregates and entities, and so may a combination of such fields. The rules are
     proved where the program makes the identity (`Order.place("A-1")` is `E0310`), known where it has one, and checked on a command's
     argument and on what a store gives. With it: a number below 0 is a literal for an identity too (`Order.create(-3)`).
  2. Done: the word `generated` is gone (Niklas 2026-12-27: "If the store accepts an unidentified and returns something with identity then no new syntax is
     needed"): `identity number: Int`, and a constructor that returns `Unidentified<Order>` leaves the identity to a store's `insert`, for any aggregate.
     What a store cannot give is `E0226` at the `insert`.
- Before that: "Remember what a name was set to" (Niklas 2026-12-25: "yes"; G12 below, SPEC §7.61.3), in three pull requests.
  1. Done: what a name or a field is set to is known
  of it as what a test tells is, with every part of the value (`note := 3` and then `note + 1`; `pay := Card { ... }` and then `pay.number`), until something may
  have changed it. It takes nothing away: `note is none`, a `when` and `else` are still right after it. With it a fix: `x else 4` where an option is asked for gave `x` and never `4`.
  2. Done: in a function for any type, values and tests with a call of another such function in them tell as much as in any other function (`if same(n) is none
  { return d }` and then `return same(n)`), and a mistake there is reported in the terms of that function (`T`, not `String`), also where nothing uses it; and a body
  that sets very many places is checked about as fast as before G12 (300 of them: 0.4 s, was 1.5 s; a budget test).
  3. Done: through loops. What is known before a loop and at the end of every round is known in every round and after the loop, both what was asked
  and what was set, with loops in loops, a `return` in a round and actions called in it.
  With it: a test that says that a place is not what it was set to takes nothing away from the lines after its block, and a called action that sets a field on
  some of its ways only leaves it known where both the old and the new say so.
- Before that: "Catch rules that contradict each other" (Niklas 2026-12-27: "Yes"; G11, SPEC §7.64), in two pull requests:
  1. Done: rules of one declaration that can never all be true are a build error (`E0306`), wherever rules are written that something else has to keep: the
     `invariants` of values, refinements, combinations, entities and aggregates, and the `requires` of functions, operators, constructors, actions and deletions,
     with what the types they read say. Where the prover cannot tell, the program is accepted.
  2. Done: a line of an action, a constructor or a deletion that never has what it needs, whoever calls it, is `E0310` there (SPEC §7.64.6): `requires`
     a closed order and then moves it from open, or `n > 5` where the action it calls requires `n < 3`.
- After that, in the same thread: a small fix, done: an aggregate or an entity without a constructor may have a start state with fields (`state S { start Open { n: Int } }`),
  which stopped `entia check` with "cannot work out the constants: failed to compile". No other kind of field in a state, an aggregate, an entity or a value stops it so.
  With it: what a line in an `if`, a `when` or a loop needs is known after it too (`if n > 0 { self.small(n) }` and then a call that contradicts it),
  and the message of such a line says "never holds here".
- Before that: "Stop recompiling Z3 in the checks" (Niklas 2026-12-27: "move that small fix up?"), in two pull requests:
  1. Done: every job on GitHub that builds Rust links the library of the Z3 release (`scripts/z3.sh`: the version `Cargo.lock` names, its download
     checked against a fixed checksum) instead of compiling Z3, which took 15 to 24 minutes in each of three jobs when a changed
     `Cargo.toml` or `Cargo.lock` emptied the cache; with an empty cache they now build in 1.3 to 3 minutes. `cargo build` and the install scripts on one's own computer compile Z3 as before.
  2. Done: shorter checks. The job "Lean, tests and audited conformance" took 18 to 26 minutes, each part of it already on all four
     processors. Its parts now run in jobs of their own (in `scripts/check.sh`;
     divided anew 2026-12-28, see above), with every test and case as before. A run on main is no longer stopped by the next merge: it saves the caches that pull requests start from.
- Before that: "Prove long actions with many ifs" (Niklas 2026-12-26;
  G10, "Left by G10" below, SPEC §7.19.8): each `if` is settled before the next, in every kind of body, so a row of `if`s takes time that grows with their number: 32 that change lines and one total take a few seconds, where 8
  were `E0311`. Before it "Accept more types that fit" (Niklas
  2026-12-26; G9, "Left by G9" below, SPEC §7.63.7): a `List<Int>` is a `List<Positive>` where every
  item is proved to be one, and so for whatever a type holds; a choice fits a bigger choice; a field of a
  shape takes what becomes it; `Card` fits a limit by the `<` of `Payment`; a `where` may keep nothing.
  Before it "Make all comparisons work where `<` does" (Niklas 2026-12-25; G8, "Left by G8" below, SPEC §7.24.4).

Next: the plan "Close the gap between language and prover" (written 2027-01-02 from trials on main e3714688 with the questionnaire app, the examples and the test programs; the whole of it, with what was measured:
https://claude.ai/artifact/FHcBDCFEAjUjDgv53iVZ4N). What it found: the language need not become smaller. Most ordinary code is proved; what is refused falls into a few groups, each with a cause.

Decided by Niklas:

- A call is proved only from what the function promises, never from its body, `standard` included (2026-12-30). A function that is one `return` promises `result = <expr>` by itself. A body is read only when its own function is proved.
- `all`, `any`, `contains`, `count` with a test, `sum` and `take` become `intrinsic` (2027-01-02), beside `count`, `at` and `append`: promises are written with them, so they can have none of their own. They lose their
  bodies in `standard`; the prover knows them by a fixed set of facts, the same for every program, which Lean proves of its own definition of each. Nothing changes in what one writes. The list does not grow further without his yes.
- No name is known that is not `intrinsic` (working rule 13). Main knows `count`, `at` and `append` by name, all three `intrinsic`; the stores `FileDb` and `MemoryDb` are known by name too ("To review with Niklas"), which no step here changes.
- Nothing new goes into the language until the gap is closed (2026-12-30), beside what is named here.
- Every step is built with Opus; a step runs on Fable only if he says yes to that step. Asked and open: step 9.
- Errors say what could not be proved, where, what was needed and what was known there, with no search for a line to suggest (2026-12-30).
- `assume`, if it is needed, is strict: what can be proved is to be written as a `fact`, what an example shows to be false is a build error, and only what the build cannot tell is checked when the program runs (2026-12-30).

Each step is merged by itself after its own review and reports the count; Niklas can stop after any. Size in pull requests: S is 1, M is 2 or 3, L is 4 to 6.

A. Holes in the prover as it is (Niklas said "Go"). Step 2 closed 70 of the 151 that the count said are not proved; steps 4 and 5 closed all but 11 of the rest.

1. (Done, see above: "Count what the prover can prove".)
2. (Done, see above: "As many pass as there are" gives "all pass".)
3. (Done, see above: "Prove lists with equal keys".)
4. (Done, see above: "Know more inside a lambda".)
5. (Done, see above: "Prove unique keys everywhere".)
6. The error for two overlapping cutoff rules points at those two rules. S.

Then, before step 7 (queued by Niklas 2026-12-31, "queue it", and again 2027-01-02):

- "Require imports for commands" ("commands needs imports, i am surprised that it is not already in the language"). The rule: a file uses something from another folder only through an import that names it, for every kind of declaration, commands too
  (SPEC §1.5.1 says today that a command is not imported). Saying what a folder exports is not part of it. S.

B. Callers see only promises.

7. A function that is one `return` promises its expression; any other function of a program is seen only through its `ensures`. A promise is used inside `all` and `any` too
   (left by step 3: `ns |> all(lambda n => twice(n) >= n)` in an `ensures` is `E0311` where `twice` calls itself and promises `result >= number`; of what a value read out of a list keeps it is known). The error says what was needed and what was known. About 50 test programs get an `ensures` written; the questionnaire app needs none but for `answer`. M to L.
   Open, for Niklas to decide before this step starts (from step 4): what does a function call the lambda with that it is given? `rows |> ofFull(lambda row => row |> at(0))` is right because `ofFull` calls it only with rows of the list that are not empty. Today the build reads that from the body of `ofFull`, which after this step would be an exception to "never from the body".
   - Worked out by the build, as a promise that is not written, as `result = <expr>` is of a function that is one `return`. Nothing changes in what one writes. But a change in the body can make a caller far away fail, with no promise that says why, and where the build cannot work it out (a function that calls itself, a loop that adds up) the lambda has to be right for anything:

     ```entia
     function ofFull(rows: List<List<Int>>, change: function(List<Int>): Int): List<Int> {
         var out: List<Int> := []
         for each row in rows {
             if count(row) > 0 {
                 out := out |> append(change(row))
             }
         }
         return out
     }
     ```
   - Written by hand, in a block of its own (the form is only an example). One sees the promise, it does not change unnoticed when the body does, and it also covers a function that calls itself and a loop that adds up. But it is new in the language, and each list function of `standard` that takes a function needs one:

     ```entia
     function ofFull(rows: List<List<Int>>, change: function(List<Int>): Int): List<Int> {
         calls {
             change: lambda row => count(row) > 0 and rows |> contains(row)
         }
         ...
     ```
   Claude recommends the first: ordinary code needs nothing more written, and the two cases that only the second covers are rare. The second can still be added later for those. The build reads it in one place, so that either can be put there.
8. Words that promises need and Entia lacks: two lists have the same items, a list is in order, something holds at every position. Each an ordinary function in `standard`, each shown to Niklas on a card of its own before it is built;
   if one needs more than a promise, its card says that it would be `intrinsic`. M.

C. Lists described once.

9. Nothing new yet: the fixed facts about lists go into the compiler behind a switch, and the count is run both ways. It goes on only if the new way proves at least as much in every group and is not slower. With it the six functions above become `intrinsic`, in the compiled code and in Lean too. L.
10. `where`, `select`, `areUnique`, `allPaired` and `first` are seen only through promises: `where` keeps as many as pass, every kept item is from the list, nothing that passes is left out; `select` gives each item's result at its position. With it a list that `orderBy` gives inside another list has the same items (left by step 2: `outer |> all(lambda o => o.items |> orderBy(...) |> count(isOpen) = o.items |> count(isOpen))` is `E0311`). M.
11. Totals: one more line, one line changed, a total of some lines is at most that of all where none is negative, two opposite tests count up to all. M.
12. An error for a rule that is false shows real items, not only how long the lists are. M.
13. The new description is the only one: the old mechanisms are removed one per pull request. Nothing new is proved; checks get faster and no longer break when nearby code changes. L.

D. Loops.

14. A loop that is a list function in disguise is read as one, with no guessing: a running total, appending with or without an `if`, a flag, a count, the highest, a `return` in the loop. By its shape, never by a name. M.
    Found in the questionnaire app (2027-01-02), for this step or step 15: what a function with a loop has checked of the order of a list ("this question comes before every one it skips") is not used in each round of another loop over the same list.
    `askedQuestions` could be one line, `definition.questions |> where(lambda question => question |> isAsked(definition.skipRules, answers))`, but `answer` is then `E0311` on both its promises: that an answer leaves the earlier questions as they were is not known. One loop rule that was tried was not proved either, and took long to check; a better one may be enough. The app builds without this.
15. A written loop rule says what is true of the list when the loop is done, and the build checks it round by round with the items so far in place of the list. Niklas sees it on a card with his own loops first. S to M.
16. The guessing is removed, and 32 test programs get a written rule. Niklas decides after 15. M.

E. Help where a proof is too hard.

17. `fact`: proved where it stands, known from there on. S to M.
18. `assume`, in the strict form above; its form is shown on a card first. `answer` of the questionnaire app uses it, and the special mechanism that matches two loops is removed. M.

F. Functions that call themselves.

19. "Let functions walk through trees": the build sees by itself that a call is on something smaller: a shorter list, a part of a value, a tree, two numbers in order, also through a lambda. M to L. Its scope from before: a function may use its own promise for the part (step 2 for calls). With it what is said of
    every part of a tree is known, a tree may have more than 1,000 written parts, and its children may be made by a `select` or a loop
    (`Tree { item := 1, children := xs |> where(lambda x => x > 0) |> select(lambda x => leaf(x)) }`), and two lists of such trees are equal where their items are (SPEC §7.46.14).
20. `variant` for what is left, on a card first. It may turn out not to be needed. S.

Beside the plan (queued by Niklas):

- "Index lists with `[ ]`" (2026-12-30: "queue it"), after step 10, since `at` is one of the functions lists are described with: `options[picked]` in place of `options |> at(picked)`, and `at` goes. One `intrinsic operator "[]"` in `standard`, for lists
  by position (with `inRange` in its `requires`; it gives the item, never an `Option`) and for entities by identity, as `self.lines[line]` today; a program's own types may define it. It always takes two: the collection and an index, which is any value, also one with several fields
  (`board[position]`), never an entity or a function. Changing something through it (`self.lines[line].status := ...`) stays the compiler's.

After the plan, in this order (queued 2026-12-25 to 2026-12-27; the numbers are those from then, which other parts of this file use):

7. "Remember what holds in one case" (found by G12, 2026-12-27): what is known on one side only is kept with its condition. After
    `if pay is Card { if pay.exp is none { return 0 } }`, a later `if pay is Card { ... }` knows that `pay.exp` is a number; the same after an `if` or
    a loop that may leave `pay` a `Bill`, and from a `requires` with `implies`. For options, choices, states and what `try` gives. It may be used
    only where `pay` is known to be a `Card`: a field that several cases have, or lack, is read in one way for all of them (`pay.exp` is `none` for a `Bill`),
    so "`pay.exp` is a number" on its own would accept wrong programs.
10. "Let shapes fit entities and aggregates". A shape that asks for fields only counts as one for
    `Value` today (SPEC §7.24.3): settle there what its limit is, since `=` follows from it.
12. "Allow type parameters on every value".
13. "Prove generic functions for every type" (left by G11, 2026-12-27): what has a type parameter that a shape limits (`Item: Ordered`), or takes a function, is
    proved for the uses a program has only, so a false promise or contradicting rules in one that nothing uses are not found. One type
    stands for all that fit the shape, with its fields and with operators and functions nobody knows, and each parameter that takes a function has its own.
    With it: a declaration that can never be made or called because of one use of another in it (`Triple<Bool>` of three different items) is an error there.
14. "Sort types whose comparison has requirements" (Niklas 2026-12-26): any operator or function that a shape asks
    for may have a `requires`, and a generic function asks its caller for it. So `max` and `orderBy` take a
    `Money` whose `<` requires one currency, where all are proved to have it.
15. (Step 19 of the plan above: "Let functions walk through trees".)
16. ("Remove the old ways to prove loops": steps 13, 14, 16 and 18 of the plan above.)

To review with Niklas (nothing queued):

- Texts, together with formatting (Niklas 2026-12-25: "we need to revisit it later together with formatting"): how a value is
  written in a text (width, digits after the point, the form of a date), whether a state or a choice may be written, and how two texts with `{ }` compare:
  `"{a}" = "{b}"` is false also where `a` and `b` are equal, as the names in the braces are part of what is compared (SPEC §7.31.5).
- What can call what (actions, constructors, deletions, commands), and whether anything is
  private (Niklas 2026-12-26: "all this what can call what needs a bigger think anyways").
  Today: an action is called by commands and by the actions of its aggregate, a deletion of an
  aggregate by commands only, a constructor from every body; nothing is private. Actions on
  entities wait for this.
  Niklas wants something better than public and private (2026-12-31), and it is "not important right now". The direction, "not totally sure yet": a line above a declaration says who may use it, `export to sales` or
  `export to billing { command sendInvoice }`; with no such line it stays in its own folder, as he wants everything explicit. Eiffel's selective export is the model. Turned down: `only for`, `used by`, `allow`, a block in the body, a file of its own.
  Open: whether its own folder has to be named, whether a subfolder is one of its own, and the word for such a folder ("area" proposed).
- A rule for a forgotten `FileDb.save` (point 1 of "What to watch for" below).
- The compiler knows the stores by a fixed list of names (`FileDb`, `MemoryDb`), and `E0299`
  is built on it. Niklas finds that weird: a store should be something a library can declare.
  With it: whether a store can tell the build what always fails, as
  `MemoryDb.delete(order.purge())` after `FileDb.get`, `NotFound` on every run today. Taken out
  of "Catch more always-failing calls when building" for that reason (Niklas 2026-12-25: "wrong
  store makes assumptions about the stores which we won't know anything about in the future?").
- How a store says in its own `insert` which identities it gives (Niklas 2026-12-27: "It is up to the store what it allows", "it should be
  obvious to the language when declaring the store methods signature"). Shown to him, "not sure": `insert(unidentified: Unidentified<Aggregate<Int>>):
  Aggregate<Int>`, an aggregate whose identity is an `Int`. It goes with the point above: today the compiler knows it of `FileDb` and `MemoryDb`.
  Also known to the compiler by name around it: that `insert` is the one operation with two forms, what `withIdentity` does, and
  the fields of `Unidentified<...>`, `Identity<...>` and `Deleted<...>`.
- Whether a calculation too long for the build to follow (SPEC §7.62.3) should be `E0304
  too-complex` instead of left to the run. Left as it is "for now" (Niklas 2026-12-25): it would
  refuse correct loops of many rounds. The strict form is a proof that every number fits.

After all of the language work above: a talk with Niklas about reworking failures, the rework
of the AUDIT console app (moved down, Niklas 2026-12-27: "i would rather that we do more language
work over the next 1-3 days"), and last the web demo for developers.

Built, all its parts merged 2026-12-25 (what each left open is listed here):

- "Make the syntax work everywhere" (thread "Find gaps in the basic
  syntax"; planned and agreed with Niklas 2026-12-23): the four rules of
  working rule 11 for the whole language, in three pull requests, one
  after the other, each removing the old forms it replaces. The plan's
  three parts (Niklas said yes to each): the grammar with one body, one
  statement list and one expression list for every declaration, and a
  table of what each kind may do (a line in an action sees the change
  made above it, as in a function); failures (`fail` a declared value,
  only in commands; `try` before a call keeps its failure as a choice
  for `when`; every `requires` and every move's starting state proven
  when building, so `NotEnabled` and the actions' `NotFound` and
  `DuplicateKey` are gone); the build plan:
  1. One body inside, in two pull requests (split 2026-12-23):
     1a (done, merged 2026-12-23, pull request 66): the prover proves
     every rule once over the aggregate an action gives back. 1b (done,
     merged 2026-12-24, pull request 67): inside the compiler, actions,
     constructors and deletions are function bodies, read top to bottom (a
     line sees the change above it); the run form, prover, code generator,
     Lean executor and both state checkers read only that form, and the
     prover knows the aggregate after a call. See item 4 for what it closed
     and what is still open.
  2. One grammar, in three pull requests (cut 2026-12-24):
     - 2a (done, merged 2026-12-24, pull request 68): SPEC section 3 is one grammar
       (one form of body, one list of statements, one of expressions) with
       a table of what each kind of declaration may do and why (§3.6). The
       parser has one reader for every body, and the old ones for actions,
       loops in actions, constructors and deletions are gone, in the syntax
       tree too. A test reads the grammar out of SPEC.md: it takes exactly
       the files the parser takes, and random programs written from it
       parse; so do files of the repository with words changed at random.
       An entity belongs to the aggregate it was put in (`E0301`, SPEC
       §7.14.3), which the rules proved about states rest on; an entity's
       deletion takes arguments and runs its whole body. New for a program: every statement in every body (`var`,
       `when`, both loops, `return` anywhere, several places at once),
       `lines[identity]` as a value in any body with any expression in the
       brackets, any expression as an argument of `append`, `remove` and a
       private action's call, a type for each of several names (`let a, b:
       Int := x, y`), a rule that reads what the rules above it say is
       there (no more since G27, SPEC §7.19.9), `let made := Line { ... }`
       and `return made`. `none` is a reserved word like `true`.
     - 2b (done, merged 2026-12-24, pull request 69; the order of 2b and 2c was
       swapped, told to Niklas): failures are values, SPEC §7.60. `fail
       value` ends a command; `try` before a call, with a `when` over what
       it gives, goes on. What a command can fail with is worked out and
       shown by `entia check`; the failures of the standard library are
       values too (`standard.failures`), written as `fields` in the JSON;
       a caught call's changes of the stores and its deferred calls are
       undone. Same meaning in the prover and Lean. Closed on the way: a
       call's promise counted before the call too, so a command that never
       ends could prove anything (SPEC §7.60.7).
     - 2c, in two pull requests (cut 2026-12-24):
       - 2c-1 (done, merged 2026-12-24, pull request 70): what a call of an
         action, a
         constructor or a deletion needs is proved where it is written,
         SPEC §7.15: each rule of `requires`, a move's starting state, that
         an entity looked up is there, that an identity appended is new in
         the whole aggregate, and that the entities a constructor is given
         differ. An entity that is read is the same need as one that is
         changed. First in the body that needs it, then at every call.
         `NotEnabled`, and the actions' `NotFound` and `DuplicateKey`, are
         gone, from the generated code and Lean too; `E0246` is `E0310`.
         That an aggregate's entities have identities of their own is a
         fact the prover uses. Examples and cases test first and `fail`.
       - 2c-2 (done, merged 2026-12-24, pull request 71): a constructor is a function,
         called in any expression of any body, invariant, rule and constant
         (SPEC §7.25.4; in a circle `E0248`), inside the compiler and Lean too:
         `creates` are places among the functions, a call is a `Call`. A
         deletion's result is kept in a `let` and reaches its store on every
         run that goes on, once (`E0299`, `E0244`, §7.28.3);
         `Unidentified<Order>` is a type that functions take and give;
         `insert`, `delete` and `withIdentity` take any expression.
         `private constructor` (§7.25.6). Lean asks at each append that
         identities are new (was only asked of what the whole action gives).
     - 2d (done, merged 2026-12-24, pull request 72; thread "Write own
       fields with self"): in an action and a deletion, of an aggregate or an entity,
       their `requires` included, what is of it is written `self.`:
       `self.total := n`, `self.status: Open to Closed`,
       `self.lines[line]`, `{self.total}` in a text (Niklas: "maybe self
       instead of this?"). So a change that stays does not look like a
       change of a local, and a parameter, a `let` or a loop may have a
       field's name (`E0285` is retired). `self` alone is the whole
       aggregate, a value (SPEC §7.12.11). A field's name alone is `E0225`
       there with `self.` as the fix. Declarations and their invariants
       keep bare names (Niklas: "i don't want this. for the aggregates and
       the entities"); constructors, functions and commands have no `self`.
       A private action is called `self.recount()` (Niklas's yes,
       2026-12-24). Examples, cases and guide moved over; every accepted program
       has the run form it had. New for a text in any body:
       `{name.field}`.
  3. Expressions everywhere, in four pull requests (cut 2026-12-24):
     - 3a-1 (done, merged 2026-12-24, pull request 73): what a
       command calls is a value like any other, SPEC §7.26.4, §7.52.3,
       §7.60. An operation, a command and `try` stand in any expression of a command
       (`Console.write(askName())`, `return try openOrder(id)`), done in the
       order they are read and left out where their value is not needed;
       `try` gives a choice where one with a case for all it can give is
       expected. Added by Niklas 2026-12-24 ("make sure we deal with these
       later on"): any declared value can be a failure, an enumeration too
       (`fail PaymentProblem.declined`); what a command's `ensures` promises
       stays known after a loop that calls it, also after `try` (SPEC
       §7.46.9). With it a loop that returns and changes a `var` is read
       exactly, and a `var` a round gives a value of its own holds the last
       one after the loop (§7.46.10).
     - 3a-2 (done, merged 2026-12-24, pull request 74): an aggregate is a value like any other in a
       command, SPEC §7.28.2: a list, an `Option`, a loop over a list, a `var`,
       a parameter or another command holds one, actions are called on it
       there, and it reaches a store from there; `Unidentified<...>` and what a
       deletion gave the same way. What may not happen is that an old one is
       gone on with: after a change by one name, every other that may hold the
       same aggregate is out of date (`E0303`).
     - 3b-1 (done, merged 2026-12-25, pull request 75): what is one of a few (an option, a choice, an
       enumeration, a dimension, what `try` gave) is asked in one way everywhere,
       `is A or B` and `when` (SPEC §7.61), and what a test, a rule or a move tells
       is known in one way wherever it was told, until something it reads is
       changed: of every expression worked out from names, literals and
       constants (a name, a field, an entity by its identity, a call of a
       function), also in a `lambda` and through a test kept in a name; a field
       of a state is read wherever the state is known, in every body. An order
       with a choice in it is kept in a store.
     - 3b-2 (done, merged 2026-12-25, pull request 76): a state is a value (SPEC §7.1.3:
       `let before := order.status`, a field, a list, an `Option`, a parameter);
       any type of a value is a case of a choice (§7.29.2: an enumeration, a
       refinement, a list, `NotFound<Identity<Order>>`), so `try` gives a choice
       before any call; a field the cases left share is read (§7.61.3); any
       expression in a text (§7.30.2); `<` on text, dates and instants (§7.17.7).
     - 3c-1 (done, merged 2026-12-25, pull request 77): an operator
       is a function with a symbol for a name (item 6 below, whole: SPEC §7.20),
       one way to find which function or operator is meant (§7.24.5), and a type
       parameter stands for what all arguments together say, in any order, or
       else for what the place asks (§7.22.4).
     - 3c-2 (done, merged 2026-12-25, pull request 78): a function is a value (SPEC §7.39,
       §7.50): kept in a `let`, a `var`, a list, an `Option`, a field, a state or a
       case of a choice, given to every body, given back, compared, and called
       where it stands (`pick(true)(3)`, `value |> rule.score()`); a function type
       is written wherever a type is, and any function is given by its name, as a
       lambda that calls it. With it part 3, and this build, is whole.
  Left by 2a (rule 9; each with the part that takes it):
  - (Closed by 2c-2: constructor calls anywhere, a deletion's result in a
    `let`, `private constructor`. `private deletion` is refused by meaning,
    `E0243`.)
  - (Closed by 3b-1: `when` and `is` on a field, a `var`, states and an
    option, and by 3b-2: a state in a `let`.)
  - `ensures` of an action, a constructor or a deletion (`E0900`; not
    queued): what it would say of the aggregate is said by invariants
    today.
  - An entity read out of an aggregate is put in no other one, nor in
    another list of the same one (`E0301`): make a new one with a
    constructor. Moving one with its states is parked (CONTEXT "Moving
    entities").
  - A list of entities replaced whole (`self.lines := [...]`, `E0900`), and,
    inside a loop over a list, a change of that same list by identity
    (`E0235`, its reason is in SPEC §7.14.4).
  - (Closed by 3b-1, was left by 2d: a field of a state in a rule after the test
    that tells it, and of an entity's state anywhere.)
  Left by 3b-1 (rule 9; not queued):
  - (Closed by G12: an assignment tells what it sets, SPEC §7.61.3.)
  - What a command or an operation gives is another value each time: `if
    FileDb.get(id).note is none` tells nothing of a second `FileDb.get(id).note`.
    A `let` names it. The same of a call in which a `lambda` is written.
  - After a move of a line that a function of the order finds
    (`self.lines[firstPicked(self)].at: ...`) its new state is not known: the
    function may find another line now. Keep the key in a `let` first.
  - What it refuses that was accepted: `f := place.f else e` in a move whose
    sources all have a field `f` that is no option (`E0226`): the state is known
    there, so there is nothing for `else` to do.
  - Two forms stay inside. A `when` over a choice with one case per block is
    `Match`, every other one a chain of tests: a `Match` names the value of the
    case once, and failures and kept calls are made of it, with Lean theorems
    of their own; moving it over is a change of the proofs only, with nothing to
    see in Entia. And where an operator, one of several functions of a
    name or a type parameter is picked by the type of an argument, the checker
    finds that type without checking the argument (a check reports, and records
    what is to be proved), with what is known of it for names, literals, fields,
    entities, constants and calls of functions without type parameters.
  Left by 3c-2 (rule 9; not queued):
  - What is stored keeps no function: a field of an aggregate or an entity, or of
    a state one is in, is `E0900`; nor does a failure of a command.
  - (Done 2026-12-26, G6: a function of one type is one of every type it can be called as.)
  - An operator, a constructor and an operation are not given by a name: a
    lambda calls an operator or a constructor. An operation is called by a command
    only, not in a lambda (`E0277`).
  - A lambda is one expression; a function with a name has statements.
  - A chain gives its left side to the first arguments written after it: `3 |>
    adder(4)()` calls `adder(3, 4)`. What a call gives is chained into with
    parentheses: `3 |> (adder(4))()`.
  - A refinement of a function type has no type parameters, as no refinement has
    (`E0900`, §7.49).
  - A function that is called again through a function it gives back is refused
    (`E0248`), also where it would end: `again(k: Int)` that gives `lambda n =>
    again(k - 1)(n)`.
  Left by 3c-1 (rule 9; not queued):
  - `=` and `/=` are not declared by a program (`E0253`): equality of every value
    is what the proofs rest on.
  - The symbols are those of the grammar; a program adds no new ones.
  - (Done 2026-12-26, G6: a `List<Card>` is given where a `List<Payment>` is expected.)
  - A literal among values is read as they are: `[0, positive]` is a list of
    `Positive` and `0` is refused; `let all: List<Int> := [0, positive]` says
    otherwise.
  - (Closed by item 11 for a file that does not import `standard`'s: a function of
    the program for a wider type takes a call that `standard` has the name of.
    Where both are seen, the function that the compiler provides is meant.)
  - Two functions or operators that fit a call equally well are refused
    (`E0247`, `E0255`), as nothing says which is meant: `add(a: Positive, ...)` and
    `add(a: Small, ...)` for an `Int`. There is no way to name one of them in the
    call: a `let` with the type written says it for an argument, and the type of
    the place where they give different ones. `[[1]] + []`, with a `+` for a list and
    an item and one for two lists, needs a name for the `[]`.
  - (Done 2026-12-26, G8: `card >= Cash` with only a `<` for two `Payment`s.)
  - (Done 2026-12-26, G5: a limit is checked at the call.)
  Left by G8 (`>`, `<=` and `>=` from `<`; the third is queued, the others follow from what is meant):
  - `=` and `/=` stay as they are: a program declares none (`E0253`), and `card = Cash` of a `Card` and a
    `Cash` is `E0226`, as it is never true. (What `=` means of entities and aggregates is on hold.)
  - With only `operator "<"(a: Weight, b: Int)`, `weight >= 3` and `3 > weight` work and `weight > 3` does
    not (`E0255`): it is `3 < weight`, which nothing says. It takes an `operator "<"(a: Int, b: Weight)` too.
  - A type whose `<` has `requires` has all four, but does not fit `Ordered`, as a function for any
    `Ordered` type does not know what to prove (SPEC §7.24.3): no `max` or `orderBy` of such. A
    piece of its own, queued as "Sort types whose comparison has requirements".
  - In a file that does not import the program's `<` for a refinement, `a < b` is the `<` it does see, that of
    `Int`, while `orderBy` follows the program's. There will always be this: what a file does not see changes
    nothing in it (SPEC §1.5.3.1), and a generic function gets one operator for a type, whoever calls it.
  - The body of a program's own `operator "<"(a: Int, b: Int)` has no library comparison of `Int`s to use: `a > b`
    there is that `<` again. It says it in another way (`a - b = 2`), or calls a function of another folder.
  Left by G7 (actions that call actions; not queued):
  - An action gives nothing back to the action that calls it: `self.recount()` is a line, not a value.
  - Entities have no actions (on hold, "What can call what" above).
  - What the proofs do not follow, with or without a call: that a sum over a list only grows
    when a loop appends to it, where the total is worked out after the loop and not in it (a rule like
    "a closed order's `total` is above 0"). It is `E0311`; a call in each round, or a `requires`, helps.
    (Done with this: a sum after several appends in a row, in an `if` or through many calls; three were
    refused before. The same for items removed, in any order with appends and changes; two were refused.)
  - (Done 2026-12-26, G10: a row of changes in one body, each under an `if` of its own.)
  - An invariant that is broken at a call inside a loop is `E0311` (not proved) and not `E0310` with an
    example.
  Left by G10 (rows of `if`s; limits there will always be, as no prover proves everything):
  - Where a rule stays broken over many `if`s, the ways through those count: a body that first appends each of its lines in
    an `if` of its own, and then counts them in as many others with the same tests, is proved for about four lines (three with `--certify`, none before) and
    `E0311` from there. A total that is changed right after its line, in the same `if` or in the next, has no such limit.
  - In a loop whose rounds change both a list and a total under an `if`, the loop's `invariants` say how they belong together, as for one
    `if` alone; then a row in the round has no limit either.
  - A row that is wrong is refused, but when it is long it can be `E0311` without an example and not `E0310` with one, and in a loop over lines
    it takes longer to refuse than to accept (six `if`s: up to 20 seconds). It takes about as long as before G10 or less, but that is long where a row
    removes many lines: 35 seconds for eight removals, 85 for fourteen (both over 100 before), most of it the search for a run that shows the mistake.
  - What lines after an `if` need is looked for up to the first call that may give nothing; what is needed further on is proved
    of the body read whole.
  Left with `--certify` on hold (Niklas 2026-12-27, "put the certify on hold for now"; taken up again with the
  incremental build, "Noted for later" below):
  - Switched off: no job on GitHub runs `scripts/check.sh certify` (the suite and the examples with `--certify`), nor does
    `scripts/check.sh` without a step's name. It is run by hand. The flag, its code and its cases stay, and it still never accepts what Lean did not re-check.
  - The conformance cases with `"certify": true` still run in both conformance jobs, as every other case: verdict, diagnostics and runs.
    Not checked there is what only Lean gives, in two cases: the `E0314` of `certify/not-rechecked` (without Lean the case must be accepted) and the
    `takenOnFaith` of `faith/certify`. The last line of a run says how many such cases it had.
  - Still run on GitHub: the Lean proofs, the reference and the comparison of the compiler with it, and the small tests of `--certify` itself
    (`cargo test`, a few theorems each).
  - A rule proved from a loop's `invariants` that are only proved in a later reading is accepted rightly, but that proof is not handed to
    Lean with `--certify`, and nothing is said of it (review of G10; not seen to happen). To do when it is taken up: record the
    proofs in `resting` (joins.rs).
  - To do when it is taken up: re-check the whole suite, as what is built until then is not tried with it. Known today:
    `rows/line-of-a-loop` (a loop over lines with ten `if`s) was not done after more than four minutes, as Lean gets
    13 MB of formulas for it, of 31 MB for the whole suite; and the limits named `--certify` or `E0314` elsewhere in this plan.
  Left by G9 (a value that can be shown to fit, fits):
  - What is said of each part of a value that holds itself and is not known, such as a `Tree<Int>` that a
    function is given, is not proved: such a `Tree<Int>` is no `Tree<Positive>` (`E0311`). Nor can a `requires` say it: a function that
    calls itself for the children of a tree is refused, as it is not known to end (`E0312`). One written out is proved to
    the last leaf, up to 1,000 parts in one proof; one whose children a `select` makes is not. A big piece of its own, queued as "Let functions walk through trees".
  - `xs |> orderBy(lambda n => n)` of a `List<Int>` whose items are known to be above 0 was no `List<Positive>` (`E0311`);
    it is one since the items of a list are followed (SPEC §7.46.16, §7.46.17).
  - A list of functions that nobody knows is no list of narrower ones (`E0311`): a limit there will always be, as
    nothing can be said in a `requires` about whatever a function is given.
  - An `n: Int` does not fit a limit (`<Item: Counted>`) that asks for `n: Positive`: a limit speaks of a type, not of a value.
  - (Left by G6, not queued.) A list that becomes one of a wider type is copied when the program runs.
  - (Done 2026-12-26, G9: the four that G6 left: lists proved item by item, fields of a shape, bigger choices,
    a `where` that keeps nothing.)
  Left by G5 (rule 9; not queued unless named):
  - A function limited to `Ordered` does not compare with `=`, as an aggregate with its own
    `<` is `Ordered` too, and so cannot call `contains` or `countBy` with such an `Item` (it could
    before), unless its header has it in a value (`List<Counted<Key>>`). There is no limit
    "`Ordered` and `Value`": one writes a shape `<Item: Value>` that asks for `<`. Decided by Niklas
    2026-12-26: a function limited to `Ordered` uses only what `Ordered` asks for.
  - A body that makes a value of its own type parameter (`Box { item := item }`) needs the limit
    `Value`, or a `Box<Item>` in its header; `Type` was enough before.
  - What an `Identity<Item>` holds is not known in the body: `id.value`, a literal and
    `Identity<Item> { ... }` are `E0226`; it is given on and compared. The fields of an `Item:
    Entity` come through a function given to it, until "Let shapes fit entities and aggregates".
  - A type parameter of a value limited to a shape or an entity is `E0900` ("Allow type parameters
    on every value"), and so is a shape limited by a shape.
  Left by 3b-2 (rule 9; not queued):
  - Three new intrinsics, provisional: `<` on `String`, `Date` and `Instant`; part
    of Niklas's planned review of the intrinsics.
  - Texts are ordered by character number only; the order of a language is
    not there.
  - A state is written by its name where its `state` is expected, never as
    `OrderStatus.Open`; elsewhere a `let` with the type says it.
  - A state or a choice is not put into a text (`"{order.status}"`, `E0226`): what
    it should read like is not decided; a function with a `when` says it.
  - An enumeration and its base are not both cases of one choice (`Size or Int`,
    `E0281`): each `Size` is an `Int` wherever one is expected.
  - What is known of a choice gives it the type of its case, so a list or a `var`
    made of it then has that type (`var next := pay` where `pay is Card` takes
    `Card`s only); `var next: Pay := pay` says otherwise.
  - (Closed by 3c-1: a type parameter stands for what the arguments can be read
    as, `same(Cash, payment)`.)
  - A state is no side of a combination (`value Seen is OrderStatus and Stamp`,
    `E0287`), as a choice is none: a side is a built-in value or has fields.
  Left by 2c-2 (rule 9):
  - (Closed by 3a-2: an aggregate in a `var`, from a list, a loop or another
    command.)
  - (Closed by item 8: aggregates made in a list or an `Option` that no store
    was given are in the result of the run.)
  - A rule that is needed two or more constructor calls below the one a body
    writes is reported as what that inner constructor needs, not by its name
    (SPEC §7.15.1); so a call asks no more things however deep they go.
  - (Closed by item 9: commands with stores and `Unidentified<...>` run in
    Lean.)
  Limits found in 2c-2 (correct code refused, not unsound; not queued):
  - Entities made from the entities of a list
    (`lines |> select(lambda line => OrderLine.create(line.lineId, line.quantity))`)
    are not known to have identities of their own (`E0311`), though `lines` do.
  - (Closed 2027-01-02 by "Know more inside a lambda": what is known around a
    `lambda` is known in it.)
  Left by 3a-2 (rule 9; not queued):
  - (Closed 2026-12-28 by "Make an order loaded twice the same": two items of one list are two where their
    identities are known to be, and so are the parts of a list divided in two.)
  - After a loop that changes the items of a list the list itself is out of
    date (`E0303`): there is no list of the changed ones unless the loop
    builds one (`done := done |> append(order)`).
  - Two `var`s that trade places in a loop (`let t := a`, `a := b`, `b := t`)
    may hold the same aggregate for all the build knows after the first
    round, so `a.add(1)` puts `b` out of date (`E0303`).
  - A list put in another order (`orders |> orderBy(...)`) and then walked by a
    loop that changes the items was `E0303`; it is accepted since G24.
  - (Closed 2026-12-28 by "Save changed orders explicitly": a command that changes a store
    names it in its `uses` block, and a command that only calls actions on an order it is given cannot fail with `NotFound`.)
  Left by 3a-1 (rule 9):
  - (Closed by 3b-2: an enumeration, a refinement and a value with its type
    arguments as a case of a choice.)
  - `defer` before an operation that gives a value (`E0900`, SPEC §7.32.3):
    nobody could read what it gives.
  Limits found in 3a-1 (correct code refused, not unsound; not queued):
  - What a sum of the answers of a command comes to is not known after the
    loop (`s := s + need(k)` and then `s > 0`, though each answer is above
    0): the loop's `invariants` say it.
  - A loop whose rounds may return on a test of what the rounds before left
    (`if found > 2 { return 0 }`) is known to return or not, not in which
    round; in the round that returns, what a call in the round before it
    promised is not known (`if x > 1 { return pos(n) }` before `x := x +
    need(n)`).
  - What round appended an item of a list is not known to be the round that
    gave a `var` its last value (`xs := xs |> append(k)` and `last := k`, then
    `xs |> at(2)` against `last`).
  - `--certify` may refuse (`E0314`) a true rule that needs one certain round
    of a loop in a loop, other than its first or last.
  Left by 2b (rule 9):
  - A `when` over what `try` gives names every case; one block for "any
    other", which passes the rest on, is not there (SPEC §7.60.9; not
    queued).
  - (Closed by item 9: that a store is undone when a call is caught is
    proved in Lean.)
  Limits found in 2c-1 (correct code refused, not unsound; not queued). An
  `if` right before the call settles each:
  - In a loop that adds, drops or changes entities, and after it, what was
    known of that list before is not (`E0311`), unless the loop's
    `invariants` say it: test inside the loop. The same of a field or a
    state that an action called in the loop changes; what none of them
    changes stays known.
  - After a call of another command, a need that is not proved is `E0311`
    without values, as every obligation there (SPEC §7.60.7).
  - Two texts put together from parts (`"{number}-1"`, `"{number}-2"`) are
    not known to differ; two that are all literals are.
  - An action takes an identity from one list of its aggregate to another
    only by dropping the entity first.
  - In a `lambda`, `self.lines[line]` with a `line` from around it is refused,
    also where the action's `requires` says that it is there: a `lambda`
    is a function, and knows nothing of what is around it. Read it into a
    `let` first. Part 3 takes it, with expressions everywhere.
  - An action that no command calls is not asked what it needs: the first
    call of it is.
  - A refused need takes one to two seconds to check (looking for the
    example), so a command with many wrong calls is slow until they are
    fixed (29 took about 48 seconds). `--certify` takes up to two minutes
    for a command that looks entities up by identities it is given, in
    lists it has added to and dropped from.
  Limits found in 2b (correct code refused, not unsound; not queued):
  - `--certify` refuses (`E0314`) a true promise that needs one particular
    round of a loop without a fixed end: `small: result < 10` after `for
    each i in 1 to n { if i > 3 { return i } }` and `return 9` (round 4).
    The solver proves it; Lean's tactics do not try that round.
  Limits found in 2a (correct code refused, not unsound; not queued):
  - A loop that changes entities by identity (`for each key in keys {
    self.lines[key].quantity := 3 }`), or a loop over owned entities that carries something from round to round
    besides plain sums, an early `return` or a `var` written into an
    entity whose rule needs to know it, is `E0311` until the loop says
    what it keeps (`invariants { quantities: self.lines |> all(lambda line =>
    line.quantity >= 0) }`). They must repeat every rule of the entities,
    those of entities inside them too (`weights: self.lines |> all(lambda line
    => line.parcels |> all(lambda parcel => parcel.weight > 0))`). The
    prover could try the entities' own rules
    as the loop's by itself.
  - Checking is slow for programs with many long commands (22 commands
    with loops inside loops took about 50 seconds), and for a very long
    action with loops in loops that calls another action with loops of
    its own from several of them (60 to 85 lines took from 10 seconds to
    minutes, 4 to 10 times less than before 2026-12-24). The prover reads
    a loop's body again for each thing it asks of it, and a loop inside
    once more for each of those: asking everything in one reading would
    end that.
  Together they replace items 4, 5 and 6 below, and parts of 7 (calls
  proven) and 9 (one Lean executor for every body). State moves,
  `lambda` and list append keep today's form (Niklas has not decided).
- Done: step 1, one kind of condition (pull requests 59, 60, 61,
  2026-12-22); step 2, one kind of command (pull request 62,
  2026-12-23); step 3, a type name means the whole thing (pull request
  63, 2026-12-23); the store deletion (pull request 64, 2026-12-23);
  step 10, what each build takes on faith (pull request 65,
  2026-12-23); "Make the syntax work everywhere" (items 4, 5 and 6; pull
  requests 66 to 78, 2026-12-25); "Free standard names you don't import"
  (item 11; pull request 79, 2026-12-25).

The scope of the older items by number (their order is above; reordered by Niklas 2026-12-22, "for now yes",
after the thread "Make the queued steps general" found that seven of the
ten steps queued before were pieces of three general rules; rule 10):

1. (Done: pull requests 59, 60, 61.) One kind of condition (replaces "Mix states and data in every rule").
   A test of states is an ordinary `Bool` expression and works wherever
   one does: `let done := status is Shipped`, `for each line in lines
   where line.status is Open and line.quantity > 0`, `lines |>
   all(lambda line => line.status is Shipped and line.quantity > 0)`, a
   deletion's rules, an `if` inside `for each` that tests states and data
   both, and an invariant that tests an owned list together with data
   (all `E0900` today; the lambda with two tests is `E0900` in an
   action's `requires` too). `when` and `is none` work on any expression, not
   only on a name (`E0900` on an expression or a `var` today). Inside:
   the tag rules with data leaves (ast `Expr`, run form `TagExpr`, `If`
   beside `IfData`) go; the state checker takes its tests of states out
   of the one expression, as an action's mixed `requires` does today
   (`tests`, §7.7.1). Merged by layer: the prover and Lean take the one
   form first, then the front end moves over and the old form is
   removed, so a program never has two forms.
   - [x] Part a, 2026-12-22 (SPEC §7.7, §7.7.1): every rule and
     condition is one `Bool` expression in the front end (one kind of
     invariant and rule, one `if`; `where c` is `if c`). A test of the
     aggregate's states anywhere in a value is worked out on its tags
     before the step (one `Bool` per dimension and state); a
     test `e.d is S` of an entity reads the entity, also in a lambda
     with several tests. Works in `let`, lambdas, `where`, an `if` in
     `for each`, invariants that test an owned list with data, and an
     aggregate's deletion. `when` and `is none` take any expression.
     Lean types `e.d is S` inside a function. Cases
     `rules/states-and-data-everywhere`, `choices/when-on-expression`,
     `rules/entity-deletion-data-not-yet` (now `rules/entity-deletion-data`).
   - [x] Part b, 2026-12-22 (SPEC §7.7.1, §11.3, §12.3): inside, one
     `if` and one kind of rule in the run form, the code generator, the
     prover, both state checkers and Lean. A condition or rule keeps its
     tests of states and reads its part on data as a value worked out
     before the step (`Value` outside a loop: a let slot or one of the
     action's `rules`; `Data` inside); the checkers take each branch where
     it may hold (`TagExpr::bound`, Lean `LExpr.bound`). `IfData`, the
     rule's `data` field, Lean `DStmt.ifData` and `dataGuard`, and the
     Rust checker's per-way copies of an action (`data_variants`) are
     gone. Proved in Lean: `testExpr_fill`,
     `LExpr.bound_wf`, `execD_ok` with the filled rules. Case
     `rules/one-rule-form`. Review round 1: a rule or an `if` that mixes
     data with a test over a list was lost to the prover; a rule is now
     its value, and the prover reads each test over a list in a condition
     as one more unknown `Bool`, so the part on data stays exact (case
     `rules/list-tests-with-data-proved`); since step 4 as the test itself.
   - [x] Part c, 2026-12-22 (SPEC §7.7, §7.25.2, §7.25.4, §11.3, §12.3):
     a rule of an entity's deletion may read the entity's data, mix it
     with tests of its states, or test the entity's own lists (`E0900`
     or a panic before). Each such rule is typed once on the entity's
     fields (as its invariants are) and worked out before the step on
     the entity the drop's keys name, at any depth (`ListFind`, `ListAt`,
     `Choose`), into a let slot; the drop's rule is that `Value`, so the
     executor, both state checkers, the prover and Lean read the one rule
     form (Lean `RStmt.fillValues`, `execSs_fill_false`,
     `stepR_fillValues`). A key that names no entity gives `true` and the
     drop fails `NotFound`. A test of states kept in a `let` is read where
     its name is used as the `let`'s own test, through any chain of
     `let`s (both read the states before the step). Review round 1: a
     test of states inside a list test's lambda that is not of the item
     (the aggregate's, a `let`'s, an outer loop entity's) is the same for
     every item, so the list test is read on both ways of it (correct code
     was refused, on main too). Cases `rules/entity-deletion-data`,
     `rules/entity-deletion-data-called`, `rules/states-kept-in-let`,
     `rules/states-kept-in-let-broken`, `rules/states-in-lambda-broken`.
     Left out then (told to Niklas), done since: an action that others
     call and that drops an entity whose deletion reads data (G7). A drop
     inside `for each` is not in the grammar (`line.parcels[p].drop()`
     is `E0100`); it comes with changes by identity at any depth (step 5).
   - Review round 1 (2026-12-22) widened part a: an `if` / `where` with
     data takes `then` where it may hold and `else` where it may fail,
     as `requires` reads it; every condition around a loop's value is an
     expression (the loop tests lifted on their own, `each_tests`, are
     gone, and with them `E0900` `aggregate test in for each`); no limit
     on the tests of states; `when` / `is none` on a `var`; `order.status
     is Placed` in a command with effects; `total is Draft` is `E0226`
     everywhere. Cases `rules/states-in-commands`,
     `rules/state-test-errors`, `rules/data-if-else-reading`,
     `rules/loop-conditions-as-expressions`. Round 2: a condition in a
     nested loop may test the states and lists of the outer loops'
     entities, alone or mixed with data, at any depth (it panicked or was
     `E0225`); case `rules/outer-loop-states`.
   - Left to step 2, done there: the older commands without effects had
     no expressions, so a test of states there waited for the one kind
     of command.
2. (Done: merged 2026-12-23, pull request 62; thread "Make all commands one kind".)
   One kind of command (decided 2026-12-22; Niklas: "there should only
   be one kind of command where effects are optional"). The rule: every
   command is `command name(parameters) { uses { ... } statements }` with
   the `uses` block optional, and its body is the one command body
   (§7.26.4, §7.28.2, §7.54): anything one command can do, every command
   can; only a call of an operation needs its effect in `uses`. The
   older commands without effects (§7.16), which take only literals and
   whose entities are worked out when the program is checked, are
   retired, and every program, case and example moves over (no
   migrations). Every place that tells the two apart goes: the parser's
   two forms, `commands.rs`, the run form's `RunCommand`/`Step`/`Lit`,
   the code generator's second command path, the CLI's two ways to run,
   Lean's `Step`/`Command`/`run` beside `Effects.runCommand`, and the
   random commands of the differential test. What the older kind can do
   and the one kind cannot yet comes first:
   - Deleting an aggregate (only the older kind can, `order.drop()`):
     in every command, `order.purge()` on an aggregate no store holds
     checks the deletion's rules and ends it (a later use of `order` is
     `E0244`), as the older commands do today. Deleting one a store
     holds stays `E0900` (`deleting from a store`), WAITING on Niklas:
     (A, recommended) `order.purge()` alone, the store loses it when the
     command ends well, as it gets an action's change; or (B, his
     2026-12-09 design, CONTEXT "Deleting is a database effect")
     `FileDb.delete(order.purge())` with `Deleted<Order>`. If this step
     is reviewed and green before he answers, it merges without it and
     the store delete follows in its own pull request.
   - The run of every command reaches Lean: constructors of aggregates
     and entities, actions and deletions in a command's body run in the
     Lean executor (`Effects.runCommand`) and are audited there as the
     older commands are today (initial states and steps of the lowered
     aggregate, every invariant on every aggregate made); before
     it a command with effects that made an aggregate was not carried.
   - What `entia run` prints, one rule for every command: when the
     command ends, the result (§12.4) is printed when it failed or when
     the command holds aggregates that no store was given (what a store
     would have been given); `--trace` works on every command. Programs
     print what they print today.
   - Tests of states in a command (`order.status is Placed`), held back
     from step 1, come with the one kind.
   - A call that fails on every run is a build error (option A, picked
     2026-12-23 by the coordinator while Niklas was away, following his
     rule that a smarter prover wins; easy to change): any constructor,
     action or deletion call in any command, with or without effects,
     inside `if` and loops too, that the prover shows fails on every run
     that reaches it (a rule false, `E0310`; two entities with one
     identity, `E0246`) is reported at build time. The prover learns
     what a constructor makes. This keeps the build-time findings of the
     older kind, which worked its literals out when checking, as a
     general rule; a call it cannot decide is read when the command runs.
   Left for step 5 (one body language): a constructor call is the whole
   value of a `let` in a command (`E0900` elsewhere), so the older
   commands' entity calls inside a list move into `let`s.
   - [x] Built 2026-12-23 (SPEC §7.16, §7.26, §7.28.8, §7.45.4, §7.54,
     §11.3, §12.2–§12.7): one command form in the parser, checker, run
     form, code generator, prover, CLI and Lean; `commands.rs`, the run
     form's `RunCommand`/`Step`/`Lit`, the code generator's literal
     command path, the CLI's second way to run, Lean's `Run.Step`,
     `Command`, `run`, `runStepD`/`runD` and the literal `audit` are gone.
     Every case and example moved over (no migrations); the differential
     test makes its entities in `let`s. Lean: `Commands.lean` runs
     constructors, actions and deletions of aggregates and entities
     (`aggStep`) inside `Effects.runCommand`; `fail_unchanged` and
     `fail_unchanged_act` restated over it, `createWith_made` replaces
     `runStepD_create`; the result's aggregates are `runResult` in
     `Commands.lean` (`result_unchanged`: none when the run failed), as
     `Run.run`'s outcome was; the audit checks every step as the older one did
     (initial states, steps of the lowered aggregate, every invariant,
     entities' invariants on data) and the Lean checker on every
     aggregate. 0 `sorry`. Deleting an aggregate no store holds:
     `order.purge()` in every command, `E0244` after it (also after an
     `if` or `when` that deleted it on one branch, and inside a loop for
     one made before it). Output: one rule for every command (§12.4);
     steps count every call, of callee commands too. Option A: the
     prover reads each call with what it knows there (what a constructor
     made from its arguments, its entities' identities at any depth) and
     reports `E0310` / `E0246` when the call fails on every run that
     reaches it and some run does (cases
     `commands/calls-that-always-fail`, `commands/duplicate-key-at-call`,
     `identity/unique-per-aggregate-calls`). A call `X.y(...)` where `X`
     is no aggregate, entity or effect is `E0218` (it said `E0276`). An
     aggregate or entity named in a command needs its import (`E0262`,
     `E0263`) like any other use. An `Unidentified<...>` no store was
     given is shown in the result without its identity.
   - Lost with the older kind, told to Niklas before merging (rule 9):
     - A constructor call inside another call (`Order.create("A",
       [OrderLine.create("L1", 3)])`): give it a `let` of its own until
       step 5.
     - A let as a reference (`order.assign(ann)`): a reference is
       written as an identity, `order.assign(ann.key)`, as Niklas decided
       for references (`Identity<Customer>`).
     - The build-time proof that a constructor's rules hold for literal
       arguments (§7.45.4, with `E0311` when an argument was not a plain
       literal): every command reads the rules when it runs, and a call
       whose rule is false on every run is a build error (Option A).
   - [x] Deleting an aggregate a store holds, built 2026-12-23 (follow-up
     pull request; SPEC §7.16.2, §7.25.2, §7.28.1, §7.28.3, §7.28.7,
     §7.28.9; CONTEXT "Deleting a stored aggregate"). Niklas picked B:
     "i don't understand how an action would be able to use an effect so
     it has to be that"; actions and deletions never use effects. A
     deletion gives a `Deleted<Order>` (intrinsic type in
     `standard.entities`), and every store's `delete` takes one: one row
     of the compiler's table of store operations and one file per store,
     the same for `FileDb`, `MemoryDb` and any later store.
     `FileDb.delete(order.purge())` runs the deletion's rules, then the
     store has the aggregate no more (`NotFound` when that store has
     none with its identity); `order.purge()` alone on a stored one, or
     a store's `delete` of one made in this command, is `E0299
     store-deletion`. Aggregates only: an entity is dropped by an action
     of its aggregate (Niklas). Code generator: store import `delete`;
     prover: nothing new (a store gives an unknown valid aggregate, and
     the deletion's rules are refuted as any call's); Lean:
     item 9. Cases `stores/delete`,
     `stores/delete-errors`, `stores/rejected-uses`.
     Whether a store holds a let is known on every path: one a store
     holds on some paths only (an `insert` inside an `if`) is deleted
     neither way (`E0299`). An action on a stored let fails with
     `NotFound` when another let of the same identity was deleted, so a
     deletion is never undone. Left out, told to Niklas: a `let` that
     holds a `Deleted<...>` (built since, 2c-2 above). A store never gives a
     number again (Niklas, "fix
     numbes"): the highest one a deletion took out is kept beside the
     data (`"Order/id": 5`), so an old reference gives `NotFound`
     instead of naming a newer order.
   - Left out of item 2, now in the steps that build them (Niklas
     2026-12-23, "just make notes on stuff that you left out so we dont
     miss anything", "queue those 3"): constructor calls inside other
     calls (step 5); what the prover knows after an action, with the
     always-failing calls after one and an action's `DuplicateKey`
     (step 4); the other always-failing calls (step 7); aggregates made
     in an earlier round of a loop missing from the result (step 8);
     commands the Lean executor did not run (step 9, done).
3. (Done: merged 2026-12-23, pull request 63.) A type name means the
   whole thing (decided by Niklas 2026-12-22;
   CONTEXT "A type name means the whole thing"; replaces "References are
   written `Identity<Order>`" and "Functions that take a whole aggregate",
   one rule): a reference to an aggregate is written `Identity<Order>`
   wherever a reference can be written (fields of aggregates, entities,
   values and state cases, inside `List` and `Option`, parameters), and
   `Order` always means the whole order: `function size(order: Order)`
   reads the order the command loaded and passed in; functions never
   load. Every program, case and example is rewritten (no migrations).
   - [x] Built 2026-12-23, in review (SPEC §4.2, §7.33.2, §7.55.4,
     §7.58, §10): the name of an aggregate resolves to the whole
     aggregate everywhere, in the checker and in Core; the special cases
     that made a bare name a reference (and the ones that undid it for a
     command's parameters, results and typed `let`s) are gone, and so is
     the rule that wrote a reference with the bare name in a value with
     type parameters. A whole aggregate stands where a whole entity may:
     a parameter of a function, itself or the items of a `List`, and in
     a command. Anywhere else it is `E0298 misplaced-aggregate` with a
     fix to `Identity<Order>`: fields of aggregates, entities, values and
     state cases, inside `List`, `Option` and other types, parameters of
     actions, constructors and operators, a function's result, a
     function type, a shape's field. A function reads the aggregate's
     fields, owned lists and states, and calls other functions with it;
     a command passes a `let` or a list `FileDb.all()` gave. The prover
     assumes every invariant of a whole aggregate it is given (`valid`),
     those that test its states too; a counterexample names the state a
     dimension is in, for entities too. Run form, code generator and Lean
     executor needed nothing new (`AggregateField`); the audit runs the
     cases. 88 references in cases and examples rewritten with the fix;
     the differential test's `friend` field too. Cases
     `functions/whole-aggregate`, `functions/whole-aggregate-broken`,
     `stores/function-reads-orders`, `aggregates/misplaced-aggregate`.
   - Review round 1 (2026-12-23): in a function a whole aggregate is a
     value like any other (a `let` may hold it; the command rule that
     only a constructor or a store names one stays in commands), so
     `standard`'s list functions and functions with type parameters
     take and give it (`where`, `orderBy`, `at`, `first`, `firstOrNone`,
     `same`); one rule for entities and aggregates in a function's
     parameters, any nesting of `List` and `Option` around them
     (`Option<Order>`, `Option<OrderLine>`, `List<List<OrderLine>>`, all
     `E0232`/`E0298` before), also as a function's result and in the
     types of a function a parameter takes (`check: function(Order):
     Bool`, `biggest(order: Order): OrderLine`; asked by the coordinator
     and the reviewer, round 2); the code generator gives a placeholder
     entity or aggregate where such a function fails (it panicked, for
     entities too). Still `E0232`/`E0298`: a function kept in a field of
     a value over a whole one.
   - Left out, told to Niklas before merging (rule 9): in "Noted for
     later", an action or a constructor that takes a whole other
     aggregate, an aggregate's own invariants, actions and constructors
     giving the aggregate itself to a function, and a function kept in
     a field of a value over a whole one; in step 6, a whole one as a
     parameter of an operator.
4. (Built in pull request 1 of the running syntax build.) Proofs cover the whole action at once (new; nothing written changes;
   replaces the noted-for-later item on nested data). The prover and
   Lean read an action as a function from the aggregate before it to the
   aggregate after it, a loop as a map over its list whose new items may
   read anything outside them (outer loops' entities included), and every
   invariant at every level (an entity's, the outer entity's, the
   aggregate's) is proved once over the result, as a function's
   `ensures` is. Closes the `E0311`s left by the loops at any depth: a
   value that reads an outer loop's entity (`parcel.weight :=
   parcel.weight + line.quantity`; proved today from the field's type
   only, `E0311` when that is not enough) and an invariant of the outer entity
   or the aggregate over inner entities (`parcels |> all(lambda p =>
   p.weight > 0)` on `OrderLine`). Large and the riskiest step: the
   per-entity proof steps (`entitySteps`, Lean `Verify.entityStep`) are
   replaced, not kept beside. Comes before 5 so that 5 needs one way of
   proving.
   Status (pull request 1, 2026-12-23): built in the prover and the
   Lean reference. One step per action proves the aggregate's
   invariants and every entity's invariants at every depth over the
   aggregate the action gives back (Rust `entity_goals`, Lean
   `entityGoals`; the per-entity steps, Lean `VerifyEntity*.lean`, are
   gone). The step follows a body at any depth: sets, moves with or
   without fills, `append` to an entity's own lists, a `for each` inside
   a `for each`, values worked out along a path of loops, tests over an
   entity's own lists, and changes by identity at any depth (`set`,
   move, `append`, `drop`, a change by identity inside one). Both open
   cases above are proved now, and so is an invariant that reads a list
   of values after `remove`, on the aggregate or on an entity at any
   depth. `action_sound` and `entity_rules_sound` are proved for all of
   it, 0 `sorry`: the step and the run agree up to what states hold
   (which no invariant reads), and every entity is there once (what the
   executor checks of every aggregate a run makes, §7.14.10) is a
   hypothesis, not derived. Every test over an owned list, in a
   `requires`, an `if` outside a loop or one inside, is read as that test
   of the list before the step (Lean `Ctx.quantAt`; the unknown `Bool`s
   are gone, cases `invariants/tests-over-a-list{,-broken}`). An example of
   a broken entity rule shows the entity at the position that breaks it,
   at any depth; the search for a run names what each call leaves, so an
   action with many `if`s takes seconds, not minutes (case
   `invariants/reach-run-many-ifs`, CLI test).
   Status (pull request 1b, 2026-12-23): there are no steps any more. The
   prover reads the body that runs, so the Lean files that made the steps
   again (`Verify*.lean`) and their theorems are gone, with the two
   hypotheses they had (`OneStack`, `Blind`), `unknown_field` and
   `Ctx.unknownField`. A change of one picked entity inside a `for each`
   (`line.parcels[parcel].weight := 1`, its `drop` too) is written and
   proved (case `entities/for-each-by-identity`). What the state checker
   finds is proved of every aggregate a run makes
   (`Entia.States.Program.found_sound`, `verdict_sound`, `each_sound`,
   0 `sorry`, SPEC §11.2).
   (Gone with the state checker in Lean, 2026-12-25: the last theorem. Since V6 no proof rests on
   what the checker finds.)
   **Open obligations (tracked like failing tests):**
   Guarantees that were proved in Lean on main before 1b and are not
   now. The theorems went with the forms they spoke about; what they
   promised is open again, and tested only:
   (1) (Closed by V6, 2026-12-25: `Track.block`, that the body rewritten to follow one entity
   leaves it as the body itself does. No rule rests on it any more.)
   (2) `vc_sound` for actions and constructors (before: `create_sound`,
   `action_sound`, `entity_rules_sound`): that the prover's formulas say
   what a body does, now what its loops and its changes of owned lists
   leave too. That reading (`changes.rs`, `steps.rs`) is Rust that is
   trusted; proved are only the facts about lists it uses
   (`walk_items`, `written` in `Rounds.lean`, the sums in `Sums.lean`).
   For functions this was always open; there is one theorem to prove for
   both now. Tested: `--certify` has Lean prove every formula, the audit
   reads every invariant on every aggregate a run makes, random programs
   (`run_differential.rs`), and every run shown with an `E0310` is run
   again by the Lean executor (`reach_rerun.rs`).
   (3) `counterexample_valid`: that the calls shown with a broken
   invariant over states are a real way there. Tested: every run a conformance case or
   a random program shows is run again by the Lean executor (`reach_rerun.rs`,
   `state_differential.rs`).
   **Limits (correct code refused, not unsound):**
   an `E0310` example is not always found where the refusal is right
   (`E0311` then); from about eight changes by identity one after another in
   lists inside lists, in different entities (`E0311`); a loop inside a
   loop over the same list that changes entities of both (`E0311` for
   their invariants on data).
   Noted, not new: the run shown with an `E0310` (§7.47) is not found when
   a constructor takes a list of entities or an entity's constructor works
   a field out (`notes := [note]`).
   Also closes (moved here from step 1, 2026-12-22; correct code refused,
   not unsound): a test of an outer loop entity's states inside a nested
   loop is read as data by the checkers, so a rule that needs it exactly
   is not proved; with the whole action read at once the outer entity's
   states are known where the inner loop runs.
   Also (left out of step 2, 2026-12-23): after an action the prover
   knows nothing of the aggregate it gave back, neither its data nor its
   states, so `order.raise(1)` then `order.ship()` (which requires
   `total > 10`) built and always failed when it ran,
   while `Order.create("o1", 5, [], [])` then `order.ship()` is `E0310`.
   With the action read as a function from the aggregate before it to
   the aggregate after it, a call after an action is refuted like one
   after a constructor (option A, §7.16.4), and so is an action that
   always fails with `DuplicateKey` (it adds an entity whose identity
   the list has).
   Also (noted 2026-12-22 in the review of step 1 part b; correct code
   refused, not unsound, refused on main too): when a rule and an `if`
   of one action read the same test over a list (`requires { ok: lines
   |> all(...) and total > 3 }`, then `if not (lines |> all(...)) { total
   := total - 100 } else { total := total - 3 }`), the prover does not
   link the rule's value to the `if`'s unknown `Bool` for that test, so
   `total >= 0` is not proved (`E0311`). Done in pull request 1a: both read
   the list before the step (`settle` in case
   `invariants/tests-over-a-list`).
5. (Part b and c, inside: built in pull request 1b; a and the rest
   in 2a, but for calls of constructors and deletions as values: 2b.) One body language for every body (replaces "Make private actions
   regular actions", "One kind of constructor", "Append to lists one
   way", "Share statements across all bodies" and "Plain values into
   refined fields"). Functions, commands, actions and constructors share
   `let`, `var`, `:=`, `if`, `when`, `for each` (over numbers and over
   any list) and calls; an action adds its changes (fields, moves, list
   changes, owned entities), a constructor its `return`, a command its
   effects. Merged in three parts, each moving every place over and
   removing the old form before it merges:
   a. Every name is an expression: `reason := n` with `n: Int` into a
      `Positive` field (of the aggregate, of an entity, or of a move's
      target state) is proved like `n - 1` (`E0226` today), Options
      wrapped the same way; an action's arguments are any expression
      (`applyDiscount(total / 10)`). A list that is a field of an
      aggregate or an entity is changed in place, like its other fields
      (decided by Niklas 2026-12-22): `tags.append(trim(tag))`,
      `lines.append(OrderLine.create(sku, 2))` and `tags.remove(tag)`
      take any expression, for owned lists and lists of values alike, and
      after a `remove` the prover still knows what the list holds. Lists
      in functions and values stay immutable and use `|> append(...)`.
      That lists in aggregates and entities change in place is decided;
      how the two are written (the dot rule, "for now") is revisited with
      Niklas before this part starts (see "Noted for later"). Of this,
      Niklas decided the in-place change; any expression, `remove`, and
      lists of values alike are our reading of it. Still to settle then:
      in an action, `tags.append(x)` and `tags := tags |> append(x)` both
      append to one field (a second form, rule 9). `standard` gets a
      `remove` function too, so functions write `tags |> remove(tag)`.
      `tags := expression` stays what it is for every field: the whole
      field replaced. Inside: `FieldInit` beside `ComputedInit`, run form
      `Fill::Param`, `Append`/`Remove`/`Add` with a parameter, and call
      arguments that are names go.
   b. Actions use the function statements; actions call any action of
      their aggregate anywhere a statement goes, inside `if` and loops too
      (`E0229` goes). (Done 2026-12-26, G7, as Niklas decided that day: one kind of
      action, no word `private`, and the invariants hold after every action, also a
      called one.) Inside: ast
      `StmtKind` and run form `Stmt` become the function statements plus
      the change statements; Lean likewise (one `Block`).
   c. A constructor is an action that ends in `return` ("constructors
      are actions not commands", Niklas 2026-12-22), with every
      statement, of an aggregate and of an entity alike. Inside:
      `CtorStmt`, `branches` and `others` go.
   Also, left out of steps 1 and 2 (2026-12-22/23), built here: a
   constructor call inside another call (`Order.create("A",
   [OrderLine.create("L1", 3)])`, `E0900` today: it needs its own `let`);
   dropping an entity inside `for each` (`line.parcels[p].drop()`,
   `E0100` today), with changes by identity at any depth; a called
   action that drops an entity whose deletion reads data (done, G7). Every call gives a value
   usable anywhere (Niklas 2026-12-23: "realize the syntax i am aiming
   for" rather than a fix for one case), in every body: a constructor's
   call, an action's or a deletion's, a store's, a command's, as a
   `let`, an argument, a field value or a list item. With it comes what
   the stored deletion left out: `let gone := order.purge()`, then
   `FileDb.delete(gone)` (`E0900` today), where what a deletion gives
   reaches its store's `delete` exactly once on every path (through `if`,
   `when` and loops; anything else a build error), and `Deleted<Order>`
   as a written type.
6. (Built in pull request 3c-1 of the running syntax build.) Operators are functions with a symbol for a name (replaces "Your own
   generic operators"): anything a function can do, an operator can, in
   a program as in `standard`: generic operators (`E0900`, only
   `standard` may, today) and operators on `List` and `Option` (`E0900`
   today). Inside: one path for operators and functions. Left to this
   step by step 3 (2026-12-23), told to Niklas: a whole entity or
   aggregate as a parameter of an operator (`operator "+"(a: Order, b:
   Order)`, `E0232`/`E0298` today). Whole ones are not compared or
   combined, so it was kept out by design; when operators become
   functions they take what a function takes.
7. (Done: what a call needs in pull requests 1b and 2c-1, the rest 2026-12-25, V7
   below.) Catch more always-failing calls when building (queued by Niklas
   2026-12-23, "queue those 3"; left out of step 2). A call of a
   constructor, an action or a deletion that could fail does not build
   (SPEC §7.15), and neither does what always ends in `Overflow` or
   `TooDeep` (SPEC §7.62). A store's `delete` of an aggregate another store gave is
   no longer part of it ("To review with Niklas").
8. (Done 2026-12-25.) Show every aggregate a run made (queued by Niklas 2026-12-23; left
   out of step 2). A run's result named, per `let` of the command, the
   aggregate it held at the end. The rule now (SPEC §12.4.1): an aggregate is
   made where a constructor gives it, wherever that call is written, and the
   result lists every one that no store took and that was not deleted, in the
   order they were made.
   - [x] One way to list them, in the compiled module and in Lean
     (`runResult`): what the run keeps under the number its constructor's call
     gave it. The slots of the `let`s, and the statement of the run form that
     took one out of the result, are gone.
   - [x] Lean: one evaluator for both, `callFn_keeping` (keeping what is made
     changes no value), `made_new`, `cmdAt_undone` (a command that failed
     after `try` made nothing). 0 `sorry`.
   - [x] What an expression computes is done from left to right with the
     commands it calls (SPEC §7.26.4); before, it was done after them unless
     it read what they change.
   - [x] One order for every expression, with or without a command in it
     (SPEC §7.17.3): fields as written, not as declared, and what is written
     once is worked out once (`is Yak or Zebra`, `when`, `>` with one's own
     `<`). In the run form as `Once`, with its typing and evaluation proved in Lean.
9. (Done 2026-12-26.) Run every command in Lean (queued by Niklas 2026-12-23; left out of
   step 2; SPEC §7.28.8). The rule: the run form carries every command, and the
   Lean reference runs and audits what it carries.
   - [x] A model of a store in Lean (`Stores.lean`), one for every store, as `World` is of
     the terminal; `insert`, `assign`, changes of a stored aggregate, `get`, `exists`,
     `all`, `delete`, `withIdentity`, `Unidentified<...>`.
   - [x] The refusal of `entia --executor` and `"external": false` for these are gone:
     50 conformance cases run on both.
   - [x] What a store gives is checked in Lean too (SPEC §7.37), by one list of types
     (`members`) that the code generator reads as well.
   - [x] Proved, 0 `sorry`: a failed run, and a call caught by `try`, leave every store as
     it was; a new number is new; what is kept reads back the same; no store is
     touched that `uses` does not name.
   - [x] `store_differential.rs`: every case with a store on a `db.json` changed at
     random, its text too, gives the same on both, the bytes of the file included.
   - [x] The audit checks what every statement leaves (also what a store is given), and
     that commands name the stores they use, which "all or nothing" asks.
   - [x] `--trace` of a run that a broken `db.json` ended has its steps.
   - Open, trusted: reading the text of `db.json` as JSON and replacing the file
     (`proofs/Entia/Json.lean`, `proofs/Main.lean`); that the compiled module
     does the same is tested, as for all it does.
10. (Done: merged 2026-12-23, pull request 65.) List what each build takes on faith (queued by Niklas
    2026-12-23): each build says what its proofs trust and did not
    prove. Niklas: proving the compiler may take some of these off the
    list. The rule (SPEC §7.59): every link between "the rules are
    proved" and "they hold when the program runs" that no Lean proof
    checked for this program, each found from what the check did, none
    from a list of names: the solver's answers (not with `--certify`),
    facts the proofs assume about intrinsics that name no Lean theorem,
    what the compiler worked out of texts written in the program,
    constants whose rules a run checked, the built-in state checker's
    states (gone with V6: no proof assumes them), the compiler (run form, proof
    steps, formulas), the compiled code of the whole program with the
    intrinsics it uses (found in its run form, through generic
    functions too), and the host. Review round 1 added the model
    checker, the texts and the whole program's code. `entia build` prints it; `entia check --format json` has it as
    `takenOnFaith` (the coordinator chose, 2026-12-23: not printed by
    every `entia check`, since it runs all the time). Every fact the
    prover assumes names its Lean theorem, and a test has Lean check
    each is proved without `sorry`; "a text's length is never negative"
    got its theorem (`length_nonneg`), so no fact is listed today.
    Still open, and noted, not left out of the list: that a fact's
    Lean theorem states the same as the formula is reviewed, not
    checked (part of the `compiler` entry, as the translation is); a
    store's own work (writing and reading `db.json`) is
    part of the `host` entry, not named per operation.

11. Free standard names you don't import (queued by Niklas 2026-12-24,
    "make sure we deal with these later on"; a thread of its own, right
    after part 3 of the running build). Found in the review of `fail` and
    `try`: today every name in `standard` is taken (`E0200`, SPEC
    §7.21.5), also `Counted`, `Done` or `NotFound`, which programs want for
    themselves, imported or not. Niklas decided that nothing is imported
    by itself and `standard` is not special, so only a name that is
    imported may clash.
    Built 2026-12-25 (pull request 79), SPEC §1.5.3.1 and §1.5.4, as the general rule: a
    name means what its file sees, so any declaration (value, shape, state, entity,
    aggregate, enumeration, function, operator, constant, command) and any type
    parameter may have the name of what its file does not see, in every place a
    name is looked up; an import that brings a second one is `E0200` at the entry.
    One pass (`entia_check::names`) says for each file which declaration a name
    means, before anything else reads it, so checker, prover, run form, code
    generator, Lean and the messages have one way.
    - [x] Conformance cases for every kind of declaration, own and imported
      side by side in two folders, and for every clash.
    - [x] The two old refusals ("declared in the standard library") are gone.
    Left (rule 9; not queued):
    - Two folders of the program itself still cannot declare one name (`E0200`,
      SPEC §1.5.6). The rule is the same one, and the same pass can carry it;
      what is missing is a name for each in the run form, in stored files, in `entia
      run` and in messages.
    - A shape's limit gets one operator for a type in the whole program: in
      `twice<Item: Addable>(5)` the `+` is `standard`'s, also beside a program's own
      `+` of two `Int`s (SPEC §1.5.3.1).
    - A `when` over a call that can fail with two values of one name, the program's
      `NotFound` and `standard`'s, cannot name both in one file (`E0284`): catch one
      where it arises, or give the program's another name. The same with a command
      that gives nothing (a `try` of it gives `standard`'s `Done`) and fails with
      the program's own `value Done`: one failure is enough there. An import has no
      renaming (SPEC §1.5.3).

To review with Niklas, not queued (Niklas 2026-12-25: "note all the open stuff
above so we can review them later"; what the syntax build, pull requests 66 to 78,
left open. A point that has its place under a "Left by" heading above is only
named here):
- What to watch for:
  1. **A forgotten `save` is not reported**: the order is changed in the command, the store
     keeps the old one, and nothing says so. Whether the build should say it, and how without the compiler knowing kinds of
     effects, is open (Niklas 2026-12-25: "wait with the rule for now, we discuss it again later"; giving the order to any effect would count, so
     logging it would pass).
  2. Three new intrinsics, `<` on `String`, `Date` and `Instant`, for the review of
     the intrinsics ("Left by 3b-2").
- What still cannot be done, stores and lists of aggregates ("Left by 3a-2"):
  one part of a
  divided list after the other was changed; `orders |> at(1)` after a change of
  `orders |> at(0)`, and a list after a loop changed its items; two `var`s that trade
  places in a loop.
- Commands ("Left by 3a-1"): `defer` before an operation that gives a value; and
  what the proofs do not see of loops that add up answers or return early.
- What is known after a test ("Left by 3b-1"): a test of what a command or a store gives is not remembered without a `let`; the
  state of a line that a function of the order found, after it was set; `self.by else
  3` where the state before always has `by` is refused. Inside the compiler: two forms
  of `when`, and two ways to find the type of an argument.
- States, choices and texts ("Left by 3b-2"): a state or a
  choice in a text; `let s := Open` without its type; `Size or Int`; a state as a side of a
  combination; `var next := pay` where `pay is Card`; the order of texts by
  character number.
- Operators and what a call means ("Left by 3c-1", "Left by G8"): `=`, `/=` and new symbols; two
  that fit equally well; `[0, positive]`; a `<` with `requires` as an `Ordered` one.
- Functions as values ("Left by 3c-2"): a function in an aggregate, an entity or a
  failure; an operator, a constructor or an
  operation by its name; an operation called in a lambda; a lambda of several
  statements; `3 |> adder(4)()`; type parameters of a refinement of a function type;
  a function called again through one it gives back.
- Names ("Left" of item 11): two folders of the program with one name.

- `Entities<OrderLine>` as the type of owned lists, together with actions on
  entities (on hold).
- Texts together with formatting.

Noted for later, not queued (Niklas brings them up):
- Databases (talked through with Niklas 2026-12-30; comes after the prover work; docs/CONTEXT.md "Databases and queries"). Decided: RavenDB first, without being locked in, SQL Server and Postgres later; no LINQ, since everything one can write in a query
  must work; no query language of its own but a `Something<Entity>` with functions on it; no layer over all databases and no common `Query<T>`; a command may be tied to its database and query it; `SqlServerDb` and `PostgresDb` are kinds of one `SqlDb`, each with its own additions;
  RavenDB's map-reduce indexes and its own way to query; `query` as the companion of `command` that only reads. First to solve: a query after changes that are not saved (below), and indexes that lag: nothing is proved as if the answer were complete.
  Needed before SQL: effects that share a common part, as `FileDb` and `MemoryDb` write out the same operations today.
- Reflection, as a whole (Niklas 2026-12-30: "typeof is the start of reflection work probably, it is a big thing"; "we hold off on reflection rtti for now but I think we need it for SQL stores and migrations"): a type as a value, its name, its fields, the cases of a choice, `constantsOf()`.
  The main reasons are tables made from fields, and a migration that compares an old type with a new one. First real example: at most one criteria of each type in a cutoff rule, written today as one `count` for each type. Claude's thought, not decided: at build time may be enough.
  Turned down for that example: a function with an enumeration for the kinds, and a built-in `caseOf`. Waiting with it: a field with a fixed value in each case of a choice, and an `if` on that field that tells which case it is.
- A general way to build small languages (Niklas 2026-12-30, of F#'s computation expressions: "or something similar so we can build simple dsls"): SQL, RavenDB and screens would each use it. Start with values and functions. Doubt: `let` and `for` that mean something else inside such a block go against working rule 11.
- Folders that use each other, a real case for the design of groups (2.1 below): in the questionnaire app `definitions` uses `Score` of `definitions/scoring`, and `Score` uses `DefinitionKey` of `definitions`. "No circles between folders" at every level would refuse it.
- A simple, foolproof way to write a rule in a loop (Niklas 2026-12-29: "we need a simple fool proof solution here eventually"). What it has to meet (Claude's wording): one can read a rule once and know if it is right. Known so far:
  `marks |> take(i + 1) |> all(...)` was hard for him to read, he does not want to be made to name the items so far in the first line of the loop, and he would rather write `for each mark in marks` than an index.
- Three builds that prove more about loops, taken out of the queue (Niklas 2026-12-29: "I am worried that we are spending too much time on the
  guessing stuff for the rules"; working rule 12 says when such work comes up again). Their scope as it was:
  - "Prove that sorted lists are in order": that each item of what `orderBy` gives is not after the next, with no help. In the trial it took five
    invariants on the loops, for numbers only, and Lean did not finish re-checking it. `standard` gets a plain function for it in two
    forms, `isOrdered(items)` and `isOrdered(items, of)` with a `lambda` as `orderBy` takes, and `orderBy` promises it in its `ensures`
    (Niklas 2026-12-27); a program's own functions can too.
  - "Prove that two loops give the same", in general: two loops written in different ways give the same result (the last language build,
    before the talk about failures, the AUDIT console rework and the web demo).
  - "Prove more about loops in loops" (left by G31, 2026-12-29). Three sums in each other of which two inner ones are swapped; two are done.
    And what an action needs through a loop that makes a list, and what the loops of a long command have in common, each 5 to 6 seconds.
    And the budget test `unproved_calls_on_many_lists` (limit 35 seconds, SPEC §7.43.5): 28 to 42 seconds on a slow machine, before G32 as well, so there it may fail by chance. To be made faster, not given a higher limit.
- Should a constant on a type always be of that type (`Language.english` a `Language`), now that one can stand on its own (`maxOrderLines` in place of `Order.maxLines`)? Open
  (Niklas 2026-12-29: "not right now, just something to think about"). It would take away `Order.maxLines := 50`, and a shape could only ask for a constant of the type itself.
- A constant whose rule makes a list of 40,000 to 60,000 items one by one takes `entia check` over 50 seconds, while 30,000 and 200,000 are quick (found in the review of PR 116,
  2026-12-28; it was so before). The cause is not known.
- Queries of a database and what a command has changed (Niklas 2026-12-28: "some of the loading stuff might get tricky when we start to do queries"). A query
  searches what is saved, while the command may have changed an order and not saved it. What it gives can then hold an order that no longer matches, as the
  command has it (SPEC §7.28.2), or miss one that now does, and the proofs must not take it that every item matches. Open, for when queries are designed. An idea of
  Claude's, not decided: a build error for a query while an order of that type is changed and not saved. An SQL database sees the saves of its own transaction;
  the indexes of RavenDB can lag even after a save.
- Typing more than one word for an argument after `entia run`: a value with several fields, an identity of several fields, a
  choice, a list or an option (Niklas 2026-12-25: "lets skip that support for now, the program level command don't need to support
  it for now"; SPEC §7.26.4). Such a command runs when another command calls it.
- Sorting by more than one thing (Niklas 2026-12-27, "skip thenby for now"): `thenBy` after `orderBy`, proved in order the
  same way. Open: `orderBy` gives a plain list, which does not remember what it was sorted by.
- What a loop returns is known only to be valid where which round returns hangs on the rounds
  before: a function that returns 7 from inside such a loop cannot promise `result >= 0`
  (`E0311`; found by the review of V7, 2026-12-25).
- `ensures` on operations, so that a store can say which numbers it gives out
  (2026-12-25).
- Simple row numbers as keys in a SQL store, with the declared identity beside them
  (2026-12-25).
- For the verified compiler phase (Phase F; Niklas 2026-12-23,
  "maybe"): Rattle's pattern of one simple code generator that is proved
  correct, with faster ones that hand a function back to it, saying
  why, when they cannot compile it.
- A build warning when an `Int` calculation may not fit and no rule
  limits it (today an `Overflow` when the command runs; Niklas
  2026-12-23, "maybe later").

- Left out of step 3 (a type name means the whole thing, 2026-12-23),
  told to Niklas: an action or a constructor that takes a whole other
  aggregate as a parameter (`E0298` today, an action that reads another
  aggregate; needs the prover to read two aggregates in one step), and
  an aggregate's own invariants, actions and constructors giving the
  aggregate itself to a function (there is no name for it; new
  language). Also still refused: a function kept in a field of a value
  over a whole one (`value Rule { check: function(Order): Bool }`,
  `E0298`/`E0232`): a value would then hold a function over an aggregate
  or an entity, and values are what reach `db.json`, results and other
  commands; no queued step builds it. (Operator parameters over whole
  ones: step 6.)

- Concepts with several forms (found 2026-12-22 in the thread "Find
  concepts with several forms", checked on main 21e6fe4; Niklas: "add all
  of these to the todo list so we don't forget anything"; the fixes are
  queued above, Niklas 2026-12-22 "yes"). The last open one, calls with
  a dot, has a rule "for now" (Niklas 2026-12-22, "sounds good", then
  "altho I think it will be confusing so we need to revisit it"; CONTEXT
  "What the dot means"): a dot call changes something in place
  (`order.confirm()`, `tags.append(tag)`, `lines[l].drop()`), and `|>`
  makes a new value (what Niklas agreed to). Our reading of today's
  language, not shown to him: after the name of an effect or a type, a
  dot names something that belongs to it (`Console.ask(...)`,
  `FileDb.get(...)`, `Int.zero`, `Order.create(...)`). Nothing to build:
  the language already follows it. Open: revisit it with Niklas before
  step 5 ("One body language") builds on it; he expects two ways of
  working with lists (`tags.append` in actions, `tags |> append` in
  functions) to be confusing. Also then: in an action, `tags.append(x)`
  and `tags := tags |> append(x)` both append (rule 9).

- Another form than `lambda` (Niklas 2026-12-22, "we leave lambda for
  now, but lets revisit it later"): he dislikes that parentheses are
  sometimes there and sometimes not.
- More issues in the questionnaire app that Niklas will name (2026-12-22).
- Generic commands (one shared menu command for every questionnaire):
  Niklas unsure.
- The 1000-deep call limit (`TooDeep`) for recursion that is not a loop
  (2026-12-13): prove the depth at build, keep it, or turn tail calls
  into loops.
- Time zones: local, UTC and zoned times, the time-zone database as data,
  a clock effect (2026-12-13).
- Entia suggesting invariants it finds always hold, for rules one forgot
  to write (2026-12-14).
- One incremental build covering parsing, checking, proofs and compiling,
  instead of a proof cache (2026-12-15; more than 3.1/3.2 below). It should cover Lean's
  proofs for `--certify` too: 90 to 98 % of them are the same from one merge to the next, and
  keeping them took the suite from 993 to about 130 seconds in a trial (2026-12-25). Niklas
  chose to wait for the incremental build with that. This is also what takes `--certify` off hold:
  "Left with `--certify` on hold" says what to do then.
  What it can follow (Niklas 2026-12-28, "sounds reasonable"): things inside one folder may depend on each other in circles (a value and the functions its
  rules call, a function that calls itself, later functions that call each other); folders may not, so the areas of a program form a DAG and a circle never
  spreads further than its own folder. Actions that call each other in a circle stay refused.
- Listing the libraries a program uses in its deployable file
  (2026-12-11).
- The word `effect` (2026-12-11): kept for now, Niklas wants to revisit
  it.
- The names `where` and `select` (2026-12-12): kept "for now", Niklas not
  convinced (`filter`, `map`).
- The items under "Open", "Later" and "Much later" further down.

The questionnaire app (AUDIT and SDQ, `examples/questionnaire`) is kept
out of git on purpose: Niklas reviews each step on his laptop. Latest
step (2026-12-22): its sample runs moved to `samples/`, standing in for
tests, which Entia does not have yet.

## Current track: aggregates first (decided 2026-11-29)

Niklas chose to build the `aggregate` kind first, check-only: values and
aggregates with fields, multiple state dimensions with state-carried fields,
transitions with cross-dimension guards, and invariants proved over the
transition graph with counterexample paths. Nothing executed at first
(running code came with W1, 2026-11-30); every kind and clause not built
yet is rejected with `E0900 not-yet-supported` until its milestone. The track pulls the parts of phases 0, 1 and 2 that aggregates need
forward; the phase list below stays the full map.

- [x] E0 Groundwork: Rust workspace and CI (0.1, crates created when first
      needed), SPEC.md v0 for values and aggregates (0.2), conformance format
      and runner with cases for E0–E2 (0.3), authoring doc (0.4), Core IR v0
      aggregates fragment in SPEC.md §11 and Lean (0.5, 0.6), lexer.
      Exit: `scripts/check.sh` green; E1/E2 cases pending.
- [x] E1 Parse, format, and type-check values and aggregates (1.1, 1.2 for
      this subset): rowan parser with recovery, canonical formatter
      (`entia format`), name resolution, all E1 diagnostics. Exit: every E1
      case passes. Done 2026-11-29: 37 E1 cases pass; formatter idempotence
      and tree/comment preservation tested over every conformance source.
      Hyphenated (kebab) names dropped in favour of lowerCamel.
- [x] E2 State checker (2.3 for this subset): Rust BFS checker with
      counterexamples and warnings; Rust exports Core IR JSON; the Lean
      reference checker joins the conformance runner as a second
      implementation; prove `check_complete` and `counterexample_valid` (2.6
      for this subset). Exit: every case passes on both implementations;
      no `sorry` in `proofs/Entia/Core/Check.lean`. Done 2026-11-29: 9 E2
      cases (56 total) pass on both implementations; randomized
      Rust-vs-Lean differential test; both theorems proved. Dimension
      syntax changed to `name: state { ... }`.

- [x] E3 Actions replace transitions (proposed 2026-11-29, SPEC §7.12):
      top-level `action` declarations, one per file, named with the aggregate
      as a dotted prefix next to the aggregate file (`sales/Order.confirm.action.entia`
      beside `sales/Order.aggregate.entia`, no per-aggregate folders; file-name check
      `E0213`, `E0218 unknown-aggregate`, `E0219 action-not-beside-aggregate`,
      SPEC §7.12.7): plain `action Aggregate.name(params) when ... { moves, edits }`,
      `action Aggregate.name(params) new { fields, start states }` (gives the
      state checker its initial states) and `action Aggregate.name(params)
      delete when ...`; multi-file aggregate resolution; model-checker step =
      action (several dimensions may move at once; delete has no
      successor); target-state fields supplied or carried; field edits
      limited to params (`f = p`, `list.append(p)`) until expressions
      exist; `transitions` block removed with a migrating fix; Lean
      StateGraph step generalised and E2 theorems re-proved; E2 cases
      migrated. Exit: every case passes on both implementations, no
      `sorry`. Done 2026-11-29: 75 cases (33 at E3) pass on both
      implementations; Core v1 (actions with moves, delete flag, `new`
      start states); `entia fix` migrates `transitions` blocks; Lean
      `Step` fires one change action from any initial state and
      `check_complete`, `counterexample_valid`, `check_sound` are re-proved;
      the randomized Rust-vs-Lean differential test covers multi-dimension
      moves, delete actions and several start states. New codes
      E0220–E0227; E0214 retired.

- [x] E4 Private actions (SPEC §7.13): `private action Aggregate.name`
      helpers, calls `name(args)` in change-action bodies, expansion (pasted
      in, one step), E0228–E0231, W0303, `via` on counterexample moves; Core
      v2 adds `private` and `calls` to actions, and both state checkers run
      on the flattened aggregate. Done 2026-11-30: 90 cases (14 at E4) pass on
      both implementations; `fire_perm`, `expand_stable`, `expand_total`,
      `step_iff` moved from `Proposed/` into `proofs/Entia/Core/Private.lean`
      as Core definitions and theorems, no `sorry`; the randomized
      Rust-vs-Lean differential test covers private actions and acyclic
      calls. Also fixed: the parser hung on a syntax error after the `(` of
      a list edit (regression case `syntax/broken-argument-in-parentheses`).

- [x] E5 Entities, action logic and failure (SPEC §7.14–§7.15): `entity`
      declarations (keyed, with state dimensions) in owned lists; members
      by key, `append`/`remove`, `for each`, tag `if`/`else`, quantifiers
      `all`/`any`/`no`; `fail` and declared `fails` lists with built-in
      `NotEnabled`/`NotFound`/`DuplicateKey`; E0232–E0239, W0304. Renamed
      on Niklas's decision (2026-11-30): the old `entity` kind is now
      `aggregate`, and what the design called a line type is `entity`.
      Checker: capped counts per entity tag (0, 1, 2+), lowered into
      ordinary dimensions and flat actions (SPEC §11.2) so the proved
      checker runs unchanged; exact for `for each` and quantifiers;
      `"approximate"` counterexamples; at most 8 entity tags per aggregate
      (the limit is gone since V6).
      Core v3. Done 2026-11-30: 120 cases (30 at E5) pass on both
      implementations; the differential test checks the Rust lowering
      against an independent executor of §7.14.7 and against the Lean
      lowering on 1,500 random aggregates with owned lists, branches,
      `for each` and failures. Lean: `OwnedLines.lean` moved into Core
      (`alpha_map`, `LineOp.sim`, `all_iff`, `any_iff`, `reach_sim`,
      `safe_transfer`, proved); the lowering is `Core/Lines.lean`.
      **Open obligations (tracked like failing tests):**
      1. (Proved in W1b, `Lowering.lean`.) `lower_wf`: lowering a
         well-formed aggregate gives a well-formed `AggregateDecl`, the
         assumption of `check_sound`.
      2. (Proved in W1b, `Lowering.lean`.) `lower_steps`, with
         `lower_init` and `lower_expr`: a successful run of a whole action
         (branches, `fail`, by-key groups, `for each`) on real lists is a
         step of the lowered aggregate. Proved for bodies with their calls
         already pasted in, which is the form the run form has; that
         `topPaths` pastes calls as the run form does is part of W1b's
         obligation 2.
      3. (Gone with V6: the checker refuses nothing.) The per-aggregate limit of 8 entity tags is a performance limit of
         the count abstraction (3^tags states, 3^tags steps per `for each`),
         not a language rule. (Lifted for the warnings and the runs shown too, 2026-12-25.)
      4. (Obsolete 2026-12-09: `entia fix` was removed.)
      Fresh-eyes review (rule 4) run on the staged change by an agent that
      did not write it; its findings are fixed and are cases now (a list
      changed by key after an `if` whose other branch used the whole list
      passed `E0222`; `where` on data was `E0100`; `E0218` called an entity
      a value). It measured the 8-tag worst case at 10 s (Rust, debug) and
      68 s (Lean reference): obligation 3 above. The E4 change was never
      reviewed separately; this review read the E4 code as part of E5.

- [x] W1 Running code on WASM (decided 2026-11-30, after E5; CONTEXT
      "Running code"; SPEC §7.16, §11.3, §12). Done 2026-11-30: the first
      subset of `command` (`command name() { let x = Aggregate.newAction(args),
      x.action(args), }` with literal arguments; codes `E0240`–`E0246`);
      the run form of a program (`entia core <dir>`: public actions as
      their expansions with parameters, field edits, supplied and carried
      state fields and failure payloads; commands with typed literals);
      `entia_codegen` compiles it to one WasmGC module without imports;
      `entia build <dir> [-o file]` and `entia run <dir> <command> [--trace]`
      (Wasmtime inside the CLI) print the JSON result. 151 cases pass (31 at
      W1, 11 of them run cases with the expected JSON) on both conformance
      runs; the modules give byte-identical results in Wasmtime 51 and Node
      22 on the programs tried by hand. Measured (debug build, examples/orders,
      8.7 KB module): check + compile + run of one command 0.8 s wall, almost
      all of it starting the debug binary with Wasmtime; no budget set yet.
      `--unchecked` was dropped: nothing needs it.
      **Open obligations (tracked like failing tests):**
      1. (Done in W1b.) The Lean executor as the second implementation.
      2. (Proved in W1b.) The theorems.
      3. A `new` action trusts its arguments: distinct keys in an owned list
         are checked on the literals (`E0246`), not by the generated code.
         It must become a runtime check when arguments stop being literals.
         (`Produced.create` in `RunProofs.lean` assumes exactly this.)
      4. (Done in W1b, see there.) Fresh-eyes review of the code generator
         and of SPEC §12.

- [x] W1b The Lean executor and what is proved about running code (SPEC
      §12.3, §12.7). Done 2026-11-30:
      `proofs/Entia/Core/Run.lean` (today `Body.lean`
      and `Commands.lean`) is the reference executor (`exec`,
      `run`) on the run form; `entia-ref run` exposes it and `entia
      --executor "<command>" run` uses it in place of the compiled module.
      Every run case passes on WebAssembly and on Lean (153 cases, 23 run
      entries); `crates/entia_cli/tests/run_differential.rs` generates
      random programs and commands (25 programs by default; 150 programs,
      1,653 runs compared by hand without a difference).
      Proved, without `sorry` (`RunProofs.lean`): `fail_unchanged`,
      `exec_preserves_wf`, and `exec_tags` (running code does to tags and
      owned lists what the body as written says, `Tags.lean`).
      `exec_abstracts` and `run_safe` are proved from `exec_tags`,
      `check_sound` and `Lowering.lean`: `lower_wf`, `lower_init`,
      `lower_expr`, `lower_steps` (the lowered aggregate simulates whole
      actions on real lists of entity tags; E5's obligations 1 and 2).
      `proofs/Entia` has no `sorry`; `#print axioms run_safe` shows only
      Lean's standard axioms.
      Fresh-eyes review (rules 4 and 7) done by a separate agent: no wrong
      behaviour in the code generator and no counterexample to a theorem
      statement; nested options, boxes, recursive values, an 816 KB result
      and `carryOption` agree between WebAssembly and Lean. Fixed from it:
      a carriage return printed as `\u000d` by WebAssembly and `\r` by
      Lean (SPEC §12.4 now says how strings are escaped; regression test
      in `crates/entia_cli/tests/cli.rs`); SPEC §12.3 said "exactly one
      step" where the theorem says "a step"; the payload of a `fail` in
      `for each` and an option holding `none` are now specified. Its two
      statement gaps are obligations 1 and 2 below.
      The dependencies of the workspace are now built optimized in the dev
      profile (Wasmtime compiled a module in 0.6–2 s unoptimized; now 0.07 s
      for `entia run examples/orders shipOrder`).
      **Open obligations (tracked like failing tests):**
      1. `run_safe` is about `Produced` (an aggregate made by a `new`
         action and changed by successful actions). Not stated: every
         aggregate in the result of `run` is `Produced` (the premises
         `RunOk`, `FieldsIn`, `KeysOk` hold along a run of a checked
         program). Until then "no command produces an aggregate that
         breaks an invariant" holds for `run` only through the audit.
      2. The theorems assume what the front end guarantees (`RStmt.Ok`,
         `RunOk`, `RAggregate.Checked`: `E0222`, `E0234`, keys and owned
         lists never assigned, appended entities new). That the Rust front
         end does guarantee it, and that the run form is the expansion of
         the Core program the Rust checker checked, is not proved; the
         audit re-checks the run form with the Lean checker on every run.
      3. The code generator is tested against the Lean executor, not
         proved (Phase F).
      4. Found while testing, not fixed: a body member that starts with
         `if (` parses as a call to an action named `if` (SPEC §3), so a
         condition after `if` cannot start with a parenthesis.

- [x] E6 Entities work like aggregates, part 1 (decided 2026-12-04; CONTEXT
      "Entities work like aggregates"; SPEC §7.14.3, §7.14.4, §7.14.8).
      `append` / `remove` on list fields of an entity, by key and in `for
      each`; invariants inside an entity over its own dimensions, checked
      exactly through the new Core atom `Each`. Done 2026-12-04: 158 cases
      (5 at E6) pass on both conformance runs; the differential test
      generates `Each`. Lean: `lower_expr`, `lowerExpr_wf`, `cond_variant`
      and `evalOn_eq` extended to `Each` (new lemma `evalTag_tagOf`), the
      executor's `Val` got `appended` / `removed`; everything still proved,
      no `sorry`, so `run_safe` covers entity invariants. Fixed on the way
      (regression test in `format.rs`): the formatter wrote `notes :=[..]`.
      Not done: a fresh-eyes review (rule 4) of this change.
- [x] E7 Entities work like aggregates, part 2: an entity may own lists of
      entities. DONE 2026-12-22 (threads "Let entities own entities
      (E7)" and "Finish entities owning entities (E7)"). Checked level by level (Niklas, 2026-12-04; CONTEXT, same
      section; SPEC §7.14.10): every entity type is its own small machine
      (own states plus capped counts of its direct children), quantifiers
      read one level down, the 8-tag limit applies per level, an entity's
      check treats what lies outside the entity as unknown (sound,
      approximate). Split (2026-12-12, Claude):
  - [x] E7a Front end and checking (done 2026-12-12, 344 cases, Rust and
        Lean green, 0 sorry): owned lists in entities, by-identity
        paths through several lists, nested `for each`, appends and drops
        on nested lists, entity invariants with quantifiers; the levels,
        built in Rust (`levels.rs`) as Core aggregates, so both model
        checkers (Rust, Lean) check them unchanged; Core v4 `levels`;
        conformance cases.
  - [x] E7b Running (done 2026-12-12): the run form, the Lean executor
        (`EStmt` add/drop/atMove/byKey/forEach, `RStmt.atE`, recursive
        `REntity.lists`, `clashDeep`) and the code generator for nested
        lists (paths, nested `for each`, identity uniqueness at every
        depth); the run proofs still hold for them (a change of an
        entity's own lists leaves its states and key alone); cases
        run/nested-entities, run/nested-three-levels.
  - [x] E7c Lean (done 2026-12-12; Niklas picked "Full proof"): Lean
        works out every level body from the run form (`Levels.lean`,
        `levelBodies`); the audit checks the Rust level `covers` them;
        `levels_safe` (`LevelRun.lean`, no `sorry`, axioms as `run_safe`):
        an accepted level that covers the program holds for every entity
        of its type at every depth of every produced aggregate. Open, like
        W1b: the front-end guarantees `PathOk` / `LevelOk` / `AllOk` are
        assumed, not checked by the audit.
  - [x] E7d Conditions on the loop entity's own lists in `for each`
        (done 2026-12-22; SPEC §7.14.10 item 4, §11, §11.2): the last
        reserved `E0900` of E7 lifted. Core `Sub` atom; the aggregate's
        `for each` lowering counts entities per (tag, outcome) class; the
        level reads it exactly; codegen, Lean executor, lowering, run,
        level and verifier proofs updated, no `sorry`. Cases
        entities/nested-condition-holds, entities/nested-condition-violated,
        run/nested-condition, entities/nested-condition-split (the
        aggregate's lines of one tag split), -eight and -limit (at most 8
        classes per `for each`, else `E0900`; CI time budget in
        `cli.rs`); nested-rules now checks an unknown list there
        (`E0224`). The random differential test generates such conditions
        and its independent executor answers them per entity.

Invariants proved for all inputs (proposed 2026-12-08; CONTEXT, same
name; design and worked examples in docs/VERIFICATION.md). Built step by
step since 2026-12-08; one milestone each:

- [x] X1 Expressions and functions (G6, first part; 2026-12-08; SPEC
      §7.17, §11.3, §12.8; CONTEXT "Functions and expressions"):
      `function` declarations with lets and one result; arithmetic on
      `Int` (checked, `Overflow`) and `Decimal` (exact, by units and
      scale), comparisons with math symbols, `not` / `and` / `or` /
      `implies` with short-circuit, `Name { }`, `with { }`, `.field`,
      `[ ]`, calls without recursion; `entia run <function>` for a function
      without parameters. Lean: `Entia/Core/Expr.lean` (reference
      evaluator, `arith_exact`, `arith_overflow`, `with_same`,
      `with_other`, `with_length`, `and_short`, `or_short`,
      `implies_short`), no `sorry`. Tested, not proved: the code generator
      (22 conformance cases and random functions against the Lean
      evaluator). Open obligations, not stated in Lean yet: (a) DONE
      2026-12-10 (0.6, `Types.lean`): typing rules of §7.17.5 and "a
      checked expression never gets stuck"; (b) `decArith` computes the exact sum and product of the numbers the
      texts denote; (c) calls without cycles never run out of the depth
      `runFunction` gives.
- [ ] X1b Expressions inside actions and commands: data conditions in
      `if`, edits and arguments with expressions, calls to functions.
      Prerequisite for V1. Most of it came with A2 (action data, SPEC
      §7.12.11-13), D2 (constructors of aggregates) and the commands with
      effects (§7.26.4, §7.28.2). What was left on 2026-12-22, one step
      each:
  - [x] X1b-1 Entities made in a command with effects (2026-12-22, SPEC
        §7.54): `let line := OrderLine.create(id, n + 1)`, arguments are
        expressions, run form `FnStmt::Make`, the constructor's rules read
        at run time (`NotEnabled`); constructors of entities work values
        out like an aggregate's (`let`, expressions after `:=`), their
        invariant steps with the values (V1/V2a), the Lean audit makes them
        again with `createStep`. Fixed on the way: `=` on entities (and
        lists of them) was accepted and gave `false`; now `E0226`. 3 cases
        (conformance/entities-made). Open: a command
        without effects cannot use such a constructor (`E0900`).
  - [x] X1b-2 `if` inside constructors (2026-12-22, SPEC §7.57): `if`,
        `else if`, `else` as in functions, each branch ending with its own
        `return`, start states per return; aggregates and entities. Each
        return is a create of its own in the run form (`path`, `next`),
        tried in order (Lean `workWay`, `pickCreate`, `create_sound` with
        the path, `runStepD_create` linking what runs to it). Every
        constructor runs one way (one without `if` is one return with no
        path) in the Lean executor and the wasm code; the checker still
        reads a body with `if` as a tree and one without as a list (same
        run form). An option parameter written alone (`day := day`) is
        narrowed after `if day is none { return ... }`. The prover's search
        for a run that breaks an entity invariant reads the way to each
        return. 10 cases (conformance/constructors/if-*,
        conformance/entities-made/if-in-entity*). Open: a command without
        effects cannot use an entity constructor with `if` (`E0900`).
  - [ ] X1b-3 Inside `for each`: `if` on data, tests of the aggregate's
        states around a value, expressions in a nested `for each` and in a
        move of an entity into a state with fields (§7.12.13). `if` on
        data with values under it done 2026-12-22 (SPEC §7.56, 3 cases);
        tests of the aggregate's states around a value done 2026-12-22
        (§7.12.13, 3 cases); moves and list edits under an `if` on data
        done 2026-12-22 (§7.56, 4 cases: Core atom `Data`, lowered like
        `Sub` so entities of one tag may split; run form `If (Data (list,
        slot))` reading a `Bool` loop value; Lean `atomOf`, proof steps read
        the condition; `fail` no longer exists in actions since A1).
        Nested loops done 2026-12-22 (§7.12.13 "Nested loops", §7.56, 4
        new cases, 2 rewritten): in a `for each` nested one deep, values
        with expressions (reading the inner and the outer entity), `if` on
        data, and a nested `for each` under an `if` on data. A nested
        value is a value of the outer loop (`ListMap` over the inner list,
        Lean `loopValue` over every outer entity's list, nested loops
        numbered after the owned lists, `loopPaths`); the inner
        entity's own invariants are proved with it when it does not read
        the outer entity (Lean `ECtx.loopExpr`, `Expr.skips`,
        `eval_skip`). Still open: a value that reads the outer entity is
        proved from the field's type only for the inner entity's own
        invariants (`E0311` when not enough); an invariant of the outer
        entity or of the aggregate that reads the inner entities' data is
        never proved through a nested loop, values or only moves of
        states (`E0311`; the moves part predates this, case
        `invariants/nested-each-outer-invariants-errors`). Loops at any
        depth done 2026-12-22 (§7.12.13 "Nested loops", "By identity at
        any depth", §7.56; 2 new cases `invariants/deep-each-values{,-broken}`,
        3 rewritten, 1 removed): one rule replaced the one-deep special case
        everywhere (checker levels, run form values with one `ListMap` per
        loop, loops numbered by path, `core::loop_number` / Lean
        `nestedPaths`, `loopValue` with `flatN`, wasm arrays per depth,
        proof steps with stand-ins, Lean `pick_nest`, `loopOk`); a loop
        over an owned list is its depth 0, with no path of its own (Lean
        `loopPaths`, `ECtx.loopExpr`; Rust `steps.rs` `loop_value`). The
        two open points above hold at every depth; step 4 of "Now and
        next" closes them.
        Moves of an entity into a state with fields given by expressions
        done 2026-12-22 (§7.12.13 "Moves", 3 new cases, 1 rewritten): by
        identity, in `for each`, in a loop nested one deep and under `if`
        on states or data, and `field := field else fallback`, through
        the same values as the entity's own fields. Inside a loop the
        value is an option per entity, something for an entity in one of
        the move's sources (`Choose (test, Some e, None)`), read by
        `Fill::Each` / `CarryElseEach` (Lean `Fill.each`,
        `Fill.carryElseEach`, `fillFields` takes the loop's pick); by
        identity a let slot (`Fill::Let`, `CarryElse`), as for the
        aggregate. `none` after `:=` in any move is the empty option (it was
        `E0225`). A change by identity of an entity in an entity's list
        (`lines[line].parcels[parcel]`) and loops nested two deep and more
        done 2026-12-22 (loops at any depth, above).
  - [x] X1b-4 Actions call actions (2026-12-26, G7 above; decided first
        2026-12-22 with a `private` that only stops commands from calling one, a
        word that is gone now): any
        action may call any action; data, arguments that are expressions
        and calls inside `if` (§7.12.11, §7.13.2, §7.14.6).
  - [ ] X1b-5 Functions that take an aggregate or an entity (§7.17.1,
        `Entity` and `Aggregate` limits). Entities done 2026-12-22 (SPEC
        §7.55): a parameter may be an entity or a list of one, read in
        invariants' lambdas and in commands with effects; 3 cases. Open,
        queued: an aggregate as a parameter. DECIDED by Niklas 2026-12-22:
        `function size(order: Order)` is the whole order, loaded by the
        command and passed in (functions never load), and everywhere else
        too a type name means the whole thing: references between
        aggregates are written `Identity<Order>` (both in step 3 of "Now
        and next"). (The `Entity` and `Aggregate` limits: G5.)
- [x] X2 Shapes (2026-12-08; SPEC §7.18): `shape Named { name: String, }`
      as the type of a function parameter; values and other shapes fit
      automatically by field name and type; read-only; `E0250`. Run form
      `Shape`; Lean `pickFields`, `shape_field`, `shape_length`, no
      `sorry`. 5 conformance cases. Not yet: aggregates and entities as
      arguments (needs X1b).
- [ ] `key` / `unique` on values, including compound ones (CONTEXT
      "Values"): put off by Niklas on 2026-12-08, to be done with entity
      work. `unique` itself was taken out of the language on 2026-12-11
      (Niklas): it needs a design discussion first, because what is unique
      can be more than one value (SPEC §5.4).
- [x] X3 Value invariants and `requires` on functions (2026-12-08; SPEC
      §7.19): `invariants` in a value, a `requires` block of named rules in a function body,
      proved for all inputs by Z3 (`crates/entia_prove`, SMT-LIB text,
      fixed resource limit); `E0310` with example values, `E0311`,
      `E0251`; 6 conformance cases; examples/money. This is the first
      part of V1 (the solver is in). Open obligations: (a) the guarantee
      of §7.19.4 stated in Lean over `Entia.Run.eval`, and a Lean
      generator to compare the SMT-LIB text with (VERIFICATION §7);
      (b) counterexamples re-run through the executor before they are
      shown; (c) a cache and `W0310`; (d) values with invariants in
      commands (`E0900` now), which needs X1b; (e) checking outside input
      at the edge; (f) the Windows build of Z3 is untested.
- [x] X4 `if` with early `return` in functions, and functions that call
      themselves (2026-12-09; SPEC §7.17.2, §7.17.4, §7.19.6, §12.8):
      statements in the run form (`FnStmt`), `E0312 may-not-end` with an
      automatic measure (an `Int` parameter or a difference of two),
      calls at most 1000 deep (`TooDeep`), failures unwind at once in
      the WebAssembly code; Lean `Block` / `evalBlock` with `if_true`,
      `if_false`, `if_skipped`, `slot_read`, `call_too_deep`; 8 cases;
      examples/fibonacci. Open obligations: (a) a Lean statement that a
      function with a measure ends within the depth its measure gives;
      (b) a measure written by hand (`decreases`) and mutual recursion;
      (c) facts about the result of a function that calls itself
      (`ensures`), today only "valid"; (d) the random differential test
      (`expr_differential.rs`) does not generate self-calls yet (`if` and
      loops since V7).
- [x] X5 `var`, assignment and `for each name in first to last` in
      functions (2026-12-09; SPEC §7.17.2, §7.19.7, §12.8): blocks need
      not return any more (only the body must), `E0252 not-a-var`, run
      form `For`, loop invariants (an `invariants` block first in the
      loop; proved before the first round and after a round, known after
      the loop), unknown valid values for what a loop assigns; Lean
      `Flow`, `iterate`, `Block.loop` with `if_falls_through`,
      `loop_empty`, `loop_round`, `loop_returns`; 4 new cases;
      examples/fibonacci (loop form), examples/stock. Open obligations:
      also `a, b := x, y` (several vars at once, 2026-12-09);
      (a) done 2026-12-09: Niklas chose one `invariants { name:
      expression, },` block everywhere (loops, values, aggregates,
      entities); the old form is `E0102`, rewritten by `entia format`;
      (b) loops over lists; (c) the random differential test does not
      generate loops; (d) a Lean statement of the loop rule (an invariant
      proved before the first round and kept by a round holds after
      `iterate`).
- [x] Syntax change, not a milestone (2026-12-09; SPEC §3, §3.4, §8):
      a member ends at the end of its line; no `,` after members or `}`.
      `E0103 comma-after-member` (with a fix) replaces the retired
      `E0101`; `entia format` and `entia fix` migrate old files. Every
      `.entia` file, test and doc example converted.
- [x] X6 Operators of the program (2026-12-09; SPEC §7.20):
      `operator "+"(a: Money, b: Money): Money { ... }` in the file
      `plus.operator.Money.Money.entia`; a use is matched by the types of its
      operands and is a call of the operator, so the run form, the code
      generator, the prover and the Lean executor are unchanged (an
      operator is a function there, under its file name). `E0253
      unknown-operator`, `E0254 operator-parameters`, `E0255
      operator-not-declared`; cycles through operator uses are `E0248`,
      found on the typed functions. 9 new cases (conformance/operators);
      examples/operators. No new Lean obligation: nothing new reaches
      Core. Open: (a) `<` does not give `>`, `<=`, `>=` (comes with the
      standard library, X8); (b) operators on lists, options and shapes
      (`E0900`); (c) operators in actions and commands wait for
      expressions there (X1b); (d) cycles through operators are looked
      for only when the functions have no other diagnostic.
- [x] X7 The standard library, first part (2026-12-09; SPEC §7.21):
      the folder `standard/` with 26 files, one `intrinsic value` for
      each of `Bool`, `Int`, `Decimal`, `String`, `Date`, `Instant` and
      one `intrinsic operator` for each built-in operator on `Int`,
      `Decimal` and `Bool`. `intrinsic` parses before `value`,
      `operator` and `function`, with empty braces; in a program it is
      `E0256 intrinsic-outside-standard`. The files are built into the
      checker (`entia_check::standard`) and a test keeps them and what
      the compiler provides the same in both directions. An operator of
      a program named like a standard one is `E0200` (until 2026-12-25: now only
      where both are imported, item 11). 2 new cases
      (conformance/standard). No new Lean obligation: nothing new
      reaches Core. Not done, moved to X8: (a) the checker still types
      the built-in operators from its own table, not from the files;
      (b) no declarations with a body in `standard` yet (`>` from `<`
      needs type parameters to be worth writing once); (c) `=`, `/=`,
      `List`, `Option` have no file; (d) `entia check standard` reports
      `E0256` for every file, since the tool treats it as a program.
- [x] X8 Generics on functions (2026-12-09; SPEC §7.22):
      `function pick<Item: Type>(first: Bool, a: Item, b: Item): Item`,
      limits `Type` and `Value`, always written. The body is checked
      once for every type (the type parameter is a shape without fields
      meanwhile); each use gets its own function in the run form
      (`pick<Int>`), made in the checker, so Core, the code generator,
      the prover and the Lean executor see no type parameters. Every such
      function is also there with `String`, which proves it for every
      type, used or not. `E0257 unknown-limit`, `E0258
      type-parameter-not-in-parameters`. In `standard`: `intrinsic type` for
      `List` and `Option`, `=` intrinsic and `/=` with a body, checked
      against what the compiler makes of `/=`. 5 new cases
      (conformance/generics); examples/generics. No new Lean
      obligation: nothing new reaches Core. Not done: (a) limits
      `Entity`/`Aggregate` (done 2026-12-26, G5);
      (b) (done in 3c-1) generic operators in a program; (c) a shape of the program as a
      limit (`<Who: Named>`), not asked for; (d) values with type
      parameters (`value Pair<Left: Value, Right: Value>`); (e) a function
      calling itself with other types (`E0900`); (f) the compiler still
      types and runs built-in operators from its own table, held equal
      to `standard` by a test; (g) `entia check standard` treats the
      folder as a program.
- [x] X10 Refinements (2026-12-09; SPEC §7.23): `value PositiveInt
      refines Int { invariants { isPositive: value > 0 } }`, base a
      built-in value, a value of the program or another refinement; no
      fields. A refinement fits where its base does (also inside `List`
      and `Option`); a base becomes one where the rules are proved
      (`E0310`/`E0311`), so nothing is checked at run time. Operators
      come from the base. `standard/text/length.function.String.entia`: `length(text:
      String): Int`, counted in characters (WebAssembly helper
      `text_len`, Lean `String.length`, an uninterpreted function in the
      prover). `E0260 invalid-refinement`; `E0900 refinement in a
      command`. Core and the run form have the base (`Ty::erased`), the
      prover reads the refined types from `run::Refined`,
      `Program.refinements` and `Program.value_fields`. 5 new cases
      (conformance/refinements); examples/refinements. Lean: `Expr.length`
      only. Open: (a) narrowing inside a `List` or an `Option` for more
      than literals; (b) refinements in commands (needs X1b); (c) outside
      text checked against a refinement (X3 (e)); (d) the prover's
      counterexample for a text shows a stand-in name (`"text 2"`), not
      a real text of that length; (e) numbered X10 because X9 was
      already planned.
- [x] X11 The compiler reads `standard` (2026-12-09; SPEC §7.21.4):
      the built-in types and operators are those the files declare.
      `entia_check::standard` reads the folder into a `Library` (what
      exists, and what each operator means: an intrinsic of the
      compiler, or its Entia body); the checker's type names, its typing
      of `+ - * < <= > >= not and or implies = /=`, the function `length`
      and Core's types all ask it. `/=` is now applied from its body `not (a = b)`, replacing
      the test that compared the two. The compiler's own lists are only
      what an `intrinsic` can ask for. Unit tests check a library with a
      file left out or changed (`*` gone, `Date` gone, another `/=`).
      Nothing below the checker changed; no new Lean obligation; all
      conformance outputs unchanged. Not done: (a) bodies are one
      `return` naming each parameter once; (b) `>` is still intrinsic,
      not `b < a` (that changes the run form, and an operator with a
      type parameter limited to "has `<`" is still Niklas's choice); (c)
      `entia check standard` still treats the folder as a program; (d)
      numbered X11 because a parallel thread took X10 (refinements).
- [x] X12 Shapes that ask for operators and functions (2026-12-09; SPEC
      §7.24): `shape Ordered<Item: Type> { operator "<"(a: Item, b: Item): Bool }`;
      a shape is a limit of a type parameter (`<Item: Ordered>`), any
      type with what it asks for fits; `standard` has `Ordered` and
      writes `>`, `<=`, `>=` once for it; a type's own operator wins and
      is proved to agree (rule kind `agrees`, `E0310`/`E0311`), also for
      the intrinsic ones on `Int` and `Decimal` (a prover test);
      functions that share a name by parameter types
      (then `describe.Money.entia`, now `describe.function.Money.entia`). All in the checker and the prover:
      nothing new reaches Core, no new Lean obligation. `E0261
      without-type-parameter` (named `without-self` until `Self` was
      removed, 2026-12-10). 6 conformance cases (`shape-limits`),
      `examples/ordered`. Open: (a) an operator with `requires` does not
      fit a shape (shapes cannot state rules); (b) operators with type
      parameters in a program; (c) a generic function limited by a shape
      is proved for each use only; (d) (done in G5) the type parameter inside another type,
      shapes with several type parameters; (e) file names move to
      `name.concept.types.entia` in a separate piece of work; (f)
      numbered X12 because X9 is parked and X10, X11 are taken.
- [x] X13 Imports (2026-12-09; SPEC §1.5, CONTEXT "Imports"): nothing is
      in scope by itself, not even `standard`; `use folder.Name` and `use
      folder { names }` in a folder's `uses.entia` or at the top of a
      file; paths from the program root; a name brings all its overloads;
      libraries in `.entia/libraries/` (`entia new`, `entia library
      add|update standard`); `E0262`–`E0266`; `entia fix` adds missing and
      removes unused imports; the formatter merges and sorts `use` lines.
      Front end only: the checker records which operator or function each
      use picked, a pass over the syntax trees checks the names against
      the imports. No new Lean obligation. 8 conformance cases (`imports`);
      every case and example got its `uses.entia`, and the runner adds the
      standard library to a copy of each case. Open: (a) names are still
      unique program-wide (§6.1), so two folders cannot declare one name
      (since 2026-12-25 of the program's own declarations only, item 11);
      (b) libraries other than `standard`; (c) the root folder cannot be
      imported from; (d) groups (`may use`) are still to be designed.
- [x] No migrations from old syntax (2026-12-09, not a milestone; SPEC
      §3.4, §10.3, CONTEXT "No migrations from old syntax"): Niklas is the
      only user and the language changes fast, so old forms are ordinary
      syntax errors. Removed `E0102 old-invariant-form`, `E0103
      comma-after-member` and `E0220 transitions-removed` (retired, never
      reused), the keywords `transitions` and `invariant`, the formatter's
      rewrites of old forms, and the `entia fix` command (Niklas chose to
      remove it entirely rather than keep it for the import fixes; the
      `fix` stays in the JSON as a suggestion). The differential tests add
      the imports their generated programs need from those fixes.
- [x] Layout by width, not a milestone (2026-12-10; SPEC §3.2.1, §8.2,
      CONTEXT "Syntax"): `entia format` writes a parameter or argument list
      one item per line when its line is wider than 100 characters, and on
      one line otherwise. Unit tests in `format.rs`; the formatter
      properties now also ignore positions. Examples and conformance
      sources reformatted. Open idea (Niklas): always one per line.
- [x] Formatter layout fixes, not a milestone (2026-12-19; SPEC §8.2,
      §8.3): a `Name { }` or `with { }` in an `if`/`else if` header, an
      action member or a rule was written on one line with the
      formatter's own `,` before `}` (`if[O { key := "1", }]`), which did
      not parse again; now written open as in a function, and a list
      after a marker word keeps its space (`if [`). Comments between the
      lines of an open literal or list (a constant, a member) stay where
      they are instead of moving above the construct; a `[ ]` list that
      holds a comment is written one item per line for this. `if (xs |> at(p))
      = 3 {` keeps its space (already right; now tested). Regression
      tests in `format.rs`.
- [x] Not-equal is written `/=` (Niklas 2026-12-21, pull request 45):
      replaces `<>` everywhere (`standard`, SPEC, cases, examples).
- [x] Earlier formatter fixes (2026-12-14, pull requests 6, 10, 13):
      long lambdas break after `=>`; the space in `if (` is kept; list
      items with braces go on their own lines.
- [x] The dev tool, not milestones:
  - [x] `standard` is restored like `dotnet build` restores packages
        (2026-12-14, pull request 11; SPEC §1.5.5): `entia check`/`run`/
        `build` add or replace `.entia/libraries/standard`; `.entia/` is
        not in git; `.entia` files always use LF, so Windows line endings
        never count as a difference.
  - [x] The tool shows what it is doing (2026-12-21, pull request 40;
        SPEC §12.1.1, CONTEXT "The tool shows what it is doing"): one
        progress line while proving; Ctrl+C stops the proofs; proofs run
        on every processor.
  - [x] Install scripts name the pinned Rust version (2026-12-21, pull
        request 38), so rustup no longer warns.
  - [x] CI runs on pull requests and pushes to main only (2026-12-14,
        pull request 12), jobs in parallel (pull request 9; see 0.1).
- [x] X14 Imports name one declaration (2026-12-09; SPEC §1.5, CONTEXT
      "Imports"): an entry is the concept, the name and for functions and
      operators the parameter types (`operator "+"(Int, Int)`), mapping
      one-to-one to a file name; always a block `use folder { ... }`, also
      for one entry (2026-12-10);
      `uses.shared.entia` counts for its folder and every folder below;
      `E0262` names the exact entry and block to add; `E0264` suggests the declaration
      of that name. The checker now records which standard operator each
      use picked (intrinsic, written in Entia, or written once for a
      shape). Front end only, no new Lean obligation. Every case, example
      and test got exact entries.
- [x] X9 / I1 `Identity<Item>` as its own type (parked 2026-12-09, built
      2026-12-11; SPEC §7.14.9, CONTEXT "Identity as built (I1)"):
      `Identity<OrderLine>` fits where its base fits, nothing of the base
      becomes one except a literal, identities of different entities never
      mix; erased before Core; `conformance/identity`; Lean
      `Entia/Core/Identity.lean`.
- [x] I2 Identities never turn into or from anything on their own (Niklas
      2026-12-11; SPEC §7.14.9, CONTEXT "Identity made explicit (I2)"):
      made from the identity field, `Identity<E> { value := x }`, a
      literal or a command argument; `id.value` back; no fitting where the
      base is expected, in texts or in comparisons with the base;
      constructors take `Identity<E>` for the identity field;
      `conformance/identity/never-string`; Lean `fits_ids_eq`,
      `identity_not_base`, `value_erases`.
- [x] I3 Aggregate ids follow the same rules (Niklas 2026-12-11): `.value`
      is the number, `Identity<Order> { value := n }` and number literals
      make one, no `{id}` in texts; run form `IdValue`/`IdOf`; Lean
      `aggregate_id_apart`.
- [x] I4 Aggregates declare their identity (Niklas 2026-12-11; SPEC
      §7.33, CONTEXT "Declared identities and `Unidentified`"): `identity
      number: String` on an aggregate, set by a constructor from an
      `Identity<Order>`; stores keep the aggregate by it (`AlreadyStored`
      on a second one, `all` in identity order, `db.json` a list per
      type); `order.id` only for an aggregate without one.
      `conformance/identity/aggregate-declared`, `aggregate-rules`,
      `stores/kept-one-way`, `run/declared-identity`.
- [x] I5 `Unidentified<Order>` (decided by Niklas 2026-12-11; the word
      `generated` it had was never his and is gone since 2026-12-27), SPEC §7.34: a constructor
      returns `Unidentified<Order> { ... }` without the identity; `FileDb`
      and `MemoryDb` declare `insert(unidentified:
      Unidentified<Aggregate>): Aggregate` and give the next number of the
      type; `E0289` for an `Unidentified<...>` used after its insert.
      `conformance/identity/store-gives`, `store-gives-rules`. Open: the
      number of a deleted highest aggregate was given again (fixed
      2026-12-23 with the stored deletion: the store keeps the highest
      number given); the rule "an effect without the second
      `insert` rejects the call" has no conformance case, because every
      effect with `insert` in `standard` has it and programs cannot
      declare effects.
- [x] I6 Identities that are values of several fields, for entities and
      aggregates (Claude's proposal), SPEC §7.35.
      `conformance/identity/compound`, `compound-rules`. Open: such an
      identity as a command argument; writing one in a command without
      effects; `DuplicateKey` with one has no case (an entity cannot be
      appended in a command with effects yet).
- [x] `withIdentity(unidentified, identity)` in `standard` (Niklas
      2026-12-11, SPEC §7.34.7): for a store written in Entia.
- [x] I7 Generated identities for entities: dropped for now (Niklas
      2026-12-12, decision 2A): entities are never `Unidentified`; the
      program sets the identity (a counter field in the aggregate when it
      needs numbering). `Unidentified<Item>` is for aggregates only.
- [x] R1 What an operation gives is checked at the boundary (Niklas
      2026-12-11, built 2026-12-12; SPEC §7.37, CONTEXT "Functions never
      fail; invariants are checked at process boundaries"): one rule for
      every operation, driven by the result type only. `FileDb`/`MemoryDb`
      `get` and `all` check refinement rules, value, entity and aggregate
      invariants and entity identities shared in the aggregate (I9), and fail with
      `BrokenInvariant` listing each (`operation`, `identity`, `field`,
      `type`, `invariant`). Lean model `Entia/Core/Results.lean`
      (`mem_broken`, `broken_nil`), no `sorry`.
      `conformance/results/store-gives`. Open: duplicate aggregate
      identities in `db.json`.
- [x] I8 Every aggregate declares its identity (SPEC §7.36): all examples
      and conformance cases moved; `Order/1`, `order.id`, `E0286`, `E0215`
      and the `id` of a command's result are gone.
      `conformance/identity/aggregate-required`.
- [x] I9 An entity's identity is unique in its aggregate for each entity
      type, across its owned lists (Niklas 2026-12-12, decision 1B; SPEC §7.14.1,
      §12.3, 4; CONTEXT "Entity identities"). `DuplicateKey` after the
      body, Rust and Lean; `E0246` across a constructor's list literals;
      `KeysApart` proved kept by `exec_preserves_wf`.
      `conformance/identity/unique-per-aggregate`,
      `conformance/identity/unique-per-aggregate-literals`.
- [x] I8 leftovers (2026-12-12): the unused code for store-given ids is
      gone (`Ty::AggregateRef`, the numbered form in
      `entia_cli/src/stores.rs`, the `entia.id`/`entia.reference` imports,
      the id slot of an aggregate at run time in the code generator and
      in the Lean executor); SPEC §7.28, §7.33 and §12 rewritten in place;
      a let as a reference in a command without effects is back
      (`E0240`/`E0244`/`E0226` for references, CONTEXT "I8 leftovers").
- [x] `examples/stress` is a real program (2026-12-12, Niklas picked
      "Make it a real program"): the order flow in today's Entia, checks
      and runs; what the language lacks is cut and listed in GAPS.md
      (status of G1-G22, new gaps G23-G28).
- [ ] Open, noted with Niklas 2026-12-11: `Identity<Item>` and
      `Unidentified<Item>` are filled in by the compiler (accepted magic);
      the language may need a general way to say "the identity of `Item`"
      and "`Item` without a field" (`value: identity of Item`, `Order
      without number`), which would retire both.
- [x] D1 Creating and deleting move out of actions (decided and built
      2026-12-09; SPEC §7.25, CONTEXT "Constructors", "Deleting is a
      database effect", "Moving entities"). Built: `constructor X.y(...)
      { return X { ... } }` in `X.y.constructor.entia` and `deletion
      X.y() { requires { ... } }` in `X.y.deletion.entia`, for aggregates
      and entities; the `new` and `delete` action forms are gone (plain
      `E0100`); constructors, actions and deletions share one name space;
      commands create with `let x := X.y(...)`, delete an aggregate with
      `x.purge()` and make entities with `Line.create(...)` (entity
      record literals are `E0268`); an owned list's remove takes a
      deletion, `lines.remove(lines[k].drop())` (`E0269` otherwise),
      checked when it runs (`NotEnabled`; run form `drop.guard`, Rust and
      Lean, proofs updated, no `sorry`). New codes `E0267
      constructor-return`, `E0268 entity-literal`, `E0269
      remove-needs-deletion`. All cases and examples converted (no
      migration tooling). Remaining:
  - [x] Statements in constructors and expressions as field values, with
        invariants proved on what is returned: `requires`, `let` and
        expressions came with D2 (V1), for entities with X1b-1, `if` with
        X1b-2 (2026-12-22). `fail` no longer exists (A1). Loops in
        constructors are not scheduled.
  - [x] Effects: storing is done differently since S1 (2026-12-10): the
        code names the store (`uses { FileDb }`, `FileDb.insert`,
        `FileDb.get`, `FileDb.all`; `MemoryDb` likewise). Deleting a
        stored aggregate is `FileDb.delete(x.purge())` with
        `Deleted<T>` since 2026-12-23 (item 2 of "Now and next"); there
        is one kind of command.
  - [x] A deletion's rules at each use: replaced by Option A (step 2,
        §7.16.4): they are checked when the deletion runs, and a call
        whose rules fail on every run is a build error (step 7 widens
        this).
  - [ ] `lines.append(OrderLine.create(...))` inside an action (needs
        expressions in actions, X1b). Entity constructors pick start
        states since A2.
  - [ ] Moving or copying entities between aggregates (parked, options
        in CONTEXT "Moving entities").
- [x] X15 `TrimmedNotEmptyString` and `trim` in `standard` (2026-12-10;
      SPEC §7.21.5, §7.23.8, CONTEXT "`TrimmedNotEmptyString` and
      `trim`"): `intrinsic function trim(text: String): String` in the
      checker (`run::Expr::Trim`), the prover (an uninterpreted `|trim|`
      with three facts, exact for written texts) and WASM (`text_trim`);
      the facts proved in Lean (`Entia/Text/Trim.lean`, no `sorry`).
      Values of `standard` written in Entia are checked and built as the
      program's own (`standard::program_files`, path
      `.entia/libraries/standard/...`). 4 conformance cases, examples/users.
      Open: a command giving a refinement from a literal (X3 (d));
      rewrite `length`/`trim` in Entia once text can be cut and indexed.
- [x] X16 Sibling refinements do not mix (decided and built 2026-12-10;
      SPEC §7.23.1, §7.23.3, §7.23.4, CONTEXT "Refinements"): two
      refinements of one base where neither refines the other are not
      assigned to each other, also inside a `List` or an `Option`, and
      not compared with `=`, `/=`, `<`, `<=`, `>`, `>=` (`E0226`, naming
      the shared base). Mixed on purpose through a parameter of the
      base. 2 conformance cases.
- [x] X17 Typed `let` (decided and built 2026-12-10; SPEC §7.17.2,
      CONTEXT "Refinements"): `let name: Type := expression` and `var
      name: Type := expression` in functions; the type is checked like a
      parameter's and says the expression's type (`[]`, `none`,
      refinement obligations, viewing a sibling as the base). One name
      only (`E0100`). Niklas's pick over `as`. 3 conformance cases.
- [x] Imports renamed (Niklas, 2026-12-10; SPEC §1.5, CONTEXT
      "Imports"): keyword `use` is now `import`, the files `uses.entia` /
      `uses.shared.entia` are now `imports.entia` / `imports.shared.entia`,
      to free `uses` for effects. Pure rename, no migration: an old `use`
      line is an ordinary syntax error. All cases, examples and tests renamed.
- [x] U1 Effects: `Console` (decided and built 2026-12-10; SPEC §7.26,
      CONTEXT "Effects"): `intrinsic effect` / `intrinsic operation` in
      the standard library (`Console`, `Console.write`, `Console.ask`),
      `effect Console` import entries, commands with effects (`uses {`
      block first, parameters of `Int`/`String`/`Bool` or refinements,
      operation calls, `return` without a value), answers read as the
      type of a typed `let`/`var` and asked again with the broken rules
      named (replaced in U2: an answer is a `String`; `E0278` retired),
      arguments checked at the boundary (`BrokenInvariant`),
      `remainder` (Euclidean, `requires b > 0`, SMT `mod` in the prover).
      WasmGC imports `Console.write`/`prompt`/`read` and `entia.argument`,
      the console host in `entia run [<dir>] <command> [<argument>...]`.
      New codes `E0276`–`E0280`. 23 conformance cases (run cases compare
      stdin/stdout/exit code), examples/guess. Open:
  - [x] Commands with effects and `remainder` in the run form
        (`effectCommands`, `Remainder`), their Lean semantics
        (`proofs/Entia/Core/Effects.lean`, `Expr.lean`), the external
        executor (`entia-ref run <command> --arguments ...`), and effect
        soundness proved (`run_effects`), no `sorry` (2026-12-10, SPEC
        §7.26.8). Not in Core v3: a command with effects has no
        aggregates yet.
  - [ ] Other effects (`Db`, `Time`, `Random`, `Http`, `Log`), effects
        in jobs/endpoints/queries, stand-in effects in tests, operations
        inside expressions, aggregates in commands with effects,
        `requires` in a command.
- [x] U2 Text from outside is text (decided and built 2026-12-10; SPEC
      §7.27, CONTEXT "Effects"): `Console.ask(question: String): String`
      without the generated loop, typed answers and messages; check
      first, then convert: `intrinsic function isInt(text: String): Bool`
      and `intrinsic function toInt(text: String): Int` with `requires {
      isNumber: isInt(text) }`, which the prover proves from the path
      (`if isInt(text)`, or after `if not isInt(text) { ...; return }`)
      and refuses otherwise (`E0311`); a version where `toInt` gave an
      `Option<Int>` was built first and dropped before the commit. `name
      is none` in the expressions of functions and commands stays as a
      general feature for options: after it the `else` side of the chain,
      and what follows an `if` that returns, read the name as what the
      option holds (checker, WasmGC, prover). `E0278` retired.
      examples/guess rewritten with its own messages; 13 conformance
      cases (2 U1 cases rewritten, 2 replaced). Fixed on the way: the
      formatter turned an `if` inside an `else { }` block into `else if`
      and lost the block's other statements. Open:
  - [x] `isInt`, `toInt` and `is none` in the run form (`IsInt`,
        `ToInt`, `IsNone`, `Held`), their Lean semantics
        (`proofs/Entia/Text/Int.lean`, `Expr.lean`) with theorems proved
        (range, trim, decimal round trip, guarded `toInt`, `is none`),
        run by the external executor (2026-12-10, SPEC §7.27.6). Open:
        that the prover's facts about `isInt`/`toInt` are those of Lean
        (part of the VC soundness work, VERIFICATION.md §7).
  - [ ] A choice (`Int or NotANumber`, X11) where the "no" carries
        information, with a way to say why a text is not a number; other
        conversions of text; `is none` on a `var`, a field or any
        expression; shortcuts for ask-check-convert once the pattern has
        been written a few times; whether functions may fail (a try
        mechanism), to revisit after choices.
- [x] U3 Names inside text (decided and built 2026-12-11; SPEC §7.30,
      CONTEXT "Names inside text"): `{name}` in every string of a function
      or a command with effects, a plain name of type `Int`, `String` or
      `Bool` (or a refinement), `\{` for the character, `E0006
      invalid-name-in-text` for any other `{`; the run form expression
      `Join`, in the checker, the WASM (`buf_text`) and the prover (a text
      about which nothing is known). examples/guess tells how many guesses
      it took. 5 conformance cases. Open:
  - [x] `Join` in Lean (2026-12-11): `Expr.join` with `partText` and
        `joinTexts` (an `Int` by `Entia.Text.decimal`), the reader in
        `Main.lean`, the typing rule `ExprTy.join` (each part of a type
        that is one word, `oneWord` since G15) with `partsTy` in the checker;
        `type_soundness` and `checkProgram_sound` cover it, no `sorry`.
        The run cases of U3 pass on the Lean side with `--audit`.
  - [x] Expressions and fields between the braces, in every body; `Decimal`, `Date` and `Instant` (G15, 2026-12-27).
        Formatting, and a choice or a state in a text: "To review with Niklas" in "Now and next".
- [x] S1 First databases: FileDb and MemoryDb (decided and built
      2026-12-10; SPEC §7.28, CONTEXT "First databases"): two intrinsic
      effects with `insert`, `get`, `exists` and `all`, no shared `Db`;
      `Identity<Order>` ids (`Order/7`) as command parameters; in a
      command with effects a constructor in a `let`, a public action on a
      `let` (a stored one goes back to its store), `x.field`, and `for each
      x in list`. `get` of a missing id fails with `NotFound`, a second
      `insert` with `AlreadyStored`; `all` takes its type from the `let`.
      FileDb is `db.json` in the program folder (pretty JSON, ids in order,
      written to `db.json.next` and renamed only when the command ends
      without failing), held for the whole run by an exclusive lock on
      `db.json.lock` (blocking, so two runs on one folder wait for each
      other); MemoryDb lives in the host. The module reads aggregates back
      through a host cursor (`entia.enter/item/leave/int/...`); a file of
      another form fails with `BrokenDatabase { reason }`. Prover: what a
      store gives is valid and otherwise unknown. 7 conformance cases
      (runner: `db`, `external`), examples/shop. Open:
  - [x] Stores in the run form and Lean (2026-12-26, item 9 of "Now and
        next"); deleting; making entities in a command; invariants checked
        on what a store gives.
  - [ ] Queries; a host that keeps
        MemoryDb across runs (the web server); finer or optimistic
        locking; a command named `memory` clashes with the module's
        exported memory.
- [x] S2 The id of a stored aggregate (built 2026-12-11, after A1; SPEC
      §7.28.2; retired by I8 on 2026-12-12, aggregates declare their
      identity instead): `x.id` is an `Identity<Aggregate>` where `x` is stored
      (after `get`, after `insert(x)` in the same or an enclosing block,
      the name of a loop over `all`), else `E0286 not-stored`; an id
      named inside a text in a command with effects is written `Order/7`.
      examples/shop's `placeOrder` writes `placed Order/1`. 2 conformance
      cases.
- [ ] B1 Deployables (decided 2026-12-10, spec written; SPEC §13,
      CONTEXT "Deployables"): `deployable guessTheNumber { kind := console
      / start := play }` in `guessTheNumber.deployable.entia`; `entia
      build` writes `build/<name>/<name>.wasm` per deployable, `entia run
      <deployable>` runs its start command. To build: parser, checks
      `E0270`–`E0274`, build/run, conformance cases. Build after the
      `Console` effect (0.5) so the game is the first deployable.
- [x] X11 / C1 Choices (decided and built 2026-12-10; SPEC §7.29, CONTEXT
      "Choices as built"): each case its own value (`value TooLow`),
      `value Hint is TooLow or TooHigh or Correct`, `return TooLow`, branched
      with `when hint { is TooLow { } ... }` naming every case (`E0284`
      otherwise); `E0281`–`E0284`; run form, WASM, prover, Lean
      (`match_case`); 5 conformance cases; examples/guess uses `Hint`.
      Open:
  - [ ] `when` on a `var` or an expression; a choice as an aggregate or
        entity field (`owner: Identity<Person> or Identity<Company>`);
        inline `A or B`; choices of entities (waits for entity parity);
        a `choice Hint { }` block as sugar (Niklas's namespace worry);
        `value None` in place of `Option`.
- [x] A1 Actions aligned with values and functions (decided 2026-12-11,
      built 2026-12-11; CONTEXT "Actions aligned with values and
      functions", SPEC §7.12.1, §7.14.1, §7.14.3, §7.15, §7.25): a
      `requires` block first in the body replaces `when`; `or` replaces
      `|` in state lists (also in `path` reports); `identity` in front of the field
      (`unique` too, then dropped the same day until it is designed); `Identity<OrderLine>` parameters (a command
      passes the identity's value); constructors name every start state
      (an entity's must be its first state for now, `E0900`); no
      `fails`/`fail` in actions (tentative: `E0236`–`E0238`, `W0304`
      retired); a parameter may not have a field's name (`E0285`, until 2d);
      `lines[line].drop()`. Conformance migrated (failure cases removed),
      new `actions/a1-forms` and `actions/a1-errors`; examples changed
      directly, no migration. Open:
  - [x] `NotEnabled` names the broken rule(s) (A2, SPEC §7.15.1).
  - [x] Function statements and expressions in actions, first slice
        (A2, Niklas picked "first slice now" 2026-12-11; SPEC §7.12.11):
        `let`, any expression after `:=` and in a move's supplies, rules
        on data in `requires`, `if` on data. Rust, WebAssembly, prover,
        state checker (one variant per way through the conditions on
        data) and Lean (`ActionData.lean`). Not yet (`E0900`):
        expressions in constructors and in changes of entities, `if` on
        data inside `for each`, data in private actions; loops and `var`.
  - [x] Distinct `Identity<T>` types in functions and commands (I1).
  - [x] `order.id` (a stored aggregate's `Identity<Order>`): built in S2,
        then retired by I8 (every aggregate declares its identity).
  - [ ] Lean `Fail`/`Payload` (run form and Core v3 lowering) are no
        longer produced by Rust; remove them.
  - [x] `start` marks the states a dimension may start in (A2, Niklas
        2026-12-11; SPEC §7.1, `E0290`, `E0291`). Aggregates start in any
        `start` state.
  - [x] Entities start in any `start` state (A2, 2026-12-12; SPEC §7.1,
        §7.14.7, §7.25.3): the constructor names it and supplies its
        fields; `append` and a constructor's lists may bring entities in
        any start tag (Core `OwnedList.starts`, run form entity literals
        with states; Lean `LAggregate.lineStarts`, `lower_init` and
        `lower_steps` reproved, `TStmt.append` takes any start line).
        Cases `entities/appended-start-states`, `run/entity-start-states`.
  - [x] States are their own declarations (A2, Niklas 2026-12-11; SPEC
        §7.1): `state OrderLifecycle { }` in `OrderLifecycle.state.entia`,
        used as `lifecycle: OrderLifecycle`, shareable, imported as
        `state X`; inline `state { }` is `E0100`, `E0292 misplaced-state`.
  - [x] `transitions { Draft to Confirmed }` block on every state
        declaration, moves checked against it (A2, Niklas 2026-12-11; SPEC
        §7.1.1, `E0293`, `E0294`).
  - [x] Actions write `lifecycle: Draft to Confirmed { }` (Niklas
        2026-12-12, "for now to see how it feels"); `else` on options
        (SPEC §7.27.8) and `field := field else fallback` in transitions
        (§7.12.3.2). Old-state fields read by name anywhere in an
        action's values where a top-level move or rule fixes the states
        (2026-12-12, §7.12.12; moves checked before values). Open:
        revisit the form (named transitions) if A feels off.
  - [ ] Nested states (a dimension inside a state, typed by a state
        declaration, carried by same name and type) (Niklas, 2026-12-11):
        skipped for now.
- [x] X18 Combinations (decided and built 2026-12-11; SPEC §7.31,
      CONTEXT "Combinations"): `value X is A and B` (no body),
      `value X refines A and B { invariants }`, fits each side, flat
      creation, `E0287 invalid-combination`; `StructuredString` and its
      parts declared in plain Entia in `standard`, texts with `{names}`
      make one. Lean: `Core/Combination.lean`. Open: giving a side whole
      (`Person := person`), refinement-of-value sides, `List<Employee>`
      as `List<Person>`, combinations in commands, `Dictionary`/tuples
      (collections design).
- [x] K1 Operation kinds, `commit` and `defer` (decided 2026-12-11, built
      2026-12-11; SPEC §7.32, CONTEXT "Effects and failing commands"):
      `read` / `immediate` / `atomic` in front of every `operation` of
      `standard`, checked against what the compiler's operation does;
      `commit { }` on `FileDb` and `MemoryDb` (required exactly when an
      effect has `atomic` operations), called by the compiled module when
      a command ends well instead of the host writing `db.json` on its
      own; `defer Console.write(...)` (text computed at the `defer`, written
      after the commits, in order; none when the command fails),
      `E0288 defer-not-immediate`; run form `Defer` and `commits`; Lean
      `deferWrite`, `run_deferred`, `run_effects` with deferred writes; 4
      conformance cases (`operation-kinds`); examples/shop defers its
      "placed" line. Open:
  - [ ] One effect with `atomic` operations per command ("maybe later",
        Niklas); the `Log` effect ("not now").
  - [ ] Deferring an operation that gives a value (reserved, `E0900`).
  - [ ] Body checks for operations written in Entia (bodies are empty
        today; intrinsic ones are held to their word by the compiler's
        table).
  - [ ] Deferred calls kept across a host stop (at least once).
- [x] M1 Asking until an answer is valid: `repeat { }` in commands
      (2026-12-20, pull request 33; SPEC §7.51, CONTEXT "Asking until an
      answer is valid"): a loop with no bound, in commands only, ended
      only by `return`; every round must call an `immediate` operation
      that gives a value, so it waits for the outside and never spins.
      Functions still always end.
- [x] M2 Commands used from other commands (2026-12-20, pull request 33;
      SPEC §7.52, CONTEXT "Commands used from other commands"): a command
      may give a value and promise what holds of it (`ensures`), and is
      called as a statement or as the whole value of a `let`/`var`; the
      caller's `uses` names every effect of the callee (`E0276`), no
      calls from functions (`E0277`), no recursion between commands
      (`E0248`). Lean: `Block.command`, `cmdAt_effects`, `run_effects`.
- [x] V1 Data invariants on an aggregate's own fields (SPEC §7.44):
  - [x] V1 (2026-12-13): an invariant of an aggregate reads its fields,
        alone or with tests of its own states; one proof obligation per
        constructor and per change action, part of the run form
        (`rules`, `steps`, SPEC §11.3) and proved by the prover that
        proves values and functions (Z3, `crates/entia_prove`); `E0310`
        with the fields, states and arguments as the example, `E0311`;
        a store's aggregates are checked against them (§7.37.1). Lean:
        `Entia/Core/Verify.lean` makes every obligation again from the
        run form, `--audit` compares and evaluates the invariants on
        every aggregate a run makes.
  - [x] `vc_sound`: a valid obligation means the invariant holds after
        the constructor or the action as the Lean executor runs it, for
        an evaluator that agrees with `eval` where `eval` succeeds.
        Proved for constructors (`create_sound`,
        `Entia/Core/VerifySound.lean`) and change actions
        (`action_sound` against `Entia.Run.execD`,
        `Entia/Core/VerifyAction.lean`), no `sorry`. Front-end facts
        (types of the aggregate and parameters, audit accepted) are
        hypotheses, as for W1b.
  - [x] D2 Constructors with `requires` and computed fields (SPEC.md
        §7.25.1): rules on the parameters, `let`s, any expression as a
        field's value (start-state fields too); `NotEnabled`/`Overflow`
        at run time; proved with the rules known; Lean `prepareCreate`
        and `create_sound` for it. Open: the same for constructors of
        entities (E0900 today), `if` in constructors.
  - [x] V1b: the state checker's reachable own-state tuples as a fact
        for change actions (SPEC.md §7.44.3, run form `reachable`); the
        Lean audit checks the list covers what Lean's state checker
        reaches. (Taken out by V6: a loaded aggregate need not be in one.) Counterexamples re-run through the executor moved to V4.
  - [x] V1c: `W0310` (a proof that took more than half of Z3's fixed
        resource limit, SPEC.md §7.44.8). The cache of proof results is
        left out until proofs are slow: measured 2026-12-13, the largest
        proof found in any conformance case or example took 17,246 of
        5,000,000 steps, and `entia check` of all of them (debug build)
        takes 28 s together. Several
        random seeds in CI: also later, with the cache.
- [x] V2 Lists and entities: `xs |> all(lambda x => expr)` / `any`, entity data
      invariants, by-key edits, `append`, `remove`, `for each` as a map,
      nested levels per the E7 rule; `vc_sound` extended. Split
      2026-12-13 (thread "Prove invariants over lists and entities"):
  - [x] V2a Invariants of an entity that read its data (SPEC.md §7.45):
        proved per constructor of the entity and per change action and
        owned list of it at any depth (by identity, `for each` as a map
        with moves as filters, nested lists); `append` and `remove` need
        nothing. Constructors of entities have `requires`, proved at
        build time for the literals a command gives (an `E0310` at the
        call). Run form `entityRules`, `entitySteps`; the store check
        (§7.37.1) runs them; Lean: `Entia.Verify.entityStep`, the audit
        makes every step again and evaluates the invariants on every
        entity a run makes.
  - [x] V2b Reading the data of the entities of an owned list
        (SPEC.md §7.45.8-9): `lines |> all(lambda line => line.quantity
        < 100)` in invariants of aggregates and entities, with what
        `append`, `drop`, a change by identity (set, move into a state
        without fields) and `for each` (sets, moves, `if` on states)
        leave in the list; items of a list of entities are entities that
        keep their type's invariants. Left: a change inside an entity's
        own list (`lines[line].parcels[parcel]...`) and moves into states
        with fields leave the list unknown (`E0311`); counterexamples show
        a list by its count only.
  - [x] V2c `action_sound` for owned lists: the Lean audit makes every
        owned-list step again (`Entia.Verify.stepR`), and `sim_R` proves
        each says what `Entia.Run.execS` does (append, drop, by identity,
        for each), 0 sorry.
  - [x] V2d `vc_sound` for entity steps (V2a): a valid entity step means
        the invariant holds of every entity after the action as
        `Entia.Run.execD` runs it (`entity_sound`, 0 sorry; the audit
        checks `pathFits` of every entity step).
- [x] V3 Sums and counts (SPEC.md §7.46, 2026-12-13): a loop that only
      adds to its `var`s is read exactly, so `sum`/`count` of `standard`
      are proved through `append`, change by identity, `drop` and `for
      each`, common factors included, with no hint; the facts are proved
      once in Lean (`Entia/Core/Sums.lean`, `iterate_adds`), 0 sorry;
      examples are re-checked against real sums. Not built (no case
      needs them): `fact`, `lemma`, `by induction on`, `using`, `E0312`,
      `E0313`. Left (§7.46.5): changes of an entity worked out of its own
      data (`line.price := line.price * factor`, the VERIFICATION §3.3
      example), list functions with lambdas in an action's `requires`
      (`E0249`), sums of `Money`, bounds of sums of non-negative terms.
- [x] V4 Reachability of counterexamples (SPEC.md §7.47, 2026-12-13): a
      short real run (a constructor and up to three actions before the
      action, every such run looked at in one formula per length) to the
      bad state, shown as command lines
      (`E0310`, `calls`) and re-run by the Lean executor in the tests
      (`crates/entia_cli/tests/reach_rerun.rs`); otherwise the helper
      invariants of simple forms that every constructor and action keep
      and with which the action is proved are named (`E0311`,
      `suggested`); otherwise `E0310` says no short run was found. Left:
      runs longer than five calls, examples of entity steps, helper
      invariants of other forms (over lists, sums, options, fields the
      invariant does not read), runs that give entities inside lists or
      values (not shown: nothing says a constructor made them).
- [x] V4b Longer runs, runs to entities, more helpers (SPEC.md §7.47.4,
      §7.47.5, 2026-12-14): Z3's solver for Horn clauses (Spacer) decides
      whether a run of any length gets to an action's example (aggregates
      without lists); when one does, the run search goes on up to
      fourteen calls; when none does, what it found is offered as helpers
      (`spent + reserved <= limit`). Runs to an invariant of an entity of
      an owned list of the aggregate (`E0310`, `calls`, re-run by the Lean
      executor). Helpers over options, the sums/counts/`all` terms the
      invariants write, and every field. Left: Spacer for aggregates with
      lists (sums), runs to entities of lists inside entities, runs longer
      than five calls to an entity, helpers for entity invariants, runs
      longer than fourteen calls shown.
- [x] V5 Proofs re-checked by Lean (SPEC.md §7.48, 2026-12-13): with
      `entia check --certify` / `entia build --certify` every obligation
      Z3 proved is stated word for word as a Lean theorem (its formula has
      no model) and proved by Lean's own procedures (`grind`, tried in
      several ways, each with a fixed budget), with hints Lean proves itself
      (names for existentials, signs of products, witnesses and their
      neighbours, fractions, `div`/`mod`); the kernel checks every proof, so
      Z3 leaves the trusted base. What Lean does not re-check is `E0314`.
      Every proof of the suite's accepted cases and examples re-checks
      (`scripts/check.sh certify`, a CI step until 2026-12-27, on hold since:
      "Left with `--certify` on hold"). Route changed from the plan:
      not cvc5 certificates reconstructed in Lean (that needs cvc5 shipped
      and Lean-SMT with Mathlib), but Lean re-proving each formula, which
      gives the same guarantee. V5b (2026-12-14): products of two unknowns
      re-check (`side * side > 4` from `side > 2`, case `certify/products`):
      Lean is given products of every two comparisons, each proved in the
      file. Left: products of three or more (`side * side * side > 8`,
      case `certify/not-rechecked`); no cache of re-checked proofs; the reading of a formula in Lean stays
      trusted, as the translation into formulas does.
  - [x] V5c `--certify` made faster (2026-12-19 to 2026-12-21, pull
        requests 26, 37, 44; SPEC §7.48.1, §7.48.5, §7.48.7, CONTEXT
        "`--certify` keeps work between runs"): the compiled Lean
        reference and the tactic that proved each obligation are kept
        between runs; a try that failed is not run again for the same
        theorem; a later call of a function on the same arguments is
        read as the earlier one; a core try keeps only the named
        existentials it reads (this unblocked the questionnaire app with
        `Gender` as an enumeration). Every obligation is still re-proved
        and kernel-checked each run. On hold since 2026-12-27.
- [x] V6 Proofs trust only written rules (merged 2026-12-25, pull request 80; SPEC.md §7.8, §7.14.7,
      §7.14.8, §7.37.1, §7.44.3, §7.47.2; CONTEXT "Proofs trust only written rules"): every
      invariant, on states or data, of an aggregate or an entity, owned or not, is proved for each
      constructor and action from the written invariants alone, and a store's aggregate is
      checked against the same, identities at every depth included. A test of states can be the
      missing rule an error names, of an entity in a list too. The state checker only gives
      the warnings and runs to try for an `E0300`; the limit of 8 entity states is
      gone. 9 programs of the repository got one more rule each.
      Cases `invariants/missing-rule{,-named,-written,-shortest,-words,-words-written,-search-ends}`,
      `broken-by-another-step`, `rules-of-every-entity`,
      `new-entities`, `old-entities-read`, `states-broken-for-a-moment`,
      `state-rule-from-data`, `broken-at-the-start`,
      `entities/many-entity-states{,-broken}`, `broken-once`, `old-entity-kept-function`,
      `results/impossible-states`.
      Left (rule 9):
      - (Closed 2026-12-25 by "Remove the limit of 8 states": the prover decides, and finds or
        replays every run shown. The state checker follows only what the rules and actions ask about
        (SPEC §7.14.7, §11.2), names runs to try and gives the warnings. `"approximate"`, `--model-checker` and the
        checker in Lean are gone; "made outside" stays in Lean, for the proofs. Lists of entities given to a
        constructor are made in the runs of every rule (up to two entities a list). Cases
        `states/many-states-broken`, `states/many-fields`, `states/unused-among-many`, `states/unused-in-no-list`,
        `states/first-way-not-real`, `states/broken-with-ruled-text`, `states/broken-with-values`,
        `states/broken-with-chosen-texts`, `states/too-complex`, `states/chained-flags`,
        `invariants/entity-run-not-found`,
        `entities/broken-when-made`, `commands/named-memory`.)
      - A program where more combinations are asked about together than the state checker follows is refused (`E0304`, SPEC
        §7.9; Niklas 2026-12-25: "it is ok if i have unwritable programs for now"): one where an action or state is in fact never reached, and
        only following all combinations shows it (18 flags or more, or several thousand combinations of states of one
        entity), or where a way to it is hard to find (one of about 140 random programs, with loops inside loops over lists in lists). A large program can take
        20 to 30 seconds to check (a few random ones). An idea for a much higher limit, not
        measured: let a state field stand for a set of its states, as the numbers of a list already do, and make
        two states that differ in one field only into one. Independent flags would then cost a few steps each,
        where now every combination is a state. What is really tied together stays expensive. Not queued.
      - A run is not shown, though there is one: when a constructor needs three or more entities; when it is longer than
        five calls and hangs on data (a number that must be counted up to 7); when a call takes a function whose
        answer the proofs read; when the proofs read what is in a text and it needs one that is not among the
        few that are tried (longer than 200, more than six different ones of one length, or one that holds something no
        literal of the program is, SPEC §7.47.1), or a date further from those the program writes; and with
        more than about 80 states with an action for each step, or three entities at a time in such a program. Where a run
        needs data nobody can give, fewer other ways are tried the longer they are. The error is then the
        `E0310` or `E0311` of the proof, and with so many actions the search for a run of up to five calls takes most of a
        minute. Not queued.
      - A list of values in a call that needs items is shown by its parameter's name, so that call cannot be
        pasted. Not queued.
      - Done with G21: a loop inside a loop over the same list keeps the rules on its entities, also on states
        (`entities/loop-in-loop-same-list`). Before, the loops had to say it in their `invariants`.
      - An action of hundreds of lines with `if`s in a loop inside a loop can take minutes to
        prove (seen in random programs only; 14 `if`s take seconds).
      - No run longer than five calls is shown to an entity that breaks a rule on data (SPEC
        §7.47.5; not queued).
      - That the prover's formulas say what a body does is trusted, now for rules on states too
        (`vc_sound`, open obligation 2 of item 4 above). Before, those rested on the state
        checker, whose reading was proved in Lean.
        `--certify` has Lean prove every formula.
- [x] V7 What always fails is refused (2026-12-25; SPEC.md §7.62; CONTEXT "What always fails is
      refused"): `E0305` where every run that comes to a computation, a call or a loop ends in
      `Overflow` or `TooDeep`, in every kind of body and in invariants. Cases
      `failure/always-fails{,-in-commands}`, `failure/may-fail`; `crates/entia_cli/tests/
      expr_differential.rs` compares what is refused of random functions with their runs.
      Left: what a store always refuses ("To review with Niklas"); a depth or a sum that needs a
      proof by induction (`deep(n)` where `n > 2000`); of a loop whose number of rounds is not
      known, and of a `repeat`, a round after the first; what comes after 40,000 expressions of
      calls and rounds is read without them. The build of a small program takes at most 25 ms
      longer, a body of 200 branches about half a second (`many_branches_stay_within_budget`).
      Closed with it, found by its review: after a loop with `invariants` in which a round may `return`, the
      proofs took the invariants as kept also where it had returned, so a false promise or a value that
      breaks its rule was accepted, with `--certify` too (SPEC §7.19.7; case `invariants/loop-returns-early`). `--certify` could not see it: Lean
      proves each formula, not that the formulas say what the body does (`vc_sound`, open
      obligation 2 of item 4; not queued).
- [x] G11 Rules that contradict each other (2026-12-27; SPEC.md §7.64; CONTEXT "Rules that contradict each other"): `E0306` for the
      rules of one declaration, with those of the types they read, and `E0310` for a line of a body that never has what it needs. Cases
      `contradictions/*`; tried on random rules and random actions against every combination of small values.
      Left: rules and lines the solver finds no answer for are accepted (`a * a * a + b * b * b = c * c * c`), a limit there will always be; and a
      build of its own, queued as "Prove generic functions for every type": what has a type parameter limited by a shape is not asked, and what takes a function only where
      something gives it a `lambda`. Also in that step: a value that can never be made as it holds one use of another that cannot
      exist (`value H { t: Triple<Bool> }`, with three different items in a `Triple`) is accepted without a word.
- [x] G12 Setting a place tells what it is (2026-12-27; SPEC.md §7.61.3; CONTEXT "Setting a place tells what it is"): names, fields, the state a move
      goes to and new aggregates, with every part of the value that is seen where it is written, through the memory of what tests tell. Cases `known/set-*`
      and `text/else-for-an-option`; tried on random bodies against an interpreter of its own, main's compiler and the Lean reference.
      In a function for any type too, whatever it calls (cases `known/told-in-any-type{,-wrong}`): random bodies written once for `Int` and once for any type are accepted alike.
      Through loops too, for tests and for what is set (cases `known/through-loops{,-wrong}`, `known/on-some-ways{,-wrong}`): a body whose loops
      change what is known is read again until its rounds leave what they start with, once in nearly every body, and no more than one more time for each thing that is
      found to be lost.
      Left, a build of its own: what is known in one case only is lost where the place may be another ("Remember what holds in one case", queued).
      A rule, not a gap (SPEC §7.61.3): what a function, a command or a store gives is known by its type only.
- [x] E8 Changing an entity from its own data (SPEC.md §7.12.13,
      2026-12-14): inside `for each line in lines`, a field may be given
      an expression reading the entity's own fields (`line.price :=
      line.price * factor`), worked out for every entity before the step;
      a change by identity takes an expression too. No new syntax. Proved
      like every action (aggregate invariants over sums, refinements of
      the field), run by WASM and the Lean executor, `action_sound` and
      `entity_sound` keep holding (0 sorry). Left (`E0900`): expressions
      in nested loops, in supplied state fields of an entity move, `if` on
      data inside `for each`. An entity's own invariant on a field changed
      this way is proved from the value's expression on the entity before
      the step (review fix, entities of top-level lists; deeper ones read
      the field's type only).
- [x] N2 `audit` is a name (SPEC.md §2.4, §9, 2026-12-14): no longer a
      reserved word, so the questionnaire app can write
      `constant Questionnaire.audit`. A member `audit` without `:` (`audit
      full`, the future audit clause of 5.6) is still `E0900`; the clause
      makes it a word there when it is built. Cases `names/audit-is-a-name`,
      `names/audit-field-in-aggregate`.
- [x] N4 Rules on constants that count or look up (SPEC.md §7.42.6.1,
      2026-12-14, for the questionnaire's `keysOnce` and skips by
      question key): where a call's loop has literal numbers, the prover
      reads it round by round, so `count` with a lambda inside `all`, and
      a program's own search helper, are proved (or `E0310`) on constants.
      No new syntax, nothing known by name. Lean: `iterate_append`
      (`Unroll.lean`). What literals decide is worked out as the rounds
      go, so a rule on a constant ends as `true` or `false` and Lean
      re-checks it at once (140 keys: check and `--certify` under 2 s).
      Cases `constants/known-counts-proved`, `known-lookups-proved`
      (certified), `known-counts`, `known-lookups` (`E0310`),
      `known-past-budget` (`E0311`); CLI test for numbers too far apart.
      Left: at most 20,000 rounds per proof; loops inside a reading "for
      every position" are read as before; a rule that mixes a constant
      with unknown values keeps named round values, which Lean re-checks
      slowly (10 keys about 2 minutes before the folding).
- [x] N8 Enumerations (SPEC.md §7.53, decided by Niklas 2026-12-20 in
      "Design several declarations in one file"): `enumeration X refines
      Base { case := literal ... }` in `X.enumeration.entia`, a refinement
      with the rule `isCase` and one constant per case; `when` names every
      case (`is X.case`), written by the checker as an `if` chain;
      `constantsOf()` gives the cases in the order written; `import ...
      { enumeration X }` brings the cases. Nothing new in Core, the run
      form or the prover. Lean: `Entia.Core.Enumeration.when_picks_case`.
      Done 2026-12-21 (pull request 39); the examples use them where they
      fit (pull request 42: the guessing game's hint, currencies).
- [x] N7 Every constant of a type (SPEC.md §7.42.9, 2026-12-19, asked by
      Niklas 2026-12-18 as "a generic intrinsic function", questionnaire
      gap M8): `constantsOf()` in the standard library gives the constants
      that belong to and are of the type its place asks for, from the
      whole program, by name; the checker writes it as the list literal of
      those constants, so the proofs know it and nothing new reaches Core.
      Flagged compiler magic (provisional intrinsic). Cases
      `constants/all-of-a-type`, `all-of-a-type-proved`,
      `all-of-a-type-folders`, `all-of-a-type-errors`,
      `all-of-a-type-cycle`.
- [x] N6b `--certify` runs the constants again in Lean (SPEC.md §7.42.6.3,
      2026-12-19, the open Lean item of N6): every constant whose run
      checked its rules is run again by the Lean reference evaluator, with
      the same tests at the same places (`Entia.Core.ConstantRules`), and
      must give the same value; otherwise `E0314` at the constant. The
      reference's own files (`Entia.Core.Name`, `Entia.Text.*`,
      `Entia.Core.Value`, `Entia.Core.Eval`, split out of `Run`/`Expr`
      for this, `Entia.Core.ConstantRules`, `Entia.RunForm`, shared with
      `entia-ref`, and `Entia.Certify.Constants`) go to `lean` without
      their imports, so it needs only the Lean release. Test
      `certify_constants_reference_finds_what_does_not_hold` (each kind
      of broken rule, a wrong value, a place not reached); every accepted
      conformance case with constants runs it under `--certify`; case
      `constants/run-checks-deep` (calls 999 deep, large frames; review
      round 1). About 100x slower than the compiled run: 3,400 keys at the
      edge of the fuel budget take about two minutes. Left
      trusted: the reference's definitions (spec text) and Lean's
      interpreter; the values of constants too long to check.
- [x] N6 Rules on constants are checked by running them (SPEC.md
      §7.42.6.2, 2026-12-19, approved by Niklas 2026-12-17 after the
      proof-time investigation): the run that works out a constant also
      tests, at each place a proof would read in its expression (a value
      made, a call with `requires`, `at`, `remainder`, `toInt`, a
      refinement view), the rule there; the first false one is `E0310`.
      The constants' own expressions are no longer proved, and the rest of
      the program is proved once (was twice with constants). No new syntax,
      no intrinsic. Release build, keys counted inside `all`: 200 keys
      0.1 s (was rejected, E0311), 1,000 keys 0.5 s, 3,000 keys 3 s (most of
      it compiling the constant's code: long list literals are now filled
      item by item, and constants are compiled once, quickly); the N4 budget now only applies where a function reads
      a constant. Cases `constants/run-checks`, `known-counts-run-large`,
      `known-counts-run-large-broken`; `known-past-budget` moved into a
      function; `run-broken-inside` (a broken rule in a lambda or
      called function: the run traps, the proofs report it).
      CLOSED by N6b: with `--certify` the Lean reference runs each
      constant again with the same tests. Left: the N4
      budget still applies where a function makes a value from a
      constant's list.
- [x] N5 Rules on refined text keys in constants (SPEC.md §7.23.8,
      2026-12-14, found by the questionnaire's `DefinitionKey`): the facts
      about `length` and `trim` are first given to the solver for the
      texts a proof names only, so a key twice in a constant is `E0310`
      with its example in about a second, not `E0311` after the solver
      ran out (the AUDIT texts: 17 s down to 1 s). Only when that gives
      no answer are the facts for every text given. A model of the named
      facts is an example; Lean re-checks the script that was proved.
      Cases `constants/known-refined-keys` (`E0310`),
      `known-refined-keys-proved` (certified); `standard/trim-broken`
      `maybeEmpty` (the trim of a text that comes in may be empty) is now
      `E0310`, was `E0311`.
      Left: a proof with a "for every" of its own gets the facts for
      every text, as before.

After E7 (2026-12-12, order Niklas suggested): collections,
uniqueness, then shared state together with effect implementations.
(Since then the order has followed the questionnaire app and X1b; the
current queue is in "Now and next".)

- [x] N5 `value` is a name (SPEC.md §2.4, 2026-12-14, for the
      questionnaire's `QuestionOption.value`): a word only where a
      declaration starts and as an import entry's concept; a field,
      parameter, `let`, `var` or lambda may be named `value`. In a
      refinement's rules `value` stays the value itself (a base field is
      `value.value`). Cases `names/value-is-a-name`,
      `names/value-field-in-aggregate`, `names/value-field-clash`,
      `names/value-lambda-in-refinement`.
- [x] X19 Values with type parameters (SPEC.md §7.49, 2026-12-15, step
      1 of 3 toward `countBy`, Niklas "Yes, three steps"): `value
      Counted<Key: Value> { key: Key  count: Int }`, used as
      `Counted<String>`, `List<Counted<Key>>` in generic functions, made
      as `Counted { key := "a"  count := 1 }` (types from the fields, from
      the place, or written `Counted<String> { ... }`). Each list of types
      becomes an ordinary value named `Counted<String>` before anything is
      checked (the checker is run until it asks for no new one), so Core,
      the proofs, WASM and the Lean executor see nothing new; no new Lean
      obligation. Limits `Type`/`Value`; `E0209` arity, `E0226` limit,
      `E0249` types unknown, `E0208` containing itself, `E0900` for
      refinements/choices/combinations with type parameters, shape limits,
      and a value holding itself with other types. 6 cases
      (conformance/generic-values). Left: shape limits on values; type
      parameters on refinements and choices; `Counted<String> { }` in a
      command (written there without types); a program that uses values
      with type parameters is checked once more per round of new values.
- [ ] Collections (thread "Design collections"; Niklas said go
      2026-12-12 for what is decided; docs/CONTEXT.md "Collections").
      Decided: chains with `|>` (the dot is for fields only; widened
      2026-12-22, CONTEXT "What the dot means"), lambdas
      `lambda line => ...`, check first instead of `Option` for missing
      items, with `firstOrNone` beside `first`.
  - [x] P1 `|>`: `a |> f(b)` is the call `f(a, b)` (SPEC §7.38).
  - [x] L1 Lambdas and parameters that take a function (SPEC §7.39):
        `keep: function(Item): Bool`, `lambda line => ...`, a function
        by its name. A use of such a function is a function of its own
        in the run form, as for generics; nothing new for Core or Lean.
  - [x] L1b Walking a list in a function (SPEC §7.40): `count`, `at`
        (from 1, position proved in the list) and `append` as intrinsic
        functions of `standard`, in the run form, the code generator, the
        proofs (a list's count is known) and Lean. Open: a program cannot
        name a function `count`, `at` or `append`; an item read from a
        list is not known to keep the invariants of a refinement.
  - [x] L2 List functions in `standard`, written in Entia (SPEC
        §7.41): `where`, `select`, `sum`, `any`, `all`, `firstOrNone`
        (Niklas 2026-12-12: the SQL names, "keep where ... so select
        goes with that", "for now"; no `fold` until a case asks for it).
        `where` is no longer a reserved word. A function of `standard`
        with a body is checked and built as the program's own.
  - [x] L3 Functions of one name with type parameters, lists and
        function parameters are told apart by the arguments (SPEC
        §7.24.5), so a program has its own `sum`, `count`, `length` for
        other types (Niklas 2026-12-12: "fix that"), and `standard` a
        `count(items, test)`.
  - [x] L4 List functions written once for a shape (SPEC §7.41.4;
        Niklas 2026-12-12: "couldn't sum work on a shape that supports +
        operator", "and similar"): `sum` on `Addable` (with the constant
        `zero`, N1), `min`, `max`, `minOrNone`, `maxOrNone` and
        `orderBy` on `Ordered`, `contains` on values.
  - [x] Y1 `ensures { name: expression }` on functions and operators
        (SPEC §7.43; Niklas 2026-12-13: "lets do ensures then"): proved
        once against the body, relied on at calls. The proofs read a
        loop that assigns no outer `var` exactly, and the items of a
        list by position, so `any` stays plain Entia and
        `first(items, test)` is proved; `where` and `select` promise
        their counts.
  - [x] Y2a What lists built in functions hold (SPEC §7.42.6.1,
        §7.43.5, §7.43.6; 2026-12-19, step 2 of 3 toward `countBy`):
        where a loop is read round by round, the list each round leaves
        is named (count, and each item where it is read), and conditions
        literals decide pick one side, so a plain-Entia `distinct` or a
        counting function on a constant is proved in about a second at
        150 keys (was: 12 keys 26 s, 14 out of memory). Known lists are
        shared between rounds; the round budget is 100,000 (was 20,000).
        The items of a list `append` gave were already known (SPEC
        corrected); `where` promises `allKept: result |> all(keep)`.
        Lean: nothing new to state (names are definitions, re-checked by
        `--certify`). Cases `functions/built-lists-*` (6), CLI test for
        the time of `distinct` on 80 keys. Left: a count inside `all`
        over a list nobody knows (a sum inside "for every position"):
        CLOSED by Y2b.
  - [x] L5 `countBy` (SPEC §7.41.5; 2026-12-19, step 3 of 3; Niklas
        2026-12-15: "maybe a countBy?"): `value Counted<Key: Value>` and
        `countBy(items, of): List<Counted<Key>>` in `standard/collections`,
        plain Entia, so "each key once" is `countBy(...) |> all(lambda
        counted => counted.count = 1)` (`areUnique` since G35). Proved on constants and written-out
        lists, also of entries a function is given (a loop whose last
        number is one of a few literals is read round by round, each
        round past the least only where it is reached; review round 1
        found `[a, b, c]` was `E0311`); over an unknown list it is `E0311`
        (Y2a's leftover). Cases `standard/count-by*` (4). Programs' own `Counted` in four cases
        renamed (`KeyCount`, `Numbered`): the name is the library's now.
  - [x] L6 `allPaired` (SPEC §7.41.6; 2026-12-19; Niklas 2026-12-15:
        the questionnaire's text rules are hard to read): `allPaired(items,
        others, test)` in `standard/collections`, plain Entia, true when
        both lists have as many items and `test` holds position by
        position, so texts that follow a definition are one rule per
        level instead of four nested ones. No prover change. Cases
        `standard/all-paired*` (5, one with `allPaired` inside `allPaired`).
  - [x] Y2b Counts inside rules "for every item" (SPEC §7.46.6;
        2026-12-19; Niklas: "it is important that it is fast!"): a count
        or sum inside `all`/`any` over a list nobody knows is read
        exactly, as anywhere else; its function `P` takes what the term
        reads besides the round (an outer position, a parameter) as
        arguments, stated for every outer position, so counts of the same
        value are one count. An appended last item is counted on its own,
        a range that ends one of two ways is split, and a count is 0
        unless some item counts (Lean: `prefix_step_every`,
        `sumRange_last`, `steps_stay` in `Entia.Core.Sums`). So "each key
        once" is proved for an aggregate's list through `append` (with a
        `requires` that the key is new), for a plain-Entia `distinct`
        (loop invariant) and "at most twice" for a function's input; 0.1
        s each, release; examples of broken rules are real (first with
        lists of at most 4). Only the facts a proof reads go into its
        formula (fewer facts, same proofs). `--certify`: a last try
        starts Lean from the solver's unsat core with deeper matching;
        tried first for these formulas (1-3 s each). No new syntax, no
        intrinsic. Cases `invariants/counts-for-every-item-*`,
        `functions/counts-for-every-item-*`. Left: `countBy` over an
        unknown list (loop in a loop building a list; no promises), a
        count reading an outer position known to be 0 or at least 1.
  - [x] Y2c `countBy` and "at least once" over lists nobody knows (SPEC
        §7.46.6, §7.46.7; 2026-12-20; Niklas 2026-12-19: "countBy over
        input lists and 'every item at least once' still can't be
        proved"): a count of 0s and 1s is at least 1 when a round of its
        range counts (Lean `steps_point`); a loop with no invariants that
        only appends at most one item a round to one list is read
        exactly (rounds that append one to one with the new places, Lean
        `picked_ranks`); `countBy` rewritten in plain Entia as "append
        each first key with its count". So `Tags` with `countBy` is
        proved through `add` (0.1 s), `positives`/"every item at least
        once" for input lists. `--certify`: a hint set for such lists
        (round of a place, cases, instances), ~15 s for `Tags.add`. No
        syntax, no intrinsic. Cases `functions/appended-lists-*`,
        `functions/counts-at-least-once-proved`,
        `standard/count-by-unknown-list*`. Left: every item's key among
        `countBy`'s keys (needs a first witness), a count reading an
        outer position known to be 0 when nothing counts.
  - [x] Y2d Every item's key among `countBy`'s keys (SPEC §7.46.8;
        2026-12-20; Niklas: "why does the proof still fail?" / "Yes
        queue"): for a count of 0s and 1s reading one outer position, its
        first round that counts is named, only for the positions a
        counterexample of the goal names (no matching loop). Lean
        `first_rounds`. Tried only when the proof without it fails (a
        tenth of the budget first), so other proofs and their Lean
        re-checks are unchanged. `covered` 0.3 s, Lean 7 s. Cases
        `functions/first-rounds-*`. Left: `countBy` read inside the rule's
        own lambda (aggregate invariant form).
  - [x] Y5 A command's loop matches a function's loop (SPEC §7.46.9,
        §7.48.6; 2026-12-20, questionnaire app step 3; Niklas picked
        "prove today's code"): loops whose test reads their own list as
        it was before the round (`before`), command answers per round,
        "same rounds, same list" lemmas (same counts and ranks) proved
        part by part before use, two-point counts at positions the goal
        names, retries with only the goal's loops and goal parts one by
        one. `--certify`: the solver's quantifier instances, read from
        its proof, as Lean `have` steps. Lean `picked_before`,
        `picked_same_rounds`, `steps_two_points`. No syntax, no
        intrinsic. Cases `commands/loop-matches-function-*`,
        `commands/answers-per-round-proved`,
        `functions/distinct-keys-*`, `functions/rounds-before-proved`.
  - [x] Y6 Quick tries first (SPEC §7.46.9; 2026-12-21, questionnaire
        app's `answer`, found in PR 40; Niklas: "queue this too"): where
        some facts are about loops the goal does not read, a tenth of the
        budget with every fact, then only the facts of the goal's loops,
        before the whole budget with every fact. Same verdicts, every
        proof still re-checked by Lean. `answer` 3 s -> 1.2 s, the app's
        check 4.9 s -> 2.4 s (release, 4 cores). Left: lemmas tried before
        the lemma they need (about 0.3 s in `answer`), and the plain and
        first-rounds lemma tries that fail before the one that proves
        (about 0.6 s). No syntax, no intrinsic.
  - [x] Y3 The same call gives the same result (SPEC §7.43.5;
        2026-12-19, for the questionnaire's scoring): where a proof reads
        a function twice on the same arguments (a value's invariant and
        a function on that value, two places in one body), the two
        results are one, part by part, lists item by item. So a list a
        loop builds (`askedQuestions`) is the same list in the
        invariant that pairs answers with it and in the scoring that
        calls it again. Lean: nothing new to state (re-checked by
        `--certify`). Cases `functions/same-call-*` (2). Left: inside a
        reading "for every position" calls are not compared; items of a
        list inside an item of a list were not known by position (done
        in Y4).
  - [x] Y4 Lists inside items of lists (SPEC §7.43.5; 2026-12-19, for
        the questionnaire's scoring): the items of a list that is part of
        an item of a list (`question.options`) are known by position,
        as functions of the outer position(s) and their own, at any
        depth. So what an invariant says of every question's options
        holds of the options of the question at a position (`found` of
        `first` in `answeredValues`), and such lists are arguments the
        same call (Y3) compares. `--certify`: each named existential over
        an outer position is given its body at the outer positions the
        formula reads; a last try from the unsat core with deeper
        matching, tried first for such formulas. No new syntax, no
        intrinsic. Lean: nothing new to state (re-checked by
        `--certify`). Cases `functions/inner-lists-*` (2).
  - [ ] Y2 What Y1 left (SPEC §7.43.8): a body that may end where the
        proofs show it is not reached (removes the dead `return` of
        `first`; run form and Lean); promises on actions, constructors and commands; counterexamples
        that show the items of a list; the Lean statement that the
        proofs are sound now also covers quantifiers (§7.19.4).
  - [x] F1 `standard` in folders by topic (SPEC §7.21.0, Niklas
        2026-12-13): the basics at the top, then `collections`, `text`,
        `time`, `entities`, `console`, `storage`; imported by path
        (`import standard.text { }`).
  - [x] F2 `Type`, `Value`, `Entity`, `Aggregate` declared in
        `standard` as intrinsic shapes and imported like any shape
        (SPEC §7.21.6; no hidden kinds, Niklas 2026-12-13).
  - [ ] L5 What is left: operators with `requires` fitting a shape
        (Money's `+`), so that they get `sum`, `min` and the rest.
  - [x] L7 Functions kept in fields of values (SPEC §7.50; 2026-12-19,
        Niklas: questionnaire scoring and `askedWhen` are functions kept
        in the definition): `askedWhen: function(List<QuestionAnswer>):
        Bool` on a value, given a lambda, a function's name, a function
        parameter or another such field; `question.askedWhen(answers)`
        calls it (by name alone in the value's own invariants); a kept
        field may be given to a parameter that takes a function. In the
        run form each kept function type is a choice with a case per
        function kept (captures as fields) and one generated function
        that branches on it, so Core, the code generator, the proofs and
        Lean see nothing new; no intrinsic. Proofs read the call exactly
        where the kept function is known (constants, values made in
        sight); otherwise it gives a valid value of the result type, so
        engine proofs do not depend on or grow with the definitions; a
        cycle through a kept function is `E0248`. A value
        keeping a function is never compared (`=`, `Item: Value`), never
        in an aggregate, entity or action parameter. Cases
        `functions/kept*` (6). What was left (a function
        type inside another, a lambda reading a value that keeps a function,
        `value |> rule.score()`) came with 3c-2.
  - [x] L8 Positions start at 0 and `for each item in list` (SPEC
        §7.17.2, §7.40.2; Niklas 2026-12-20: 1-based positions
        "unacceptable"): `items |> at(0)` is the first item, the last is
        at `count(items) - 1`, `inRange: position >= 0 and position <
        count(items)`; Lean, run form (`listFind` gives -1 when none),
        code generator and prover count from 0. `for each item in list`
        walks the items in functions and commands alike and means
        exactly the loop `0 to count(list) - 1` with `let item := list
        |> at(position)`, so the proofs read it as they read position
        loops (no intrinsic, no new run-form statement; the commands'
        own list loop is gone). `standard` walks items wherever it does
        not need a position; `where` and `select` need no loop
        invariant now. Cases updated in place; new `functions/item-loops`,
        `functions/item-loops-errors`, `commands/item-loops-run`,
        `commands/item-loop-matches-function-proved` (Lean re-checked).
  - [x] L9 Kept functions are compared (SPEC §7.50.8; Niklas
        2026-12-21: "the same written function", never "the same
        results"): values that keep functions are compared with `=` and
        `/=` and stand for `Item: Value` (`contains`); two kept fields are
        compared, also with a function's name as a side (`rule.score =
        double`); a lambda as a side, or a parameter that takes a
        function, is `E0226`. A lambda written once is one function, and
        equal only with equal captures (`above(3) /= above(5)`). Nothing
        new in the run form, the code generator or Lean: `=` of choices.
        Prover: choice values with a tag of no case (open-world kept
        functions) are equal when every part is, and unknown kept calls
        read only the named case's parts, so equal kept functions give
        equal results. `=` on lists the proof does not know item by
        item now reads the same each time (a function of counts and which
        lists, also for a list inside an item "for every position"), so
        `where` with such a test keeps `allKept`. No intrinsic. Cases
        `functions/kept-compared`, `-proved` (Lean re-checked),
        `-unproved`, `functions/compared-lists-proved`; `kept-errors`
        updated.
  - [ ] Later for lambdas (§7.39.8): a generic function, one with
        `requires` or one of `standard` given by its name; lambdas with
        statements; functions kept in a `let` or a list.
  - [ ] Not decided: `Collection<Item>` as the shared shape, `Set`,
        `Dictionary`, a lazy, finite, walk-once `Sequence`.
- [ ] State rules as ordinary expressions (thread "Make state rules
      ordinary expressions"; Niklas: "i would like it all to be regular
      expressions", `is` stays for states; go 2026-12-12).
  - [x] Q1 One grammar: every rule and condition is an expression of
        §7.17.3; `d is S` is a comparison; the state checker reads the
        state part (SPEC §7.7); the parser no longer guesses state versus
        data.
    Quantifiers are `lines |> all(lambda line => line.d is S)` /
        `any`; `no` is `not (... |> any(...))` (SPEC §7.14.5).
  - [x] Q2 Rules that mix states and data in one rule (SPEC §7.7.1):
        the run form, the code generator and Lean evaluate a test of
        states inside an expression; the state checker takes the data
        part as "may hold". Only `requires` and `if` of change actions
        then; everywhere since "One kind of condition" (2026-12-22).
  - [x] Prove in Lean that the state checker's reading of `all` / `any`
        equals their `standard` definitions (SPEC §7.7; gone 2026-12-25 with the
        checker in Lean: nothing is accepted on that reading).
  - [x] Lambdas with several tests of states: done 2026-12-22 by "One
        kind of condition" part a (data for the state checker, run as an
        expression).
- [x] N1 Constants (SPEC §7.42, thread "Design and build constants";
      Niklas 2026-12-12: only on a type, values are constant expressions
      proved and worked out at build, "like comp time ... but without
      the keyword"): `constant Int.zero := 0` in
      `Int.zero.constant.entia`, used as `Int.zero`, imported as
      `constant Int.zero`; shapes ask for `constant Item.zero: Item`;
      `standard` has `Int.zero`, `Decimal.zero` and the shape `Addable`.
      A constant is a function without parameters; `entia check` proves
      the constants, runs each once in Wasmtime, puts the value in its
      body, then proves the rest with the values. Open: the step that
      puts the value in the body is tested (conformance, both
      executors run the folded form), not proved in Lean; private
      constants; constants of `List<Int>`.
- [x] G23 A constant may stand on its own (SPEC §7.42.1, §7.42.3; Niklas 2026-12-29, changes "only on a type"
      of N1): `constant workingDays := [1, 2, 3, 4, 5]`. Cases `constants/alone*`.
- [x] G29 A constant holds a value or a function, never an aggregate or an entity (SPEC §7.42.2; Niklas 2026-12-29).
      Cases `constants/never-an-aggregate`, `functions-keep-values-only`, `values-of-aggregates`, `options-in-options`.
- [x] N3 A constant's type is optional, like `let` (SPEC §7.42.1,
      Niklas 2026-12-14, "Type optional, like let"): `constant
      Questionnaire.audit := Questionnaire { ... }`; `: Type` only where
      the value cannot tell it (`none`, `[]`, `0` meant as a `Decimal`).
      The checker types a constant without its type as a `let` without
      one, after the constants it uses. Nothing new in the run form, so
      no new Lean obligation: the typed run form is what Types.lean
      covers.
- [ ] Uniqueness (`unique`, dropped from A1 2026-12-11): needs its own
      design discussion first.
- [ ] Shared state (e.g. an effect's own data such as an id counter) and
      effects that ship their own implementations (WASM, or JS/TS in a
      browser), so a plain runtime can run a program without the custom
      host; includes per-deployment effect setup (SQL keying, auth
      provider). Design first, not started.
- Planned (Niklas 2026-12-13): a review of every `intrinsic` when the
  language is more complete, reducing them step by step ("i don't want a
  big intr surface in the language"). A stronger prover always wins over
  more language.
- Much later: model versioning and migrations (snapshot and diff,
  written proved migrations, or upgrade on read: open). No `migration`
  deployable kind (Niklas 2026-12-12): a migration is a `console`
  deployable using operations the database effect provides.
- Idea, not designed: libraries and effects declare tools (dev-time
  commands run by the `entia` CLI, e.g. a database effect's "create
  migration").
- Direction, not designed: authorization in the language, authentication
  behind an effect with several implementations.

Composed views (4.4) are on hold (Niklas, 2026-11-30): designed, not
scheduled in this track. They stay in Phase 4 with the editor.

## Phase 0 — Foundations

Goal: the three artifacts that let an unreviewed author be trusted.

- [x] 0.1 Repo layout: Rust workspace (crates: entia_syntax, entia_ast,
      entia_check, entia_codegen, entia_host_api, entia_cli), CI skeleton
      (build + test on push), rustfmt/clippy config.
      Done in E0 (checked 2026-12-10): crates are made when first needed
      (today entia_syntax, entia_check, entia_codegen, entia_cli,
      entia_diagnostics, entia_conformance, entia_prove; no entia_ast or
      entia_host_api yet); `.github/workflows/ci.yml` runs
      the steps of `scripts/check.sh` (format, clippy, test, conformance,
      lean, reference, certify) in parallel jobs (format, clippy,
      `reference`: the Lean build and, a job each, the tests, the longest
      test and the audited conformance, and
      `conformance`: Rust conformance; `certify` is on hold since
      2026-12-27 and in no job) on pull requests and
      on pushes to main; the test and conformance runners run a few cases at a
      time (2026-12-14: a run with a warm cache takes 9 min, down from
      33-39 min). It has
      run since 2026-12-13 on the private repo
      github.com/nwendel/entia-language.
- [x] 0.2 SPEC.md v0: lexical rules, grammar (EBNF) for the vertical-slice
      subset, the kinds and their rules, semantics contract (integers,
      decimals, strings/code points, equality, ordering), diagnostics JSON
      format (code, location, expected/found, suggested fix, cascade
      collapsing). Done in E0 and grown since (SPEC §2, §3, §5, §10).
- [x] 0.3 Conformance harness: test = program + expected verdict/output,
      implementation-agnostic format, golden-file runner, first trivial cases.
      Done in E0 (`conformance/`, `entia-conformance`).
- [x] 0.4 AI authoring doc (SKILL.md style): how to write Entia, fed to agents.
      Grows with every phase. Done in E0 (`docs/AUTHORING.md`).
- [x] 0.5 Entia Core IR: a small, deliberately stable core calculus (values,
      aggregates with state-tagged data, Result/Option, exhaustive match,
      effects) that the surface language elaborates into. Surface syntax may
      churn; Core changes rarely, so proofs survive language evolution.
      Partly done (E0–E5, W1, X1): Core v3 (SPEC §11) and the run form have
      values, aggregates with state dimensions and carried fields, entities,
      options, failures and expressions. Done 2026-12-10: effects
      (`effectCommands` in the run form and Lean, U1/U2) and exhaustive
      match (choices, C1: `match` in the run form, `matchS` in Lean).
- [x] 0.6 Lean 4 project (`proofs/`): Core syntax, typing and executable
      semantics; theorem statements for type and effect soundness (proofs may
      be `sorry`). The Lean semantics doubles as the reference interpreter.
      Done 2026-12-10: Core syntax, the reference state checker and
      executor (`Run.lean`, `Expr.lean`) run as the second implementation;
      effect soundness proved in `Effects.lean` (`run_effects`, U1); typing
      rules of the run form's functions and **type soundness proved**, no
      `sorry`, in `Types.lean` (`type_soundness`, `never_stuck`,
      `run_sound`; SPEC §12.8): a well-typed function on arguments of its
      types gives a value of its result type or fails with `Overflow`,
      `TooDeep` or `Unproved` (a prover rule: `remainder`, `toInt`, an
      option's value), never `Stuck`. A Lean type checker proved to follow
      the rules (`checkProgram_sound`) runs with `--audit` on every run
      form the conformance suite and the random differential test run, so
      what the Rust checker accepts is checked to be well-typed. Not
      covered yet: typing rules for aggregates' actions (their safety is
      `run_safe` over `wf`, W1b) and for commands with effects.

Exit: harness runs; spec covers the slice subset; a syntactically valid
example parses on paper; Core IR v0 defined in SPEC.md and in Lean.

## Phase 1 — Vertical slice (go/no-go gate)

Goal: one mini-app, end to end, proving every risky joint.

- [x] 1.1 Lexer + rowan-based error-tolerant parser + canonical formatter.
      Done in E0 and E1 (`entia format`).
- [ ] 1.2 Name resolution + type checker for the subset: value, aggregate with
      one state dimension, command, query, screen, effects, groups (parse
      only). Partly done: values, aggregates (several dimensions), entities,
      actions, commands, functions, shapes, operators, imports (E1–E6, W1,
      X1–X14, D1, U1: the `Console` effect). Missing: query, screen,
      effects other than `Console`, groups.
- [ ] 1.3 Host interface v0 (WIT-ish): Db (RavenDB), Time, Log. Thin host
      prototype (Node or C#) implementing it.
- [ ] 1.4 WASM spike: emit WasmGC for pure functions + one command; run in
      Wasmtime behind the host. VERDICT RECORDED: WasmGC maturity, link
      latency, debugging experience. Also verdict on a mechanized WasmGC
      (Wasm 3.0) semantics usable from Lean (WasmCert, SpecTec output, or
      write our own). Fallback path: emit C# against the same host interface
      (note: the C# path cannot be formally verified; see Phase F).
      Partly done (W1, X1): `entia_codegen` emits WasmGC for functions and
      commands and `entia run` runs it in Wasmtime; partial verdict in
      CONTEXT "WASM spike verdict". Missing: running behind a host (1.3),
      link latency at 5,000 declarations, debugging experience, and the
      verdict on a WasmGC semantics usable from Lean.
- [ ] 1.5 Client spike: one screen (model/message/update) compiled to WASM in
      the browser, thin JS patch applier, one wire call to the server query.
- [ ] 1.6 Example app "mini-invoices": 1 aggregate (state dimension with carried
      data), 1 command with precondition, 1 query, 1 screen. Runs.
- [ ] 1.7 Proofs for the slice subset: progress + preservation, effect
      soundness (pure functions perform no effects; effects within declared
      set). Rust front end exports Core IR; conformance harness runs the Lean
      reference interpreter as a second implementation (differential test).
      Partly done (E2, W1b, X1): Rust exports Core IR, the Lean model
      checker and executor run every conformance case as the second
      implementation, random differential tests; `exec_preserves_wf`,
      `fail_unchanged`, `run_safe` proved; effect soundness
      (`run_effects`, U1) and progress + preservation of functions
      against typing rules (`type_soundness`, 0.6) proved. Missing:
      typing rules and soundness for commands and aggregates' actions.
- [ ] 1.8 Kani harnesses for the semantics-contract primitives: integer and
      decimal/money arithmetic, overflow, string code-point handling.

Exit / gate: the example runs on both sides; reachability of the state graph
is at least hand-checked; WASM verdict decided; Lean interpreter and Rust
implementation agree on every conformance case. If the slice stands, the rest
is breadth, not risk.

## Phase 2 — The checkers (the differentiators)

- [ ] 2.1 Group ownership + dependency DAG (acyclic, `may use`).
      Circles are allowed inside a folder and not between folders
      (2026-12-28, see the incremental build under "Noted for later").
      Open, for the design of groups: (1) subfolders (Niklas: "not sure how
      subfolder/parentfolder relates to that"). Proposed, not decided: the
      same rule at every level: folders next to each other form no circle,
      each counting with everything inside it, and the files directly in a
      folder count as one more neighbour of its subfolders. (2)
      `constantsOf()` hides a dependency: a catalog in one folder depends
      on constants in another folder that uses the first.
- [ ] 2.2 Permission catalog: declarations, implication chains, dead-permission
      warnings, "what does X unlock" query.
- [x] 2.3 State reachability checker: combination invariants proved over
      the transition graph; counterexample paths in diagnostics. Done in E2,
      extended in E3–E6 (actions, private actions, owned lists, entity
      invariants).
- [ ] 2.4 Commands are all-or-nothing (decided 2026-11-30, CONTEXT "Commands
      coordinate across groups"): every action call returns a typed result,
      a failure aborts the command and nothing is saved. Tag guards (`when`)
      stay visible to clients as can-checks.
      Partly done (E5, W1): declared failures, and a failing member ends the
      command with no aggregates in the result (SPEC §12). Missing: a
      database (so "nothing is saved" is only the run result), groups, and
      can-checks for clients.
- [ ] 2.5 Diagnostics v1: structured JSON, root-cause-first, cascades
      collapsed, one-click fixes; token-lean output mode.
      Partly done (E1 onward, SPEC §10): JSON with expected/found, related,
      counterexample paths and examples; cascades collapsed; fixes as
      suggested edits. Missing: a token-lean mode beyond `--format text`;
      nothing applies fixes since `entia fix` was removed (an editor will,
      4.1).
- [x] 2.6 Proof: state abstraction soundness (commands change state only via
      declared transitions; data guards over-approximated) and model-checker
      correctness (accept => no reachable invariant violation; counterexamples
      are real paths in the abstraction). Done in E2–W1b: `check_complete`,
      `check_sound`, `counterexample_valid`, the lowering theorems and
      `run_safe`, no `sorry`. Retired 2026-12-25: a rule on states is proved by the
      prover (V6), and the state checker only warns.
- [ ] 2.7 Proof: no partial write (a command commits all its action effects
      or none; every aggregate write happens after its permission check).
      Replaces "no mid-body rule failure" (2026-11-30).
- [ ] 2.9 Data rules checked locally per action: replaced 2026-12-08 by
      the X1 and V1 to V5 steps in the current track (CONTEXT "Invariants
      proved for all inputs", docs/VERIFICATION.md). No runtime fallback.
- [ ] 2.8 Verified checkers in Lean: Core type checker and invariant checker,
      run by `entia build` on the exported Core IR. A bug in the Rust checker
      can then never reach a production build.
      Partly done (E2, W1b): the Lean executor exists and
      `entia --audit` re-checks the run form with it. Missing: a Lean type
      checker, a proof of the Lean invariant checker beyond the state
      checks, and `entia build` using them by default.

## Phase 3 — The loop

- [ ] 3.1 Salsa queries end to end; interface-hash early cutoff (body edit
      re-checks one file).
- [ ] 3.2 Daemon + persistent on-disk cache; `entia check` / `entia test` /
      `entia build` split.
- [ ] 3.3 Test impact analysis (run only tests reachable from changed declarations).
- [ ] 3.4 Dev server: incremental relink, reload tiers by interface hash
      (body -> relink; additive -> hot with defaults; breaking -> reseed),
      client state reconstruction by message replay.
- [ ] 3.5 Declarative seed data (dev data disposable by design).
- [ ] 3.6 Budget benchmarks wired into CI (synthetic 5,000-declaration app).

## Phase 4 — Editor

- [ ] 4.1 LSP over the same front end: diagnostics, completion, hover (types +
      rules + effects), go-to-definition, rename, format-on-save, code
      actions from suggested fixes.
- [ ] 4.2 VS Code extension + tree-sitter grammar.
- [ ] 4.3 Cross-wire navigation (screen call <-> server command), rule-aware
      hover (permissions, transitions on aggregates).
- [ ] 4.4 Composed views (on hold since 2026-11-30; designed 2026-11-29, CONTEXT "Composed views in
      the editor"): one editable document per slice query from a focus
      declaration (command -> its actions and their aggregates; aggregate ->
      its actions; state; counterexample path), saved back as file
      creates, deletes, renames and modifies.
      - 4.4a Core, no editor: SPEC section (view format, `//@` reserved,
        slice rules, save plan, refusals), compose/split/plan in Rust,
        `entia view <declaration>` and `entia view --apply`, conformance
        cases for compose, split and every save outcome, round-trip
        property test. Needs E3 (actions); command slices land with
        commands. Exit: cases green, round-trip law holds over every
        conformance source.
      - 4.4b VS Code: `entia:` FileSystemProvider, LSP overlays and
        position mapping, diagnostics on views, one-WorkspaceEdit saves
        with confirmation for deletes and renames, three-way conflicts,
        views tree and "Open view" commands. Needs 4.1 and 4.2. Exit:
        scripted VS Code integration tests for every save outcome and
        conflict case; check after a view edit within the 200 ms budget.
- Gate: editor parity is release-blocking for everything after this.

## Phase 5 — LOB breadth (each lands with spec + conformance + skills-doc)

- [ ] 5.1 Forms bound to command input types; shared validation; field errors.
- [ ] 5.2 Standard component library (table, form, dialog, nav) + design
      tokens; accessibility baked in.
- [ ] 5.3 context user union: audiences, kind-narrowing in commands,
      exhaustive scopes, `runs as` on jobs; auth flows (OIDC + pluggable
      e-id), populate function.
- [ ] 5.4 Jobs: cron, event, and instance-scheduled actions (`on enter ...
      schedule X at T`).
- [ ] 5.5 Attachments (atomic save, typed streaming, `drops` on transitions).
- [ ] 5.6 Audit (write default, declared read audit with retention); events
      persisted in the command transaction (outbox); cross-group handlers.
- [ ] 5.7 Typed queries: paging/sorting, row-scope weaving, map-reduce index
      declarations; automatic client cache invalidation from command
      aggregate-write sets.
- [ ] 5.8 Declared migrations (rename/backfill, lazy apply) exercised in dev.
      Much later (Niklas 2026-12-12); no `migration` deployable kind, see
      the current track.
- [ ] 5.9 Deployment declarations -> component composition; per-customer
      sandboxed modules.
- [ ] 5.10 Localization: typed catalogs per locale and audience.
- [ ] 5.11 Wire evolution rules + versioned form/document definitions.
- [ ] 5.12 Record/replay debugger (effect-boundary recording, session replay).

Formal-methods items inside phase 5:
- [ ] 5.13 Proof: row-scope non-bypass (every row a query returns satisfies
      the caller's scope; exhaustive scopes over user kinds); scope weaving
      proved against an abstract query algebra. RQL emission stays tested.
- [ ] 5.14 TLA+ specs, model-checked with TLC, written before the code: outbox
      + subscriptions + cross-group handlers (5.6), optimistic concurrency,
      instance-scheduled jobs (5.4), lazy migrations concurrent with writes
      (5.8).

## Phase F — Verified production compiler (runs alongside phases 3–6)

Staged, CompCert/CakeML-style, in Lean 4. Only for `entia build`; the Rust
front end and fast codegen stay in the dev loop.

- [ ] F.1 Mechanized WasmGC semantics in Lean (reuse if the 1.4 verdict found
      one; otherwise write it, and it becomes reviewed trusted spec).
- [ ] F.2 Host axioms: the effect interface (Db, Time, Log, ...) specified as
      axioms the host must honor. Reviewed like spec text.
- [ ] F.3 Verified Core -> WasmGC backend, one construct at a time as
      constructs stabilize; theorem: Core semantics + host axioms are
      preserved by the generated module.
- [ ] F.4 Production builds use the verified backend; differential tests
      against the Rust codegen keep both honest.

Trusted base after F: Lean kernel, the reviewed semantics definitions and
host axioms, the Wasm runtime (Wasmtime / browser), the host, RavenDB, the JS
patch applier.

Not proved (tested instead): parser/formatter (round-trip and idempotence
property tests), salsa incrementality (incremental == from-scratch), LSP,
RQL emission, client UI. Verus/Creusot not used; Alloy not used.

## Phase 6 — Dogfood and measure

- [ ] 6.1 Rebuild a Traxible slice in Entia; gaps become issues.
- [ ] 6.2 Agent benchmarks: edit-success rate, iterations per feature,
      diagnostics quality; syntax A/B where contested.
- [ ] 6.3 Feed results back into SPEC and the authoring doc.

## Open design questions (tracked from the design notes)

Query syntax details; shape-migration syntax; wire versioning; identity
provider plug points; interop fences (JS components, .NET libraries, SOAP);
configuration values; per-customer feature configuration; WasmGC/component
maturity (phase 1 spike decides).
