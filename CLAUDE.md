# Entia — instructions for AI sessions

Before any work: read docs/CONTEXT.md (complete design state and decisions)
and PLAN.md (phases, working rules, exit criteria).

Non-negotiable working rules:
- Spec first: no feature before its SPEC.md section exists.
- Every behavior lands with conformance tests; every bug becomes a regression
  test before the fix.
- One milestone per session, ending green.
- Performance budgets are CI-tested invariants (see PLAN.md).
- Decisions that change the design go into docs/CONTEXT.md in the same session.
- PLAN.md is kept current in the same pull request as the work: tick what
  is done, say what is still open, and keep its "Now and next" section true
  (running, queue in order, noted for later). Reviewers check it.
- Every merge to main follows an independent review.
- One concept has one form, in the language and inside the compiler,
  prover and Lean reference (PLAN.md rule 9). Find every place the concept
  is used and make a feature work in all of them through the same path;
  when a new form replaces or widens an old one, move everything over and
  remove the old one in the same work. A place left out is told to Niklas
  before merging and goes into PLAN.md. Reviewers check for second
  variants and missing places.
- Build the general rule, not the case that came up (PLAN.md rule 10):
  write down the rule the case is an example of and build it everywhere
  it applies, with no limit on depth, count or place that the rule does
  not need. Reviewers try variations nobody asked for and do not approve
  a special case.
- The syntax is the rule (PLAN.md rule 11): one body language for
  functions, commands, actions, constructors and deletions; every call
  gives a value usable anywhere; an expression works anywhere a value is
  expected and a type anywhere a type is written; something is not
  allowed only because of what it means, never where it is written.
  Every build and review is checked against these.
- Every pull request says in its description how much of ordinary code is
  proved, before and after (PLAN.md rule 12, count/README.md), and a
  program that is no longer proved is told to Niklas before merging.
  Reviewers check it.
- The compiler and the prover know a function by its name only if it is
  declared `intrinsic`, and a new `intrinsic` needs Niklas's yes (PLAN.md
  rule 13). Reviewers look for names.
- Soundness-relevant spec sections get a Lean 4 theorem statement in proofs/;
  unproved obligations are tracked like failing tests.
