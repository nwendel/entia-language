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
- Soundness-relevant spec sections get a Lean 4 theorem statement in proofs/;
  unproved obligations are tracked like failing tests.
