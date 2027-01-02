#!/usr/bin/env bash
# The one pass/fail command: formatting, lints, unit tests, conformance on
# both implementations (Rust, and the Rust front end with the Lean reference
# model checker and executor), the Lean build, and the open proof obligations.
#
#   scripts/check.sh            run every step but `certify`, in order
#   scripts/check.sh STEP...    run only the named steps
#
# Steps: format clippy test conformance lean reference count certify; `reference` is
# reference-tests, reference-long-1, reference-long-2 and reference-conformance,
# and the last is reference-conformance-1 and reference-conformance-2. `test` and `conformance`
# are what of `reference` needs no Lean, for a machine without it. `count` is
# count-1 and count-2 (count/README.md; needs Python 3).
# CI runs format, clippy, lean and the parts of `reference` and `count` in parallel jobs
# (.github/workflows/ci.yml). `certify` is on hold (Niklas 2026-12-27; PLAN.md,
# "Left with `--certify` on hold"): it is run by hand only, takes most of an
# hour, and may refuse correct programs that use newer features.
set -euo pipefail
cd "$(dirname "$0")/.."

reference="$PWD/proofs/.lake/build/bin/entia-ref"

step_format() {
  cargo fmt --all --check
  # Two files whose names differ only in case are one file on Windows.
  local clash
  clash=$(git ls-files | tr 'A-Z' 'a-z' | sort | uniq -d)
  if [ -n "$clash" ]; then
    echo "file names that differ only in case: $clash" >&2
    exit 1
  fi
}

step_clippy() {
  cargo clippy --workspace --all-targets -- -D warnings
}

# Unit and differential tests. The differential tests compare with the Lean
# reference only when ENTIA_REF is set (the `reference` step sets it).
step_test() {
  cargo build --workspace --quiet
  cargo test --workspace --quiet
}

step_conformance() {
  cargo build --workspace --quiet
  echo "conformance: Rust implementation"
  target/debug/entia-conformance --impl target/debug/entia
}

# Builds the Lean proofs and the reference program `entia-ref`. Open
# obligations are tracked like failing tests. Every theorem of the core is
# proved; a new `sorry` there fails the build.
step_lean() {
  (cd proofs && lake build)
  local sorries count
  sorries=$(grep -rn --include='*.lean' -w 'sorry' proofs/Entia | grep -v '^\s*--' || true)
  count=$(printf '%s' "$sorries" | grep -c . || true)
  echo "open proof obligations (sorry): $count"
  printf '%s\n' "$sorries"
  if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
    {
      echo "### Open proof obligations: $count"
      if [ "$count" -gt 0 ]; then
        echo '```'
        printf '%s\n' "$sorries"
        echo '```'
      fi
    } >>"$GITHUB_STEP_SUMMARY"
  fi
  if printf '%s' "$sorries" | grep -q 'Entia/Core/'; then
    echo "proofs/Entia/Core must stay free of sorry (PLAN.md)" >&2
    exit 1
  fi
}

# The Rust implementation against the Lean reference, in parts that CI runs in
# jobs of their own (the last one in two), as each takes minutes on every
# processor. All need `entia-ref` from the `lean` step.
step_reference() {
  step_reference-tests
  step_reference-long-1
  step_reference-long-2
  step_reference-conformance
}

need_reference() {
  if [ ! -x "$reference" ]; then
    echo "$reference not found: run the lean step first" >&2
    exit 1
  fi
  cargo build --workspace --quiet
}

# The longest tests that compare with Lean, in two groups that take about as
# long as each other and as the rest of the tests: the file and the name of each.
long_tests_1=(
  "state_differential every_run_shown_breaks_its_rule"
  "expr_differential webassembly_and_reference_evaluator_agree"
)
long_tests_2=(
  "reach_rerun runs_that_break_rules_break_them_in_the_executor"
  "run_differential webassembly_and_reference_executor_agree"
)

# The tests with ENTIA_REF set, so that the differential ones compare with
# Lean: all but the long ones.
step_reference-tests() {
  local skip=() file name
  for test in "${long_tests_1[@]}" "${long_tests_2[@]}"; do
    read -r file name <<<"$test"
    # `--exact`: a longer name that holds this one is not skipped. A second test
    # of the very same name would be, and run nowhere.
    if [ "$(grep -rwF --include='*.rs' "fn $name" crates | wc -l)" != 1 ]; then
      echo "$name must be the name of one test: this step leaves it to reference-long-1 or -2" >&2
      exit 1
    fi
    skip+=(--skip "$name")
  done
  need_reference
  ENTIA_REF="$reference" cargo test --workspace --quiet -- --exact "${skip[@]}"
}

step_reference-long-1() {
  run_long_tests "${long_tests_1[@]}"
}

step_reference-long-2() {
  run_long_tests "${long_tests_2[@]}"
}

run_long_tests() {
  need_reference
  local file name out
  for test in "$@"; do
    read -r file name <<<"$test"
    out=$(ENTIA_REF="$reference" cargo test -p entia_cli --test "$file" --quiet -- --exact "$name" | tee >(cat >&2))
    # A test under another name would be skipped here without a word.
    if ! grep -q ' 1 passed' <<<"$out"; then
      echo "no test $name in $file.rs" >&2
      exit 1
    fi
  done
}

# Every conformance case: checked once, and its commands run by the compiled
# code and by the Lean executor with its audit.
conformance_with_lean() {
  need_reference
  echo "conformance: the compiled code and the Lean reference executor (audited)"
  target/debug/entia-conformance --impl target/debug/entia \
    --impl "target/debug/entia --audit --executor $reference" "$@"
}

step_reference-conformance() {
  conformance_with_lean
}

# Its two halves, for CI. Together they are every case.
step_reference-conformance-1() {
  conformance_with_lean --part 1/2
}

step_reference-conformance-2() {
  conformance_with_lean --part 2/2
}

# How much of ordinary code the prover proves: every program as count/record.txt
# says, and none that is false (count/README.md).
step_count() {
  count_proved 1/1
}

# Its two halves, for CI. Together they are every program.
step_count-1() {
  count_proved 1/2
}

step_count-2() {
  count_proved 2/2
}

# With the release build: the time is the compiler's own, and it takes a third of it.
count_proved() {
  cargo build --release --quiet -p entia_cli
  python3 count/count.py --part "$1"
}

# Lean re-checks every proof of the solver (SPEC.md §7.48): the suite with
# `--certify` must give every case its verdict and diagnostics, and every
# example that is accepted stays accepted. Needs Lean 4.24.0 (elan, as the
# `lean` step, or ENTIA_LEAN). On hold, so only run when it is named.
step_certify() {
  cargo build --workspace --quiet
  ENTIA_REQUIRE_LEAN=1 cargo test -p entia_prove --quiet certify
  echo "conformance: every case with --certify"
  target/debug/entia-conformance --impl target/debug/entia --certify
  local example
  for example in examples/*/; do
    if target/debug/entia check "$example" >/dev/null 2>&1; then
      echo "certify: $example"
      target/debug/entia check "$example" --certify
    fi
  done
}

if [ $# -gt 0 ]; then
  for step in "$@"; do
    case "$step" in
      format | clippy | test | conformance | lean | reference | reference-tests | reference-long-1 | reference-long-2 | reference-conformance | reference-conformance-1 | reference-conformance-2 | count | count-1 | count-2 | certify) "step_$step" ;;
      *)
        echo "unknown step: $step (format clippy test conformance lean reference reference-tests reference-long-1 reference-long-2 reference-conformance reference-conformance-1 reference-conformance-2 count count-1 count-2 certify)" >&2
        exit 2
        ;;
    esac
  done
elif command -v lake >/dev/null 2>&1; then
  step_format
  step_clippy
  step_lean
  # With the reference built, this covers `test` and `conformance` too.
  step_reference
  step_count
  echo "not run: certify (on hold, PLAN.md); scripts/check.sh certify runs it" >&2
else
  echo "lake not found: skipping the Lean build and the Lean conformance run (CI runs them)" >&2
  step_format
  step_clippy
  step_test
  step_conformance
  step_count
fi
