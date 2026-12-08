#!/usr/bin/env bash
# The one pass/fail command: formatting, lints, unit tests, conformance on
# both implementations (Rust, and the Rust front end with the Lean reference
# model checker and executor), the Lean build, and the open proof obligations.
# CI runs exactly this.
set -euo pipefail
cd "$(dirname "$0")/.."

cargo fmt --all --check
# Two files whose names differ only in case are one file on Windows.
clash=$(git ls-files | tr 'A-Z' 'a-z' | sort | uniq -d)
if [ -n "$clash" ]; then
  echo "file names that differ only in case: $clash" >&2
  exit 1
fi
cargo clippy --workspace --all-targets -- -D warnings
cargo build --workspace --quiet

if command -v lake >/dev/null 2>&1; then
  (cd proofs && lake build)
  reference="$PWD/proofs/.lake/build/bin/entia-ref"
  ENTIA_REF="$reference" cargo test --workspace --quiet
  echo "conformance: Rust implementation"
  target/debug/entia-conformance --impl target/debug/entia
  echo "conformance: Rust front end + Lean reference model checker and executor (audited)"
  target/debug/entia-conformance --impl "target/debug/entia --audit --model-checker $reference --executor $reference"
  # Open obligations are tracked like failing tests. The model checker's
  # obligations (Check.lean) are closed; a new `sorry` there fails the build.
  sorries=$(grep -rn --include='*.lean' -w 'sorry' proofs/Entia | grep -v '^\s*--' || true)
  echo "open proof obligations (sorry): $(printf '%s' "$sorries" | grep -c . || true)"
  printf '%s\n' "$sorries"
  if printf '%s' "$sorries" | grep -q 'Core/Check.lean'; then
    echo "Check.lean must stay free of sorry (PLAN.md E2)" >&2
    exit 1
  fi
else
  echo "lake not found: skipping the Lean build and the Lean conformance run (CI runs them)" >&2
  cargo test --workspace --quiet
  target/debug/entia-conformance --impl target/debug/entia
fi
