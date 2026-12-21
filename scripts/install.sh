#!/usr/bin/env bash
# Installs the `entia` developer tool: builds it once and puts it in
# ~/.cargo/bin, which rustup already added to PATH. Run it again after
# pulling changes to update the tool.
set -euo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"
if ! command -v cargo >/dev/null 2>&1; then
  echo "Rust is not installed. Install it from https://rustup.rs, open a new terminal, and run this script again." >&2
  exit 1
fi
# The repo pins its Rust version in rust-toolchain.toml. Name that version on
# the cargo command line (cargo +<version>) so rustup does not warn that the
# pin "implicitly overrode" the default toolchain. Same Rust either way.
tc=()
channel="$(sed -n 's/^[[:space:]]*channel[[:space:]]*=[[:space:]]*"\([^"]*\)".*/\1/p' "$repo/rust-toolchain.toml" 2>/dev/null | head -n 1)"
if [ -n "$channel" ] && command -v rustup >/dev/null 2>&1; then
  tc=("+$channel")
  if ! rustup toolchain list | grep -q "^$channel-"; then
    echo "Installing Rust $channel (pinned in rust-toolchain.toml) with rustup."
    rustup toolchain install "$channel" --profile minimal --component rustfmt --component clippy
  fi
fi
echo "Building entia. The first build also builds the Z3 prover from source, which can take 30 minutes or more; later builds are quick."
if ! cargo ${tc[@]+"${tc[@]}"} install --path "$repo/crates/entia_cli" --locked --force --quiet; then
  # Z3 needs CMake, a C++ compiler and Python. Without them, install the
  # tool without the prover so that everything else works.
  echo
  echo "The build with the prover failed (see the messages above). Building without it..."
  cargo ${tc[@]+"${tc[@]}"} install --path "$repo/crates/entia_cli" --locked --force --quiet --no-default-features
  echo
  echo "Installed WITHOUT the prover: programs with 'invariant' in a value or 'requires' on a function are refused."
  echo "To get the prover, install CMake, a C++ compiler and Python, then run this script again."
fi
echo
echo "Installed. Try it:"
echo "  cd $repo/examples/orders"
echo "  entia run"
echo "  entia run shipOrder"
