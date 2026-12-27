#!/usr/bin/env bash
# Has cargo link the ready-made library of the Z3 release instead of compiling
# Z3 from source, which takes 15 to 24 minutes on GitHub's machines and is
# lost with the rest of the Rust cache when a changed `Cargo.toml` or
# `Cargo.lock` empties it. Every CI job that builds Rust runs it before cargo
# (.github/workflows/ci.yml); it can be run by hand on any Linux x64 machine
# with glibc 2.39 or newer. Without it the build compiles Z3, as the install
# scripts do.
#
# The Z3 is the version `Cargo.lock` names (the crate `z3-src`), so both ways
# prove with the same solver. A change of that version stops here until
# `sha256` below is the new release's.
#
# How: cargo does not run the build script of a crate that links a native
# library (`links = "z3"`, in `z3-sys`) when its configuration says how to
# link that library. That is written to `config.toml` in cargo's home folder.
set -euo pipefail
cd "$(dirname "$0")/.."

version=5.4.1
sha256=b548bac48ef2452b4e09ea2945cf4b011d5f43fcf39e4799df268ee7e0769d85

if [ "$(uname -sm)" != "Linux x86_64" ]; then
  echo "scripts/z3.sh is for Linux x64 only: build without it" >&2
  exit 1
fi

# `z3-src` 504.1.0 is Z3 5.4.1.
crate=$(grep -A1 '^name = "z3-src"$' Cargo.lock | sed -n 's/^version = "\(.*\)"$/\1/p') || true
if [ -z "$crate" ]; then
  echo "Cargo.lock names no z3-src: scripts/z3.sh cannot tell which Z3 to link" >&2
  exit 1
fi
IFS=. read -r major_minor patch _ <<<"$crate"
locked="$((major_minor / 100)).$((major_minor % 100)).$patch"
if [ "$locked" != "$version" ]; then
  echo "Cargo.lock has Z3 $locked, scripts/z3.sh has $version: update its version and sha256" >&2
  exit 1
fi

dir="${XDG_CACHE_HOME:-$HOME/.cache}/entia-z3/$version"
if [ ! -f "$dir/libz3.a" ]; then
  name="z3-$version-x64-glibc-2.39"
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  curl -sSfL --retry 5 --retry-all-errors -o "$tmp/z3.zip" \
    "https://github.com/Z3Prover/z3/releases/download/z3-$version/$name.zip"
  echo "$sha256  $tmp/z3.zip" | sha256sum --check --quiet
  unzip -q -j "$tmp/z3.zip" "$name/bin/libz3.a" -d "$tmp"
  mkdir -p "$dir"
  mv "$tmp/libz3.a" "$dir/libz3.a"
fi

config="${CARGO_HOME:-$HOME/.cargo}/config.toml"
section="[target.x86_64-unknown-linux-gnu.z3]"
wanted="$section
rustc-link-search = [\"native=$dir\"]
rustc-link-lib = [\"static=z3\", \"stdc++\"]
version_major = \"${version%%.*}\"
version_minor = \"$((major_minor % 100))\"
version_patch = \"$patch\""
if [ -f "$config" ] && grep -qF "$section" "$config"; then
  if [ "$(grep -F -A5 "$section" "$config")" != "$wanted" ]; then
    echo "$config has another $section: remove it and run this again" >&2
    exit 1
  fi
else
  mkdir -p "$(dirname "$config")"
  printf '\n%s\n' "$wanted" >>"$config"
fi
echo "Z3 $version: $dir/libz3.a"
