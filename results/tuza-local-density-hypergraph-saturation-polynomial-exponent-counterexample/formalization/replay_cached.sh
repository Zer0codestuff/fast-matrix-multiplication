#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base="${1:?Pass the path to .lake/packages of an existing Mathlib build at the pinned revision}"
base="$(cd "$base" && pwd)"
expected=bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04
actual="$(git -C "$base/mathlib" rev-parse HEAD)"
[ "$actual" = "$expected" ]
printf 'Mathlib revision: %s\n' "$actual"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp Pattern.lean Saturation.lean Support.lean TupleCount.lean Frontier.lean "$build/"
paths="$build"
for d in "$base"/*/.lake/build/lib/lean; do
  [ ! -d "$d" ] || paths="$paths:$d"
done
export LEAN_PATH="$paths"
cd "$build"
lean=(elan run leanprover/lean4:v4.38.0-rc2 lean)
"${lean[@]}" --version
for mod in Pattern Saturation Support TupleCount Frontier; do
  printf 'Checking %s.lean\n' "$mod"
  "${lean[@]}" -o "$mod.olean" "$mod.lean"
done
printf 'CLEAN BUILD PASS\n'
