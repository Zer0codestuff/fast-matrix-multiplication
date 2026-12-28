#!/bin/bash
# Rebuild from these exact sources in the already pinned SecantDegree Mathlib environment.
set -euo pipefail
DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="${SECANT_LEAN_ROOT:-$(cd "$DIR/../../../.." && pwd)/formalization/secant-degree}"
LAKE="${LAKE:-$HOME/.elan/bin/lake}"
# A fresh private output directory, never trust an earlier olean.
BUILD="$(mktemp -d "$DIR/build.XXXXXX")"
export DIR BUILD
cd "$ROOT"
"$LAKE" env bash -c '
  set -euo pipefail
  export LEAN_PATH="$BUILD:$LEAN_PATH"
  lean --version
  for MODULE in Projection Tape Barrier; do
    echo "Building $MODULE"
    lean -R "$DIR" -o "$BUILD/$MODULE.olean" "$DIR/$MODULE.lean"
  done
' 2>&1 | tee "$BUILD/build.log"
if grep -Eq 'sorryAx|error:|declaration uses .sorry.' "$BUILD/build.log"; then
  echo "FAIL: error or nonstandard sorry axiom" >&2; exit 1
fi
COUNT="$(grep -Fc "depends on axioms: [propext, Classical.choice, Quot.sound]" "$BUILD/build.log")"
test "$COUNT" -eq 7
echo "PASS: all seven audited declarations depend only on propext, Classical.choice, Quot.sound"
echo "Fresh output: $BUILD"
