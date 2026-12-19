#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"

echo "=== [1/2] ultra4-arithmetic-lower-bound ==="
(
  cd "$ROOT/ultra4-arithmetic-lower-bound"
  bash replay_all.sh
)

echo "=== [2/2] ultra4-componentwise-equivalence ==="
(
  cd "$ROOT/ultra4-componentwise-equivalence"
  bash replay_all.sh
)

echo "ALL_PKG3_VERIFIED_OK"
