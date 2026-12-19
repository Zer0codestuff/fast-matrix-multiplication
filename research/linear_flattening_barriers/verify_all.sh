#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
echo "=== [1/4] ultra-six-rectangular-potency ==="
(
  cd "$ROOT/ultra-six-rectangular-potency"
  python3 -B verify.py > /dev/null
  echo "PASS rectangular-potency"
)
echo "=== [2/4] ultra-six-five-cactus ==="
(
  cd "$ROOT/ultra-six-five-cactus"
  shasum -a 256 -c SHA256SUMS
  python3 -B replay.py | diff -u results.json -
  echo "PASS five-cactus"
)
echo "=== [3/4] ultra-six-koszul-gap ==="
(
  cd "$ROOT/ultra-six-koszul-gap"
  shasum -a 256 -c SHA256SUMS
  python3 -B verify.py | diff -u results.json -
  echo "PASS koszul-gap"
)
echo "=== [4/4] ultra-six-short-border ==="
(
  cd "$ROOT/ultra-six-short-border"
  shasum -a 256 -c SHA256SUMS
  python3 -B replay.py | diff -u results.json -
  echo "PASS short-border"
)
echo "ALL_NODE_B_OK"
