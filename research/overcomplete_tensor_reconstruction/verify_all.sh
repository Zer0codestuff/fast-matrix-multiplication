#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"

echo "=== [1/4] ultra-six-three-slice ==="
(
  cd "$ROOT/ultra-six-three-slice"
  shasum -a 256 -c SHA256SUMS
  python3 -B verify.py
)

echo "=== [2/4] ultra-six-rectangular-reconstruction ==="
(
  cd "$ROOT/ultra-six-rectangular-reconstruction"
  shasum -a 256 -c SHA256SUMS
  c++ -O3 -std=c++17 projective.cpp -o projective.run
  python3 -B verify.py
)

echo "=== [3/4] ultra-six-koszul-peeling ==="
(
  cd "$ROOT/ultra-six-koszul-peeling"
  shasum -a 256 -c SHA256SUMS
  python3 -B verify.py ../ultra-six-rectangular-reconstruction/projective.run | diff -u results.json -
  echo "PASS koszul-peeling"
  rm -f ../ultra-six-rectangular-reconstruction/projective.run
)

echo "=== [4/4] ultra-six-transverse-extensions ==="
(
  cd "$ROOT/ultra-six-transverse-extensions"
  shasum -a 256 -c SHA256SUMS
  python3 -B pencil_examples.py | diff -u pencil-examples.json -
  python3 -B replay.py | diff -u results.json -
  echo "PASS transverse-extensions"
)

echo "ALL_PKG2_VERIFIED_OK"
