#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

shasum -a 256 -c SHA256SUMS

(
  cd original-threshold
  shasum -a 256 -c SHA256SUMS
  python3 -B replay.py | cmp - replay.json
  python3 -B uniform-replay.py | cmp - uniform-replay.json
  python3 -B root-value-replay.py | cmp - root-value-replay.json
  python3 -B verify_binary_consistency.py | cmp - binary-consistency.json
  python3 -B verify_kcf.py | cmp - kcf-replay.json
  python3 -B verify_three_slice.py | cmp - three-slice-replay.json
  if command -v c++ >/dev/null 2>&1; then
    tmpbin="$(mktemp)"
    trap 'rm -f "$tmpbin"' EXIT
    c++ -O2 -std=c++17 exhaustive-small.cpp -o "$tmpbin"
    "$tmpbin" | cmp - exhaustive-small.json
  fi
)

(
  cd char2-extension
  shasum -a 256 -c SHA256SUMS
  (cd landmark-three-slice-allchar2 && python3 -B verify.py | cmp - replay.json)
  (cd landmark-three-slice-hardness && shasum -a 256 -c SHA256SUMS && python3 -B verify.py | cmp - replay.json)
)

echo "PASS: sharp-slice-rank-threshold"
