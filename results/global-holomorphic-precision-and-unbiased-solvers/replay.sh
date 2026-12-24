#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
pids=()
for k in scalar finite array shadow convex solve rare_solve lazy_inverse; do
  (python3 -B "${k}_verify.py" | cmp - "${k}_verified.json") &
  pids+=("$!")
done
for p in "${pids[@]}"; do wait "$p"; done
echo BYTE_IDENTICAL
