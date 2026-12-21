#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in paired cyclic; do
  (cd "$d" && python3 -B verify.py | cmp - verified.json)
done
