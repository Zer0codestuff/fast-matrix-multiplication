#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for case in stratification rectangular semialgebraic; do
  python3 -B "${case}_verify.py" | cmp - "${case}_verified.json"
done
printf 'BYTE_IDENTICAL\n'
