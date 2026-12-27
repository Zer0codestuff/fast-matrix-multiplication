#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B verify_power.py > "$t"
cmp "$t" verified_power.json
echo BYTE_IDENTICAL
