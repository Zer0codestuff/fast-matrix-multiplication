#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 verify.py > "$out"
cmp "$out" verified.json
echo BYTE_IDENTICAL
