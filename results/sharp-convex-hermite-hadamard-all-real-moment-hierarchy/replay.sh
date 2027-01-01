#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B verify.py > "$tmp"
cmp evidence.json "$tmp"
cat "$tmp"
printf 'BYTE_IDENTICAL\n'
