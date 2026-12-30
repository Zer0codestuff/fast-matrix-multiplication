#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
python3 -B verify.py > "$out"
cmp evidence.json "$out"
echo BYTE_IDENTICAL
