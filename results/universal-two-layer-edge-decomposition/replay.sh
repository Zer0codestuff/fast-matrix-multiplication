#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
p=$(mktemp)
trap 'rm -f "$p"' EXIT
python3 -B exact.py > "$p"
cmp evidence.json "$p"
echo BYTE_IDENTICAL
