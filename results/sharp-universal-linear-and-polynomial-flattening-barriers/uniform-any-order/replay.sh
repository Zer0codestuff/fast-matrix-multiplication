#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B verify.py > "$tmp"
cmp "$tmp" verified.json
echo BYTE_IDENTICAL
