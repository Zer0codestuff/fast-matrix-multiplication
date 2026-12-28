#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
"${PYTHON:-python3}" verify.py > "$out"
cmp "$out" verified.json
echo BYTE_IDENTICAL
