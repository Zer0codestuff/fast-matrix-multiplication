#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
T=$(mktemp)
trap 'rm -f "$T"' EXIT
python3 -B verify.py > "$T"
cmp evidence.json "$T"
echo BYTE_IDENTICAL
