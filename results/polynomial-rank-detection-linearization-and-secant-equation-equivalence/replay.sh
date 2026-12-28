#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
"${PYTHON:-python3}" -B verify.py > "$t"
cmp "$t" verified.json
cat "$t"
