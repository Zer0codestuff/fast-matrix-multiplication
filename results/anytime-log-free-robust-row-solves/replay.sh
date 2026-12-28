#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
"${PYTHON:-python3}" verify.py > "$tmp"
cmp "$tmp" verified.json
echo BYTE_IDENTICAL
