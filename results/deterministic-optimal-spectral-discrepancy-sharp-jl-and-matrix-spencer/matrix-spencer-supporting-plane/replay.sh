#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$(printenv PYTHON || echo python3)"
t="$(mktemp)"
trap 'rm -f "$t"' EXIT
"$p" verify.py > "$t"
cmp "$t" verified.json
printf 'BYTE_IDENTICAL\n'
