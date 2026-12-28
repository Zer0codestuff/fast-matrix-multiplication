#!/bin/bash
set -eu
cd "$(dirname "$0")"
p="$(printenv PYTHON || echo python3)"
t="$(mktemp)"
trap 'rm -f "$t"' EXIT
"$p" verify.py > "$t"
cmp "$t" verified.json
echo BYTE_IDENTICAL
