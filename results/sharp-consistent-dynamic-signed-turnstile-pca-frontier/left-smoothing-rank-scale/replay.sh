#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
b="$(mktemp)"
trap 'rm -f "$b"' EXIT
"${PYTHON:-python3}" verify.py > "$b"
cmp "$b" verified.json
printf 'BYTE_IDENTICAL\n'
