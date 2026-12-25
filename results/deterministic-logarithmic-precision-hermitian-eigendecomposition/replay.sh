#!/bin/bash
set -e -o pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS >&2
PYTHONDONTWRITEBYTECODE=1 python3 -B verify.py | cmp - verified.json
printf 'MAIN BYTE_IDENTICAL
'
PYTHONDONTWRITEBYTECODE=1 python3 -B verify_linear.py | cmp - linear-verified.json
printf 'LINEAR BYTE_IDENTICAL
'
