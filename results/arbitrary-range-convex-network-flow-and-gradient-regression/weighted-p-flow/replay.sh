#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$(printenv PYTHON || echo python3)"
"$p" verify.py | cmp - verified.json
printf 'BYTE_IDENTICAL\n'
