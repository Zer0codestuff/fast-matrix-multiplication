#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$(printenv PYTHON || echo python3)"
"$p" -B verify.py | cmp - verified.json
echo BYTE_IDENTICAL
