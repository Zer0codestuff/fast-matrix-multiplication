#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
p="$(printenv PYTHON || echo python3)"
"$p" -B verify.py | cmp - verified.json
echo BYTE_IDENTICAL
