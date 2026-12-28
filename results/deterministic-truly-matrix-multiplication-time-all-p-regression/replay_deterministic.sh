#!/bin/bash
set -eu
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
p="$(printenv PYTHON || echo python3)"
"$p" verify.py | cmp - verified.json
"$p" verify_deterministic.py | cmp - verified_deterministic.json
echo BOTH_BYTE_IDENTICAL
