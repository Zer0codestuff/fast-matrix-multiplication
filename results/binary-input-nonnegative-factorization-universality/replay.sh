#!/bin/sh
set -eu
cd "$(dirname "$0")"
p="$(printenv PYTHON || echo python3)"
"$p" verify.py | cmp - verified.json
echo BYTE_IDENTICAL
