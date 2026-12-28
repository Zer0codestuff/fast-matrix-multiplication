#!/bin/sh
set -eu
cd "$(dirname "$0")"
shasum -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
echo BYTE_IDENTICAL
