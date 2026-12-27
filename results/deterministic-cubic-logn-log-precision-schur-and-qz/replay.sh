#!/bin/bash
set -e -o pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -IB verify.py | cmp - verified.txt
echo BYTE_IDENTICAL
