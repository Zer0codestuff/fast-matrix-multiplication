#!/bin/bash
set -e -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
echo BYTE_IDENTICAL
