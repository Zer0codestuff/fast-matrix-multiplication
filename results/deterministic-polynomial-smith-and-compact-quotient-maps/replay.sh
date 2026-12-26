#!/bin/bash
set -e -o pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
python3 -B verify_compact.py | cmp - verified_compact.json
echo BYTE_IDENTICAL
