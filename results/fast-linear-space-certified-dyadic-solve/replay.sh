#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
python3 -B verify_strict.py | cmp - verified_strict.json
echo BYTE_IDENTICAL
