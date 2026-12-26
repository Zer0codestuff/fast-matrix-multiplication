#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 verify_multirank.py | cmp - verified_multirank.json
echo BYTE_IDENTICAL
