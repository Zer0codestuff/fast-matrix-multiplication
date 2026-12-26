#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 verify_constructive.py | cmp - verified_constructive.json
echo BYTE_IDENTICAL
