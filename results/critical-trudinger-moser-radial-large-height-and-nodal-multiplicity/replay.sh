#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c AUTHOR_SHA256SUMS
python3 -B verify.py | cmp - evidence.json
echo BYTE_IDENTICAL
