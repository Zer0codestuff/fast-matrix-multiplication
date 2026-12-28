#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify_unified.py | cmp - evidence.json
printf 'BYTE_IDENTICAL\n'
