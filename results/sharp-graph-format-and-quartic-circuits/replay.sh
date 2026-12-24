#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a256 -c SHA256SUMS
python3 -B format_verify.py | cmp - format_verified.json
python3 -B quartic_verify.py | cmp - quartic_verified.json
echo BYTE_IDENTICAL
