#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify_rounding.py | cmp - rounding-verified.json
python3 -B verify_cutoff.py | cmp - cutoff-verified.json
printf 'BYTE_IDENTICAL\n'
