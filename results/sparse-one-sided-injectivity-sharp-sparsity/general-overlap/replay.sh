#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
printf 'BASE_BYTE_IDENTICAL\n'
python3 -B verify_residual.py | cmp - residual.json
printf 'RESIDUAL_BYTE_IDENTICAL\n'
