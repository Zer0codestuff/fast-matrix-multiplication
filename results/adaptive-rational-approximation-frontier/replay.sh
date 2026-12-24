#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify_frobenius.py | cmp - verified_frobenius.json
python3 -B verify_all_norms.py | cmp - verified_all_norms.json
printf 'BYTE_IDENTICAL\n'
