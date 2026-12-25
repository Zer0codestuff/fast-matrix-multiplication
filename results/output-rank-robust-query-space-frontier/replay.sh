#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify_field.py | cmp - verified_field.json
python3 -B verify_integer.py | cmp - verified_integer.json
python3 -B verify_bits.py | cmp - verified_bits.json
python3 -B verify_rank_one.py | cmp - verified_rank_one.json
python3 -B verify_robust.py | cmp - verified_robust.json
python3 -B verify_numerical.py | cmp - verified_numerical.json
python3 -B verify_rank_one_exact.py | cmp - verified_rank_one_exact.json
echo BYTE_IDENTICAL
