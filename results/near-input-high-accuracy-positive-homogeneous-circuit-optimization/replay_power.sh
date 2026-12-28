#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
python3 -B verify_power.py | cmp - verified_power.json
echo BOTH_BYTE_IDENTICAL
