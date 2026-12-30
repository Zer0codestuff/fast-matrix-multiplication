#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
python3 -B index_verify.py | cmp - index_verified.json
python3 -B nested_verify.py | cmp - nested_verified.json
python3 -B three_verify.py | cmp - three_verified.json
python3 -B threshold_verify.py | cmp - threshold_verified.json
echo BYTE_IDENTICAL
