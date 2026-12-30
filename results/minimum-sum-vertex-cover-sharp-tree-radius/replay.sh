#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_exact.py | cmp - evidence.json
echo BYTE_IDENTICAL
