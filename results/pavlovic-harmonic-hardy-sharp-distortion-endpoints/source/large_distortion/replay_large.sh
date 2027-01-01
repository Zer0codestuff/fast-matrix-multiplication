#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_large.py | cmp - evidence_large.json
echo BYTE_IDENTICAL
