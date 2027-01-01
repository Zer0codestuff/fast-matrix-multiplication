#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_rate.py | cmp - evidence_rate.json
echo BYTE_IDENTICAL
