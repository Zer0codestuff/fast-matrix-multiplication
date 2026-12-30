#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash replay.sh
python3 -B oblivious_verify.py | cmp - oblivious_evidence.json
echo OBLIVIOUS_BYTE_IDENTICAL
