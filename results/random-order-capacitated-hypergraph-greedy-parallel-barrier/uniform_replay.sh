#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B uniform_verify.py | cmp - uniform_evidence.json
echo BYTE_IDENTICAL
