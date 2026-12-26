#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py | cmp - verified.json
echo BYTE_IDENTICAL
