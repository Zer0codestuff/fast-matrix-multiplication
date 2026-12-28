#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
PYTHONDONTWRITEBYTECODE=1 "${PYTHON:-python3}" verify.py | cmp - verified.json
echo BYTE_IDENTICAL
