#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if command -v shasum >/dev/null 2>&1; then shasum -a 256 -c SHA256SUMS; else sha256sum -c SHA256SUMS; fi
python3 -B verify.py | cmp - verified.json
echo BYTE_IDENTICAL
