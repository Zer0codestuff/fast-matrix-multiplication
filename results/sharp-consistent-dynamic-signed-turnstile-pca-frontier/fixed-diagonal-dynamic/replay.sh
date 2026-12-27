#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
"${PYTHON:-python3}" -B verify.py | cmp - verified.json
echo BYTE_IDENTICAL
