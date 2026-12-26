#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
cmp <(python3 verify.py) verified.json
echo BYTE_IDENTICAL
