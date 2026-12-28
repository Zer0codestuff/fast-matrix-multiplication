#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
PYTHON_BIN=$(printenv PYTHON || true)
if [ -z "$PYTHON_BIN" ]; then PYTHON_BIN=python3; fi
"$PYTHON_BIN" verify.py > "$tmp"
cmp "$tmp" verified.json
echo BYTE_IDENTICAL
