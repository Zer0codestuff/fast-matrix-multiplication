#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
f=$(mktemp)
trap 'rm -f "$f"' EXIT
python3 verify.py > "$f"
cmp verified.json "$f"
echo BYTE_IDENTICAL
