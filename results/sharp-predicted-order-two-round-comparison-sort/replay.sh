#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
f=$(mktemp)
trap 'rm -f "$f"' EXIT
python3 -B verify.py > "$f"
cmp evidence.json "$f"
echo BYTE_IDENTICAL
