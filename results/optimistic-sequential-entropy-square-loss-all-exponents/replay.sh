#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B verify.py > "$tmp"
cmp evidence.json "$tmp"
printf '%s\n' BYTE_IDENTICAL
