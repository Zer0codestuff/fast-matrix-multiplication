#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
p=$(mktemp)
trap 'rm -f "$p"' EXIT
python3 -B verify.py > "$p"
cmp "$p" evidence.json
printf 'BYTE_IDENTICAL\n'
