#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT HUP INT TERM
python3 -B verify.py > "$tmp"
cmp "$tmp" evidence.json
echo BYTE_IDENTICAL
