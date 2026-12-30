#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
p=$(mktemp); trap 'rm -f "$p"' EXIT HUP INT TERM
python3 -B verify.py > "$p"
cmp "$p" evidence.json
printf '%s\n' BYTE_IDENTICAL
