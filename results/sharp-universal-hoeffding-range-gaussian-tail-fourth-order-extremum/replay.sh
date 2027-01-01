#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
p="$(mktemp)"; q="$(mktemp)"
trap 'rm -f "$p" "$q"' EXIT
python3 -B verify_hoeffding.py > "$p"
cmp evidence_hoeffding.json "$p"
python3 -B verify_rademacher.py > "$q"
cmp evidence_rademacher.json "$q"
echo BOTH_BYTE_IDENTICAL

