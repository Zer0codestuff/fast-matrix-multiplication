#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if python3 -O verify.py >/dev/null 2>&1; then
  echo "ERROR: verify.py did not reject -O" >&2
  exit 1
fi
echo "REJECT_O=OK"

if python3 -OO verify.py >/dev/null 2>&1; then
  echo "ERROR: verify.py did not reject -OO" >&2
  exit 1
fi
echo "REJECT_OO=OK"

shasum -a 256 -c SHA256SUMS

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
python3 -IB verify.py > "$tmp"
diff -u verified.txt "$tmp"
echo "BYTE_IDENTICAL"
