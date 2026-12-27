#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if python3 -O verify.py --max-q 5 >/dev/null 2>&1; then
  echo "ERROR: verify.py did not reject -O" >&2
  exit 1
fi
echo "REJECT_O=OK"

if python3 -OO verify.py --max-q 5 >/dev/null 2>&1; then
  echo "ERROR: verify.py did not reject -OO" >&2
  exit 1
fi
echo "REJECT_OO=OK"

shasum -a 256 -c SHA256SUMS

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
if [ "${1:-}" = "--quick" ]; then
  python3 -IB verify.py --max-q 40 > "$tmp"
  diff -u <(head -n 10 verified.txt) <(head -n 10 "$tmp")
  echo "QUICK_PREFIX_BYTE_IDENTICAL"
else
  python3 -IB verify.py --max-q 300 > "$tmp"
  diff -u verified.txt "$tmp"
  echo "BYTE_IDENTICAL"
fi
