#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

shasum -a 256 -c SHA256SUMS

set +e
python3 -IBO verify.py >/dev/null 2>&1
rc_o=$?
python3 -IBOO verify.py >/dev/null 2>&1
rc_oo=$?
set -e
if [ "$rc_o" -ne 2 ] || [ "$rc_oo" -ne 2 ]; then
  echo "FAIL: -O/-OO must exit with code 2 (got $rc_o, $rc_oo)" >&2
  exit 1
fi

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
python3 -IB verify.py > "$tmp"
cmp -s "$tmp" verified.txt
echo "BYTE_IDENTICAL"
