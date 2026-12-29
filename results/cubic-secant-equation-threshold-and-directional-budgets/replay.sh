#!/bin/sh
set -eu
cd "$(dirname "$0")"
python="${PYTHON:-python3}"
fresh="$(mktemp ./replay.XXXXXXXX)"
trap 'rm -f "$fresh"' EXIT
for mode in -O -OO
do
    if "$python" -B "$mode" verify.py >"$fresh" 2>&1
    then
        echo "Optimization unexpectedly accepted" >&2
        exit 1
    fi
    grep -Fq 'RuntimeError: Run with assertions enabled' "$fresh"
done
"$python" -B verify.py >"$fresh"
cmp verified.json "$fresh"
printf '%s\n' BYTE_IDENTICAL
