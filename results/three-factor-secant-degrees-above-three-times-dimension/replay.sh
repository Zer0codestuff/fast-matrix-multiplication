#!/bin/sh
set -eu
cd "$(dirname "$0")"
python_bin=${PYTHON:-python3}
check_file=$(mktemp ./replay.XXXXXXXX)
trap 'rm -f "$check_file"' EXIT
trap 'exit 1' HUP INT TERM
"$python_bin" -B verify.py > "$check_file"
cmp verified.json "$check_file"
for flag in -O -OO; do
    if "$python_bin" -B "$flag" verify.py > "$check_file" 2>&1; then
        echo "Unexpected success under $flag" >&2
        exit 1
    fi
    grep -Fq 'RuntimeError: Run with assertions enabled' "$check_file"
done
printf '%s\n' BYTE_IDENTICAL
