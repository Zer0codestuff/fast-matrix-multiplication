#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
: "${PYTHON:=python3}"
tmp=$(mktemp); trap 'rm -f "$tmp"' EXIT
"$PYTHON" verify.py > "$tmp"
cmp "$tmp" verified.json
echo BYTE_IDENTICAL
