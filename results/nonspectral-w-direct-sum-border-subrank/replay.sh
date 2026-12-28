#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
python3 -B verify.py | cmp - evidence.json
echo BYTE_IDENTICAL
