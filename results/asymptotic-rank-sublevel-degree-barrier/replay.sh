#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B verify.py | cmp - verified.json
printf '%s\n' BYTE_IDENTICAL
