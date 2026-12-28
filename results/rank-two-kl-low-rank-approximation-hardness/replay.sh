#!/bin/bash
set -eu
cd "$(dirname "$0")"
python3 -B verify.py | cmp - verified.json
echo BYTE_IDENTICAL
