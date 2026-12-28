#!/bin/bash
set -eu
cd "$(dirname "$0")"
python3 -B verify_strong.py | cmp - verified_strong.json
echo STRONG_BYTE_IDENTICAL
