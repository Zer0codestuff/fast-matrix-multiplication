#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
cmp -s verified.json <(python3 -B verify.py)
echo BYTE_IDENTICAL
