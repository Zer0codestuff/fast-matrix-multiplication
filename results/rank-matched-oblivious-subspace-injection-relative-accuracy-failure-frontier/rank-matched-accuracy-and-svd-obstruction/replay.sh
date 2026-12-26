#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
cmp -s verified.json <(python3 -B verify.py)
echo BYTE_IDENTICAL
