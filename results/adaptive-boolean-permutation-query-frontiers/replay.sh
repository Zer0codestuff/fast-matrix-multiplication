#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for s in paq quantum classical robust; do
 python3 -B "${s}_verify.py" | cmp - "${s}_verified.json"
done
echo BYTE_IDENTICAL
