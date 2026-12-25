#!/bin/bash
set -e -o pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS >&2
for proof in windows certificate space; do
    PYTHONDONTWRITEBYTECODE=1 python3 -B "verify_${proof}.py" | cmp - "${proof}-verified.json"
    printf '%s BYTE_IDENTICAL
' "$proof"
done
