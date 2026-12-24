#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for t in upper jet chart bits gap; do python3 -B "verify_${t}.py"|cmp - "verified-${t}.json"; done
echo BYTE_IDENTICAL
