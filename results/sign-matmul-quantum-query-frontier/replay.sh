#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for proof in main quantum classical; do
  python3 -B "$proof-verify.py" | cmp - "$proof-verified.json"
done
printf 'BYTE_IDENTICAL\n'
