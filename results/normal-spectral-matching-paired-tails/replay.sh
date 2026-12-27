#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -IB verify.py | cmp - upper.txt
python3 -IB transfer.py | cmp - transfer.txt
echo "Both reports reproduced byte for byte."
