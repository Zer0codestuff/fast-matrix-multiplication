#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -IB flow.py | cmp - flow-report.txt
python3 -IB strip.py | cmp - strip-report.txt
python3 -IB dynamic.py | cmp - dynamic-report.txt
echo "All three SP-07 reports reproduced byte for byte."
