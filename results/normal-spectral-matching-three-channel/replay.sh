#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -IBS check.py 3 | cmp - run.log
python3 -IBS size.py | cmp - size.log
echo "Both three-channel reports reproduced byte for byte."
