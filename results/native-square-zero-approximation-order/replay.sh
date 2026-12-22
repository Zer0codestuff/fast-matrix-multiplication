#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify_binary.py | cmp - binary.json
python3 -B verify_first_order.py | cmp - first-order.json
