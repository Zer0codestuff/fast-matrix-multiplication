#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT/ultra-three-inner-symmetry"
shasum -a 256 -c SHA256SUMS
python3 -B check_all.py
echo "ALL_NODE_F_OK"
