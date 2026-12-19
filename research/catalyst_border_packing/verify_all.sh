#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT/ultra-five-divisor-packing"
shasum -a 256 -c POLYNOMIAL-CHECKPOINT.sha256
python3 -B run_polynomial.py
echo "ALL_NODE_A_OK"
