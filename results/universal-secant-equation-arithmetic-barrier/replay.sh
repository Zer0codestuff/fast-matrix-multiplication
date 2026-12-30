#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
bash ../../formalization/secant-arithmetic/verify.sh
echo "PASS: universal-secant-equation-arithmetic-barrier"
