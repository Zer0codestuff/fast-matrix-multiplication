#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$ROOT/verify.cpp" -lz -o "$ROOT/verify_fmm"
"$ROOT/verify_fmm" "$ROOT/13x20x28_m4192_ragged_Q.txt.gz"
"$ROOT/verify_fmm" "$ROOT/8x29x29_m3891_ragged_Q.txt.gz"
"$ROOT/verify_fmm" "$ROOT/22x32x32_m11828_ragged_Q.txt.gz"
rm -f "$ROOT/verify_fmm"
echo "ALL_NODE_H_OK"
