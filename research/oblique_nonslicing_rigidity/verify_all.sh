#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT/ultra-two-nonslicing"
echo "=== [1/4] Core oblique rigidity & recipes ==="
python3 -B verify_319.py
python3 -B verify_recipes.py > /dev/null
echo "PASS verify_recipes"
echo "=== [2/4] Exact <3,8,9>:160 check (C++ + independent Python) ==="
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$ROOT/verify.cpp" -lz -o "$ROOT/verify_fmm"
"$ROOT/verify_fmm" coded-evidence/8x3x9_m160_Q.txt.gz
rm -f "$ROOT/verify_fmm"
python3 -B coded-evidence/independent_160.py > /dev/null
echo "PASS independent_160"
python3 -B coded-evidence/sandwich_border.py > /dev/null
echo "PASS sandwich_border"
echo "=== [3/4] Biaxial mod2, contextual, double-floor, native-pole, universal-border ==="
python3 -B biaxial/verify_mod2.py > /dev/null
echo "PASS verify_mod2"
python3 -B biaxial/contextual/verify_border.py > /dev/null
echo "PASS contextual"
python3 -B biaxial/double-floor/replay.py > /dev/null
echo "PASS double-floor"
python3 -B biaxial/native-pole/replay.py > /dev/null
echo "PASS native-pole"
python3 -B biaxial/universal-border/replay.py > /dev/null
echo "PASS universal-border"
echo "=== [4/4] Primecontexts & saturated core ==="
python3 -B biaxial/primecontexts/verify_atlas.py > /dev/null
echo "PASS primecontexts atlas"
python3 -B biaxial/primecontexts/verify_border3.py > /dev/null
echo "PASS primecontexts border3"
python3 -B biaxial/saturated/verify_core.py > /dev/null
echo "PASS saturated core"
echo "ALL_NODE_G_OK"
