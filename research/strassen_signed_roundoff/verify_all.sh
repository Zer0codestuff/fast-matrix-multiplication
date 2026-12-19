#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"

echo "=== [1/3] ultra4-signed-roundoff ==="
(
  cd "$ROOT/ultra4-signed-roundoff"
  shasum -a 256 -c SHA256SUMS
  python3 -B strassen_optimal_diagonal.py --verify
  python3 -B signed.py strassen --verify
  python3 -B strassen_sharp.py --verify
  python3 -B stronger313.py --verify
  python3 -B diag_opt.py --verify
  python3 -B slp.py --verify
)

echo "=== [2/3] ultra4-switched-roundoff ==="
(
  cd "$ROOT/ultra4-switched-roundoff"
  shasum -a 256 -c SHA256SUMS
  python3 -B verify.py 2 13
  python3 -B verify.py 4 13
  python3 -B verify.py 4 19
  python3 -B verify.py 5 13
  python3 -B grouped313.py --verify
)

echo "=== [3/3] ultra4-synth-switch ==="
(
  cd "$ROOT/ultra4-synth-switch"
  shasum -a 256 -c SHA256SUMS
  c++ -O3 -std=c++17 residual_pd.cpp -o residual_pd
  python3 -B optimize.py 4 19 --verify
  python3 -B dual.py sdp_4_19_0_0_0-balanced40.json.gz 4 19 --all --verify
  python3 -B optimize.py 4 19 --balance=40 --fast --verify
  python3 -B optimize.py 5 19 --fast --verify
  rm -f residual_pd
)

echo "ALL_PKG1_VERIFIED_OK"
