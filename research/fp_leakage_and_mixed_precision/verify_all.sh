#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
echo "=== [1/4] ultra4-leakage ==="
(
  cd "$ROOT/ultra4-leakage"
  shasum -a 256 -c SHA256SUMS
  python3 -B replay.py
  python3 -B coarse.py
)
echo "=== [2/4] ultra4-deterministic-zero ==="
(
  cd "$ROOT/ultra4-deterministic-zero"
  shasum -a 256 -c SHA256SUMS
  bash replay_all.sh
)
echo "=== [3/4] ultra4-mixed-accuracy ==="
(
  cd "$ROOT/ultra4-mixed-accuracy"
  shasum -a 256 -c SHA256SUMS
  bash replay_all.sh
)
echo "=== [4/4] ultra4-local-accuracy ==="
(
  cd "$ROOT/ultra4-local-accuracy"
  shasum -a 256 -c SHA256SUMS
  bash replay_all.sh
)
echo "ALL_NODE_C2_OK"
