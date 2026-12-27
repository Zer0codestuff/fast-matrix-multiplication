#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for d in sharp-single-transition fixed-diagonal-dynamic finite-bit-turnstile three-sketch-memory left-smoothing-rank-scale; do
  echo "$d"
  bash "$d/replay.sh"
done
