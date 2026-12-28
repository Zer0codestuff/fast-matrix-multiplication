#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for d in one-sided bilateral inertia all-ranks; do
  echo "$d"
  bash "$d/replay.sh"
done
echo ALL_BYTE_IDENTICAL
