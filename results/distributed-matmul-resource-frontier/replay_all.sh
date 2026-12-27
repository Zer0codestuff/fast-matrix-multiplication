#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for d in traffic-covers-ownership two-stationary-modes one-stationary-mode; do
  (cd "$d"; shasum -a 256 -c SHA256SUMS; bash replay.sh)
done
