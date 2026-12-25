#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in normwise-eigensystem transfer-rounding sparse-correct-rounding relative-pencil-spectrum all-shift-responses analytic-graph-filters; do bash "$d/replay.sh"; done
