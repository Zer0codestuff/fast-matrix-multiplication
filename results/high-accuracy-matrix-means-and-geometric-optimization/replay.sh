#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in positive-definite hadamard operator-means; do bash "$d/replay.sh"; done
