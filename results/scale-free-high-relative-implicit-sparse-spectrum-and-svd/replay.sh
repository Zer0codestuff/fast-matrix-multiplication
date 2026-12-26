#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
for d in positive-rank-one triangular-arrowhead path-bidiagonal bounded-treewidth; do bash "$d/replay.sh"; done
