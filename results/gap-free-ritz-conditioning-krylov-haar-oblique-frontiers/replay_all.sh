#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
for d in unitary-krylov normal-final-and-hyperplane complex-haar-flag real-haar-flag finite-grid-orthogonal fixed-right-oblique two-start-biorthogonal; do
    echo "$d"
    bash "$d/replay.sh"
done
