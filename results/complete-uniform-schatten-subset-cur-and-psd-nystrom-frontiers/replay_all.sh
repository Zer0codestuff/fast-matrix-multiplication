#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
for d in fixed-high-p uniform-high-p fixed-low-p-rank-constrained uniform-low-p-rank-constrained uniform-low-p-projection cur-and-dominated-nystrom same-index-psd-and-domination-price; do
    echo "$d"
    if [[ "$d" == "uniform-low-p-projection" ]]; then
        (cd "$d"; sha256sum -c SHA256SUMS; python3 verify.py | cmp - verified.json; echo BYTE_IDENTICAL)
    else
        bash "$d/replay.sh"
    fi
    if [[ "$d" == "fixed-high-p" ]]; then bash "$d/replay_multirank.sh"; fi
done
