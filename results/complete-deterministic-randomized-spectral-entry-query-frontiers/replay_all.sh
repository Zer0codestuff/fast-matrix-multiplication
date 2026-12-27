#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in psd-adaptive psd-nonadaptive general-completion general-nuclear-weighted-mask general-all-schatten-sparse randomized-adaptive randomized-nonadaptive-log-free randomized-adaptive-efficient; do
 (cd "$d"; shasum -a 256 -c SHA256SUMS; if [ -f replay_all.sh ]; then bash replay_all.sh; else bash replay.sh; fi)
done
