#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for d in sharp-jl-psd-rank-reduction matrix-spencer-supporting-plane matrix-spencer-rational-bit; do (cd "$d" && bash replay.sh); done
