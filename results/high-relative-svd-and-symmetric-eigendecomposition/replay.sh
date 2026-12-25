#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in integer batched rank-sensitive rrd; do bash "$d/replay.sh"; done
