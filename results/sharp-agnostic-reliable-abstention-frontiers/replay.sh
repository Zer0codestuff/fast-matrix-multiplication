#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
bash known-distribution/replay.sh
bash unknown-distribution-censored-thresholds/replay.sh
