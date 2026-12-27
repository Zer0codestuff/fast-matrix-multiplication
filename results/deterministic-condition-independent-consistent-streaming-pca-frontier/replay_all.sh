#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for child in real-word finite-bit deterministic-real-word deterministic-finite-bit; do (cd "$child"; shasum -a 256 -c SHA256SUMS; bash replay.sh); done
