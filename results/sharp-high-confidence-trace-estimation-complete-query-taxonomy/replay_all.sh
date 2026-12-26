#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in psd general forward-only; do (cd "$d" && shasum -a 256 -c SHA256SUMS && bash replay.sh); done
