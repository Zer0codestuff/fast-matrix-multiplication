#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for child in psd-real-ram psd-rational svd-gsvd-real-ram signed-real-ram signed-svd-rational cubic-rational-compiler near-mm-rational generalized-psd-gsvd-rational; do
  (cd "$child"; shasum -a 256 -c SHA256SUMS; bash replay.sh)
done
