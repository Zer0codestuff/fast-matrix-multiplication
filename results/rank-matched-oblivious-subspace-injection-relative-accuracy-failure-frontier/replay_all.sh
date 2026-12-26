#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in rank-matched-accuracy-and-svd-obstruction dimension-resolved-sharp-least-squares-tail; do
  echo "== $d =="
  (cd "$d" && bash replay.sh)
done
