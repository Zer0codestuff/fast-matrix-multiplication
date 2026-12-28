#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in pair family complex; do
  (cd "$d" && bash replay.sh)
done
echo ALL_BYTE_IDENTICAL
