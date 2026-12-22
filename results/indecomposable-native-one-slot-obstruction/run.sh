#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for p in 2 3; do
  "${CXX:-c++}" -std=c++17 -O3 "rank$p.cpp" -o "$tmp/rank$p"
  echo "Rank tables over F$p"
  python3 -B verify.py "$p" rank | "$tmp/rank$p"
done
for p in 0 2 3; do python3 -B verify.py "$p"; done
