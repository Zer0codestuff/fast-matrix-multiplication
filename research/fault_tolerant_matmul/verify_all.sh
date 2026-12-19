#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
echo "=== [1/4] release_candidate ==="
(
  cd "$ROOT/release_candidate"
  shasum -a 256 -c SHA256SUMS
  python3 -B verify.py > /dev/null
  python3 -B online.py > /dev/null
  echo "PASS release_candidate"
)
echo "=== [2/4] joint-strassen ==="
(
  cd "$ROOT/joint-strassen"
  shasum -a 256 -c SHA256SUMS
  python3 -B verify_joint.py | diff -u joint-selector-check.json -
  python3 -B joint_upper_online.py | diff -u joint-upper-check.json -
  python3 -B adaptive_chunk_online.py | diff -u adaptive-chunk-check.json -
  python3 -B verify_untiled.py | diff -u untiled-check.json -
  echo "PASS joint-strassen"
)
echo "=== [3/4] unrestricted ==="
(
  cd "$ROOT/unrestricted"
  shasum -a 256 -c SHA256SUMS
  python3 -B verify_unrestricted.py | diff -u unrestricted-structure-check.json -
  python3 -B unrestricted_online.py | diff -u unrestricted-online-check.json -
  echo "PASS unrestricted"
)
echo "=== [4/4] universal-dot ==="
(
  cd "$ROOT/universal-dot"
  shasum -a 256 -c SHA256SUMS
  python3 -B verify.py | diff -u replay.txt -
  echo "PASS universal-dot"
)
echo "ALL_NODE_E_OK"
