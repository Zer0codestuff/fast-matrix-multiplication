#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
echo "=== [1/2] ultra4-growth-313 ==="
(
  cd "$ROOT/ultra4-growth-313"
  shasum -a 256 -c SHA256SUMS
  python3 -B verify_bundle.py
  python3 -B replay.py --verify meanreflect313.json
  python3 -B phase.py --verify phase313.json
  python3 -B envelope.py --verify envelope313.json
  python3 -B moments.py --verify moment313.json
  python3 -B mix.py --verify nested313.json
)
echo "=== [2/2] ultra-six-rewrite-distance ==="
(
  cd "$ROOT/ultra-six-rewrite-distance"
  shasum -a 256 -c CERTIFICATES.sha256
  c++ -O3 -std=c++17 -Wall -Wextra -Werror join.cpp -o join.run
  c++ -O3 -std=c++17 -Wall -Wextra -Werror sevenjoin.cpp -o sevenjoin.run
  python3 -B smallcheck.py | diff -u smallcheck.json -
  rm -f join.run sevenjoin.run
  echo "PASS smallcheck (full 22-stage C++ replay: python3 -B replay_bundle.py)"
)
echo "ALL_NODE_D_OK"
