#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT/ultra4-deterministic-componentwise"
bash replay_all.sh
echo "ALL_NODE_C1_OK"
