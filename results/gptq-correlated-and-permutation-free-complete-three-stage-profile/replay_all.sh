#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash correlated/replay.sh
bash three-rounds/replay.sh
