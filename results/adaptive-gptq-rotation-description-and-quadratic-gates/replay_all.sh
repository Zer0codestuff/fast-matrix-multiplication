#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash fixed-condition/replay.sh
bash wide-condition/replay.sh
