#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
bash replay.sh
bash replay_power.sh
