#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
( cd near_conformal && bash replay.sh )
( cd large_distortion && bash replay_large.sh && bash replay_rate.sh )
echo ALL_THREE_BYTE_IDENTICAL
