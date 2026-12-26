#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
(cd column-projection && bash replay.sh)
(cd inverse-selection && bash replay.sh && bash replay_constructive.sh)
