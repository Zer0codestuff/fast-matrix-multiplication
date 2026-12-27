#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
bash real-arithmetic/replay.sh
bash finite-word/replay.sh
