#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
(cd robust-contraction && bash replay.sh)
(cd separable-query-converse && bash replay.sh)
