#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
( cd lower-bound && bash replay.sh )
( cd conditioned-jordan && bash replay.sh )
( cd moment-algorithm && bash replay.sh )
( cd positive-overlap && bash replay.sh )
