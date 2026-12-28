#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for d in sharp-projection-minimum global-torus-prefix-rigidity; do (cd "$d" && bash replay.sh); done
