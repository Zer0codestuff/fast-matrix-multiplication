#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for d in weighted-p-flow shifted-mixed-flow graph-voltage-regression; do (cd "$d" && bash replay.sh); done
