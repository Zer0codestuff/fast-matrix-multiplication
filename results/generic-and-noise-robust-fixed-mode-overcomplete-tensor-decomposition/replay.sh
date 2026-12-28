#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for d in strict-four-slices saturated-four-slices fixed-odd-koszul robust-iid-fixed-mode; do (cd "$d" && bash replay.sh); done
