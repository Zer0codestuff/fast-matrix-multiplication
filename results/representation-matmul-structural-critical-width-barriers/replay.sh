#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for d in full-blocks partial-outputs finite-group-structure; do (cd "$d" && bash replay.sh); done
