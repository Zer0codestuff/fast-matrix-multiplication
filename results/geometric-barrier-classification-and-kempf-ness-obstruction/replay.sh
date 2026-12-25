#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in foundation hyperbolic-existence thin-diameter sharp-inradius curved-projection invariant-spd invariant-symmetric kempf-ness; do
  printf '\n%s\n' "$d"
  bash "$d/replay.sh"
done
