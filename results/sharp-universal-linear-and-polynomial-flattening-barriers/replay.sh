#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for x in rectangular-three-factor uniform-any-order characteristic-free polynomial-rank-additivity; do
 (cd "$x" && bash replay.sh)
done
