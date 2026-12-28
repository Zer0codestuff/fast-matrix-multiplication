#!/bin/sh
set -eu
cd "$(dirname "$0")"
for d in even-symmetric symmetric-nuisance higher-multidegree all-mixed-degrees; do
  (cd "$d" && bash replay.sh)
done
