#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
d="$PWD/rank48-public/proofs"
export TMPDIR="$d/tmp"
mkdir -p "$TMPDIR"
for k in $(seq 0 13); do
  n="4x4x4_48_201_binary_rank16_sat_keep13_drop$k"
  python3 -B rank48-public/residual_sat.py --keep 13 --drop "$k" --lex --budget 50000 --proof > "$d/$n.solver.log"
  gzip -dc "$d/$n.cnf.gz" > "$TMPDIR/keep13-$k.cnf"
  gzip -dc "$d/$n.drat.gz" > "$TMPDIR/keep13-$k.drat"
  "$d/drat-trim.run" "$TMPDIR/keep13-$k.cnf" "$TMPDIR/keep13-$k.drat" > "$d/$n.check.log"
  grep -q 's VERIFIED' "$d/$n.check.log"
  rm "$TMPDIR/keep13-$k.cnf" "$TMPDIR/keep13-$k.drat"
done
