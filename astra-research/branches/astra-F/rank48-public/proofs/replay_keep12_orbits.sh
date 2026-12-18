#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
d="$PWD/rank48-public/proofs"
export TMPDIR="$d/tmp"
mkdir -p "$TMPDIR"
reps=$(python3 -B - <<'PY'
from pathlib import Path
import json
D=Path('rank48-public')
I=json.loads((D/'201_core_projected_pair_omission_orbits.json').read_text())['cases'][1]
for O in I['orbits_members']:
    hits=[]
    for a,b in O:
        p=D/f'4x4x4_48_201_binary_rank16_sat_keep12_omit{a}-{b}_plant0.json'
        if p.exists():
            x=json.loads(p.read_text())
            if x['result'] is False:hits.append((x['solver_stats']['conflicts'],a,b))
    a,b=min(hits)[1:] if hits else O[0]
    print(f'{a},{b}')
PY
)
for k in $reps; do
  nk=$(printf '%s' "$k" | tr ',' '-')
  n="4x4x4_48_201_binary_rank16_sat_keep12_omit$nk"
  python3 -B rank48-public/residual_sat.py --omit "$k" --lex --budget "${BUDGET:-5000000}" --proof > "$d/$n.solver.log"
  if [ -f "$d/$n.drat.gz" ]; then
    gzip -dc "$d/$n.cnf.gz" > "$TMPDIR/$n.cnf"
    gzip -dc "$d/$n.drat.gz" > "$TMPDIR/$n.drat"
    "$d/drat-trim.run" "$TMPDIR/$n.cnf" "$TMPDIR/$n.drat" > "$d/$n.check.log"
    grep -q 's VERIFIED' "$d/$n.check.log"
    rm "$TMPDIR/$n.cnf" "$TMPDIR/$n.drat"
    printf "%s VERIFIED\n" "$k"
  else
    printf "%s " "$k"
    tail -1 "$d/$n.solver.log"
  fi
done
