#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
for s in "$@"; do
  d="$PWD/class-seeds/$s"
  mkdir -p "$d"
  export FMM_SEED_DIR="$d"
  export FMM_ANCHOR_NAME="Tomar $s rank 47 mod2"
  case "$s" in
      *-sparse) python3 -B class-seeds/prepare_transformed.py "${s%-sparse}" > "$d/prepare.log" ;;
      *) python3 -B class-seeds/prepare_tomar_classes.py "$s" > "$d/prepare.log" ;;
  esac
  ./check_slice_pairs.run "$d/km47_two_slice_wide.bin" > "$d/km47_two_slice_wide_results.txt"
  python3 -B km47/complete_km.py prepare > "$d/rescue-prepare.log"
  ./check_rankone_rescue.run "$d/km47_rankone_rescue_wide.bin" > "$d/km47_rankone_rescue_wide_results.txt"
  ./check_rankone_rescue_transposed.run "$d/km47_rankone_rescue_wide.bin" > "$d/km47_rankone_transposed_wide_results.txt" 2> "$d/transposed.log"
  python3 -B - <<'PY' > "$d/enum-compare.log"
from pathlib import Path
import os
from compare_rankone_enumerations import witnesses
d=Path(os.environ['FMM_SEED_DIR'])
a=witnesses(d/'km47_rankone_rescue_wide_results.txt')
b={tuple(map(int,l.split())) for l in open(d/'km47_rankone_transposed_wide_results.txt')}
assert a==b
print('independent candidates',len(a))
PY
  KM_ALPHABET=3 python3 -B km47/complete_km.py 1 > "$d/completion.log"
  if [ -e "$d/km50_candidate001_mod4.json" ] && [ ! -e "$d/km50_integer_factors.json" ]; then
    python3 -B km47/sparse_gauge.py --shear > "$d/sparse-gauge.log"
    KM_ALPHABET=3 python3 -B - <<'PY' > "$d/sparse-lift.log"
import sys
sys.path.insert(0,'km47')
from complete_km import *
n=2 if (home/'km50_candidate002_mod4.json').exists() else 3
F=read(f'km50_candidate{n:03d}_mod4.json')['terms']
print(lift(F,full_tensors(F)[1],n),flush=True)
PY
  fi
done
