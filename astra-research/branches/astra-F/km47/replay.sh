#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 -B km47/prepare_km_seed.py --wide > km47/prepare_km_seed.log
./check_slice_pairs.run km47/km47_two_slice_wide.bin > km47/km47_two_slice_wide_results.txt
python3 -B km47/complete_km.py prepare > km47/prepare_rescue.log
./check_rankone_rescue.run km47/km47_rankone_rescue_wide.bin > km47/km47_rankone_rescue_wide_results.txt
./check_rankone_rescue_transposed.run km47/km47_rankone_rescue_wide.bin > km47/km47_rankone_transposed_wide_results.txt 2> km47/transposed.log
python3 -B - <<'PY'
from compare_rankone_enumerations import witnesses
a=witnesses('km47/km47_rankone_rescue_wide_results.txt')
b={tuple(map(int,l.split())) for l in open('km47/km47_rankone_transposed_wide_results.txt')}
assert a==b
print('independent candidates',len(a))
PY
python3 -B km47/complete_km.py 16 > km47/completion.log
