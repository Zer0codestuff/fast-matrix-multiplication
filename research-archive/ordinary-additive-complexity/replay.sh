#!/bin/sh
set -eu
cd "$(dirname "$0")"
for pair in 'verify_log_hessian.py LOG-HESSIAN-REPLAY.json' 'verify_cut_cycle.py CUT-CYCLE-REPLAY.json' 'verify_quotient_distance.py QUOTIENT-DISTANCE-REPLAY.json' 'verify_taylor_cut.py TAYLOR-CUT-REPLAY.json'; do
  set -- $pair
  python3 "$1" | cmp - "$2"
  printf '%s: PASS\n' "$1"
done
