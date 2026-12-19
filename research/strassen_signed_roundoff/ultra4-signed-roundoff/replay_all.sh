#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B signed.py strassen --verify
python3 -B strassen_optimal_diagonal.py --verify
python3 -B strassen_sharp.py --verify
python3 -B signed.py 313 --verify
python3 -B stronger313.py --verify
python3 -B diag_opt.py --verify
python3 -B slp.py --verify
