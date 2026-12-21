#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
PYTHON=$(printenv PYTHON || printf python3)
"$PYTHON" -B positional_radius_replay.py
"$PYTHON" -B pivot_list_replay.py
"$PYTHON" -B adaptive_support_replay.py
