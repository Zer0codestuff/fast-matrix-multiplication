#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B compile_multislice.py
python3 -B deformation.py
python3 -B hybrid.py
python3 -B verify.py
python3 -B graph_audit.py
python3 -B robust_audit.py
python3 -B partial_audit.py
