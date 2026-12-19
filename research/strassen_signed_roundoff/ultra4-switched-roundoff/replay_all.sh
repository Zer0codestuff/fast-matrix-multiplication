#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B verify.py 2 13
python3 -B verify.py 4 13
python3 -B verify.py 4 19
python3 -B verify.py 5 13
if [ -f verified6_13.json ]; then
    python3 -B verify.py 6 13
fi
python3 -B grouped313.py --verify
