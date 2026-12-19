#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B exposures.py --verify
python3 -B amplitude.py --verify
python3 -B universal_suite.py --verify
python3 -B verify_suite.py
