#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B optimize.py 2 13 --verify
python3 -B optimize.py 3 13 10500 0 --balance=40 --verify
python3 -B optimize.py 4 19 --verify
c++ -O3 -std=c++17 residual_pd.cpp -o residual_pd
python3 -B optimize.py 4 19 --balance=40 --fast --verify
python3 -B dual.py sdp_4_19_0_0_0-balanced40.json.gz 4 19 --all --verify
