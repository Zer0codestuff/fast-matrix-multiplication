#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
CXX=${CXX:-c++}
mkdir -p doublecaps
"$CXX" -O3 -std=c++20 census_F2_rank16_code_paired_caps_double.cpp -o census16double
./census16double ../f421-replay/residual16_binary_exact_projection.txt doublecaps >census16double.log 2>&1
"$CXX" -O3 -std=c++20 census_F422_recursive_codimension_caps.cpp -o census_recursive
./census_recursive doublecaps >census_recursive_double.log
python3 verify_F423_projective_support_distinct.py
python3 verify_F422_axis0_orbits.py
