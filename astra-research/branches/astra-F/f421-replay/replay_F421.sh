#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
python3 verify_F421_residual_from_native_tape.py
CXX=${CXX:-c++}
"$CXX" -O3 -std=c++20 census_F2_residual_punctured_Koszul.cpp -o census
"$CXX" -O3 -std=c++20 check_admissible_basis_with_extra.cpp -o basis_extra
./census residual16_binary_exact_projection.txt . 2>census.log
for a in 0 1 2; do
  ./basis_extra eligible_${a}_5.txt tight_${a}_5.txt eligible_${a}_3.txt tight_${a}_3.txt 2>basis_single_extra_a${a}.log
  cat basis_single_extra_a${a}.log
done
