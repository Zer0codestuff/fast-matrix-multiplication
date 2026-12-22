#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
CXX=${CXX:-c++}
python3 ../f421-replay/verify_F421_residual_from_native_tape.py
sh replay_F423.sh
python3 emit_F424_transported_tight_guards.py
"$CXX" -O3 -std=c++20 verify_F424_all_nonheavy_impossible.cpp -o no16_allnonheavy
./no16_allnonheavy ../f421-replay/residual16_binary_exact_projection.txt F424_all_nonheavy_guards.txt
"$CXX" -O3 -std=c++20 verify_F424_rank16_heavy_exclusion.cpp -o verify_F424_heavy
./verify_F424_heavy doublecaps ../f421-replay/residual16_binary_exact_projection.txt 16 5 0 22
./verify_F424_heavy doublecaps ../f421-replay/residual16_binary_exact_projection.txt 16 5 0 17 orbits_0_after_17.txt
