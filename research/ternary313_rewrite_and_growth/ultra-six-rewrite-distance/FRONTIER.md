# Exact frontier

The [eight-term characteristic-zero result](EIGHT-SIGNED.md) and [binary parity result](EIGHT.md) are complete. No nine-term global bound has been proved here.

As a targeted continuation, take each of the 21 eight-term binary packets that needed the explicit dyad-span test. They have 6,403 distinct nine-element supersets. In all but 13 incidence-compatible extensions, the new label is a coloop in two modes and can be peeled off while retaining the certified rank-eight original packet. All 13 remaining candidates pass either an exterior-minor test or exhaustive binary dyad-space completion at target eight. No binary 9-to-8 rewrite occurs in this family. See [nine_neighbors.py](nine_neighbors.py) and [nine-neighbors.json](nine-neighbors.json).

A separate optional check exhausts the final five-by-five-by-five eight-term packet over F₃. All 106,382,991 unordered pairs of nonzero projective quotient-coset generators were checked. No seven-term representation exists there either. The characteristic-zero result does **not** rely on this finite-field calculation or on an assumption that reduction preserves denominators. The remaining research target is a nine-slot (or larger) constructive move, not a purported proof that rank 313 is optimal.

## Larger binary nine-term neighborhood

The two exhaustive eight-screens together contain 12,837 distinct incidence-closed eight-supports. Every nine-superset obtained by adjoining a label outside the eight's linear span in at least two modes is tight by the coloop proof. There are 63,152 compatible origin/extra pairs and 31,713 distinct compatible nine-supports. If a nine-set contains two closed eights, each possible extra label is supported in two modes by the other eight, so every duplicate origin occurs in the compatible class. Thus the family comprises 12,837×305−(63,152−31,713) = **3,883,846 distinct nine-sets**.

Of the non-peeled cases, 31,388 pass native exterior matrices, 223 pass projected ones, and 102 need complete binary dyad-space extension. All 102 fail to admit eight products after 333,450,401 independent quotient-generator choices. The native extension routine separately matched the Python counts on all 21 hard radius-eight fragments. A binary nine-slot shortcut, if one exists, must therefore use a set containing **no incidence-closed eight-subset**. There is no global radius-nine conclusion. See [atlas](nine-atlas.json) and [full residual checks](nine-atlas-complete.json). To repeat:

    python3 -B nine_atlas.py > nine-atlas.json
    c++ -O3 -std=c++17 -Wall -Wextra -Werror packet2.cpp -o packet2.run
    python3 -B nine_complete.py
