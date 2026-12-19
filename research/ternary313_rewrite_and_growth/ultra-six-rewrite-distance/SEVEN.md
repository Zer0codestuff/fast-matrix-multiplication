# Any integral 312 algorithm must change at least eight product parities

In the A255 ternary 313 algorithm, every sum of at most seven selected original terms has tensor rank exactly equal to the number selected over F₂. Thus any 312-product algorithm over the integers, or over the rationals with odd denominators, can retain at most 305 of the 313 original rank-one tensors **even after reducing modulo two**. This compares the terms up to permutation, not by their position. All signs and even coefficient changes are already invisible in the comparison. A 312 scheme with rational even denominators is outside this conclusion; the [six-product result](SIX.md) applies over all characteristic-zero fields.

The new step covers all 54,580,567,809,196 seven-element subsets, not a random sample. It uses no assumptions about replacement factor supports or their linear forms. It concerns a single rewrite of a fixed decomposition and gives no unrestricted lower bound for matrix multiplication.

## How to verify

1. A minimal compressible subset must have two dependent modes at each label, by [the two-coloop proof](README.md). Over F₂, a seven-element circuit on distinct nonzero projective words has zero sum and no zero-sum triple. A dependence of size four would leave a dependent triple, and a dependence of size five would leave a duplicate. The program joins every triple with every disjoint later quadruple with the same word sum. It separately expands repeated source lines. The three mode inventories have 214,673, 66,882 and 82,753 labeled seven-circuits.

2. When a full seven-circuit occurs, the entire candidate is known. When all circuits have at most six labels, join circuits from different modes at their common labels. A union of size seven again determines the entire candidate. For smaller unions, extend at uncovered labels and finally close completed sets under union up to seven. This last operation handles supports whose smaller closed subsets are rank-tight. All operations are exhaustive. The optional fixed-size cache only skips repeated incidence tests.

3. There are 1,658 incidence-closed candidates of size at most seven. Exterior-power matrix ranks, including one-coordinate projections, settle 1,655. For the other three, take slices along a mode of dimension d=5 or 6. Let U be their matrix span. If six products suffice, U lies in the span V of at most six rank-one matrices. When d=6, V=U. When d=5, either V=U, or V is obtained by adjoining one nonzero rank-one matrix to U. Enumerate every binary rank-one matrix in the remaining two factors, then test whether the rank-one matrices actually in V span U. No extension passes. The largest matrix space tested this way has shape 5×4, with 465 distinct nonzero rank-one matrices.

To replay from this directory:

    c++ -O3 -std=c++17 -Wall -Wextra -Werror join.cpp -o join.run
    c++ -O3 -std=c++17 -Wall -Wextra -Werror sevenjoin.cpp -o sevenjoin.run
    python3 -B seven.py > seven-binary.json
    python3 -B finite_finish.py

The census and its three exceptional cases are in [seven-binary.json](seven-binary.json). The independently computed matrix-space extension counts and zero unresolved cases are in [seven-complete.json](seven-complete.json).
