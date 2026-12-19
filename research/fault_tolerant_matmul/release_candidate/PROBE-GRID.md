# Exact universal rank-one checksum designs for a 2×2 output

This is a fixed measurement problem for a matrix product's output error, independent of the bilinear formula used. A probe is a scalar rank-one contraction with integer row and column weights. Repeated probes are allowed. A list has robust distance t if deleting any t−1 check values still determines an arbitrary 2×2 output error over every associative ring. In particular distance 2f+1 permits correction of f arbitrary faulty measurements.

For t≥1 the minimum length is

    ceil(9t/4) + 1          if t=1 or t≡3 mod 4;
    ceil(9t/4)              otherwise.

Every optimum length is attained with only Boolean weights. For example, distances 1, 2, 3, 4 and 5 take respectively 4, 5, 8, 9 and 12 probes.

## Integer program that is exact over every ring

In characteristic two, the nonzero row and column directions are (1,0), (0,1) and (1,1). Thus a list of integer checks, reduced modulo two, is described by a 3×3 matrix of multiplicities x. A probe with zero reduction cannot help the binary lower bound. If a probe has a row or column vector with common factor two, it may be discarded for that bound.

A nonzero rank-one error over F₂ is detected by the complement of exactly one row and one column, making one 2×2 rectangle of probe positions. A rank-two error over F₂ is detected by the complement of one 3×3 permutation: each of the three left directions produces a distinct nonzero projective row, and each resulting row has a unique orthogonal Boolean right direction. All nine rectangle patterns and all six permutation-complement patterns occur. Every one of these sums of multiplicities must be at least t.

Conversely, those 15 inequalities suffice over every ring for the Boolean probes. Over any field, the three Boolean directions are projectively distinct. A nonzero rank-one error is detected on some rectangle; a nonzero rank-two error can vanish on at most a partial matching, whose complement contains a permutation complement. Thus every nonzero field error is detected at least t times. After t−1 erasures the measurement rows span all four coordinates modulo every prime. Their integer row lattice is therefore Z⁴, and integer combinations of the surviving measurements recover the four entries over any additive group. The same row-lattice argument distinguishes two explanations of f wrong measurements when t=2f+1.

## Counting and integrality

Each of the nine rectangle inequalities counts each probe position four times in total. If q is the list length, then 4q≥9t. Let s_ij≥0 be the slack of the rectangle excluding row i and column j. The nine slack entries sum to 4q−9t. Recovering x from its rectangles gives

    x_ij = q−2t + s_ij − (sum_j s_ij + sum_i s_ij)/2,

where the two sums on the right are the row-i and column-j slack totals. Thus all row and column slack totals must have the same parity. When t≡3 mod 4 at q=ceil(9t/4), the total slack is one. An odd slack total would require three odd row totals, impossible. This raises the lower bound by one in that residue. At t=1 four probes are required by the four-dimensional binary output space.

## Witnesses

Write t=4u+r and start with u copies of every one of the nine Boolean probes. Add these multiplicity patterns:

- r=0: add none.
- r=1, u≥1: add a permutation matrix. A rectangle has at least one added probe, and the original 6u surviving probes on any permutation complement already suffice.
- r=2: add the upper-left position and all four positions of the lower-right 2×2 block. Every rectangle and every permutation complement gets at least two added probes.
- r=3: add all but one of the nine positions. Every rectangle gets at least three, and every permutation complement gets at least five.
- t=1: use the four individual entry probes.

The lower and upper counts coincide in all residues. The argument is for fixed measurement lists without side information from the evaluated matrix product; it is not a rank bound or a lower bound for adaptive FMM correction.

## General output sizes

For an m×p output, there are (2^m−1)(2^p−1) Boolean rank-one directions. Each rank-one probe sees exactly 2^(m+p−2) different rank-one binary errors. Double-counting these errors gives a lower bound of t(2^m−1)(2^p−1)/2^(m+p−2) probes. The full Boolean set makes every nonzero field error visible at least 2^(m+p−2) times: at least half the Boolean left vectors have a nonzero contraction, and for each at least half the Boolean right vectors see it. Repeating the full set attains the count whenever t is a multiple of 2^(m+p−2). The field-independent lattice argument then gives exact robustness over every ring.

Run python3 -B probe_grid.py to reproduce the 2×2 witnesses and small-field controls.
