# The D1046 integral 336 witness is frozen even under ≤8-term exact refactors

For any finite path starting at the specified D1046 8³/336 witness in
characteristic zero (or the same mod-251 fixture) and replacing any packet
of up to eight products by no more, no step mixes its 48 native MM₂ leaf
subtotals. The product count stays 336. This extends D1104 ≤7, not a rank
lower for other starting points, larger refactors, or temporary insertions.

## A leaf contributing at least five terms

The large subtotal inside one leaf is rank-minimal. Apply the D1104 strong
block-splitting lemma to the remaining at most three terms. There are at
most four distinct leaves total, so at least two modes are globally direct
between leaves. In those two modes the appended factors can be chosen
independent in the exterior of the large leaf, and in the remaining mode
each individual A factor lies outside the large leaf by pairwise
disjointness. For completeness:

* If all three small atoms come from one other leaf, their mode ranks are
  a permutation of (2,3,3) or (3,3,3); with only two leaves, all modes are
  globally direct, and choose the two rank-three modes as the exterior
  diagonal ones. The resulting exact minimal small-leaf subtotal stays
  in that leaf, even if its own decomposition is not unique.
* If they occupy more than one other leaf, each small leaf uses at most
  two terms, independent in every mode. Thus *any* globally direct two
  modes suffice. The mixed small subtotal's specified decomposition is
  unique: all pairs are independent in all modes by pairwise directness
  and small-leaf pair independence, and the total three factors have at
  least (2,3,3) across the three modes. Lovitz–Petrov applies. This also
  includes mixed small subtotals with one or two terms. The entire
  seven-term leaf itself can change to another rank-seven isotope.

## No leaf contributes more than four terms

Every proper subpacket satisfies the D1100/D1104 span tests. At eight
products, the sum target is ≥18. With at most four leaves, two globally
direct modes and any two disjoint leaves in the other suffice for each
Strassen rank profile (table in JSON).

At five leaves, the three size-eight profiles are (4,1,1,1,1),
(3,2,1,1,1), and (2,2,2,1,1). When at least two modes are globally
direct their rank sums are at least 7+7+4, 7+7+4, and 8+8+4. At six leaves
with two globally direct modes, the profiles are (3,1,1,1,1,1) and
(2,2,1,1,1,1). In the triple case the two full modes contribute at
least 7+8, not 7+7, because at most one mode is rank two for a triple;
a weak mode contributes at least 2+1. In the two-pair case use 8+8+4.

D1106 handles the other five/six-leaf cases exactly by independently
maximizing the rank lower in each mode over direct subcohorts, using the
appropriate one-to-four-term Strassen rank profile as leaf weights.
The seven-leaf case has one double: any direct six-subcohort gives at
least six in its mode; when not enough, test all possible double-leaf
choices with the full proper-subcohort bounds. All 515,403,504 slots
(counting the seven possible doubled labels per seven-leaf set) pass.

For eight distinct leaves, 377,346,486 of 377,348,994 choices have some
certified direct six-subcohort in every mode. The **remaining 2,508**
always have exactly two modes with known direct six-subsets; replay
D1107 explicitly certifies direct 7/8-subcohorts there, and uses an
explicit direct 3/4/5-subcohort found in D1061 for the last mode. The
sums are 19 (192 choices), 20 (36), or 21 (2,280). All fallback mixed
eight cases therefore pass with slack. No assertion that a modulo-251
failure is a characteristic-zero failure is used.

Thus every mixed eight-packet with at most four terms per old leaf
is literally unique by Lovitz–Petrov and all its subpacket tests.
Together with the block-splitting case and de Groote classification
after any within-leaf rank-seven move, this proves the invariant.

```
clang++ -O3 -std=c++20 scout_D1106_DPS48_eight_packet_census.cpp -o scout_D1106_DPS48_eight_packet_census.run
./scout_D1106_DPS48_eight_packet_census.run D1061-macro6.out D1104-strassen-small-types.txt >D1106-eight-packet.out
OPENBLAS_NUM_THREADS=1 SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_D1107_DPS48_eight_packet_exceptions.py
```

All 2,508 individual subcohort witnesses, pin
`19699f506186c8cb6bb9394a413b2013c64e020f3a31e5d677036ff346c9354b`.
General background: [Lovitz–Petrov](https://doi.org/10.1017/fms.2023.20).
