# Simultaneous all-short E35 star masks over Q

Work in the native cyclic trace on three axes of size 2d. The source
uses all three E35 defect completions with star 0 and gamma anchor
(2,3). Relative to the standard odd rank formula Rodd(2d+1), the
three physical row deletions remove all 6d(d+1) column-correction
products. The additional completion tags consist, per phase, of
2(d−1) outgoing edges of 0, two vertex-0 slots, and one boundary-0
slot. The cyclic rotations occupy distinct slots; the six raw
edge(2,3) gamma zeros are already absent in Rodd. This gives the
source upper bound

    R3(d) = Rodd(2d+1) − 6d(d+1) − 6d − 3.

The F66 two-defect short-A theorem already proves the exact support
of two outgoing edge slots and two vertex slots per star. The third
physical deletion acts on the axis not incident to this short A
factor, so that component – including its prior column completion –
is unchanged. By cyclic symmetry use the same support theorem in
all three modes. For each phase p, choose star labels
S_p⊆{3,…,d−2} and short column labels W_p⊆{0,…,d−2} containing S_p.
For h∈S_p the edge tags `(h,j),slot 0/3` for j∈W_p\{h} have support

    (e_d − e_(d+h)) ⊗ span(e_(d+h), e_(d+j)),

and vertex slots 1/3 use the single column direction e_(d+h).
In phase p use the within-triplet slot rotation −p modulo 3.
Precisely these 2|S_p||W_p| tags are disjoint between phases and
from the source structural drops. Do not count the F66 column
corrections here: all of them have already been removed.

## Shared axes, not independent incompatible gauges

At each common axis the selected row-ray space pairs with the
previous leg's selected column space as

    (e_d − e_(d+h)) e_(d+j)^T = [j=0] − [j=h].

The pairing rank is `|S_p∩W_(p−1)| + [0∈W_(p−1) and S_p is
not a subset of W_(p−1)]`. A rectangular coordinate mask pair
with the corresponding exact dimensions can be imposed on any
prescribed slots with precisely this overlap. To construct the
basis, split the previous column space into vectors with
independent row evaluations and its kernel part, put those vectors
in the overlap and unused column slots, complete the row-evaluation
basis, then complete the remaining slots from the common kernel.
The paired opposite gauge is the inverse transpose. Thus arbitrary
adequately sized physical masks containing these rectangles admit

    R3(d) − 2 Σ_p |S_p| |W_p|

products, with the overlap condition at each shared axis. This is a
masked upper bound in this source family, not a rank lower bound.

## Exact fixtures and fair controls

- d8, 2×7 per phase and overlap (2,2,2): odd 2,240→**2,156**,
  precisely 84 deaths. The compared even source also drops a
  disjoint 28+28+28 after an independently adapted separable gauge,
  2,228→**2,144** under the same masks and exact compression. Both
  verify all 16,777,216 Brent coefficients and three exact blocks.
  Therefore this odd fixture is **not a rank win**. The simpler
  same-basis and native-basis even controls at 2,228 were too weak.
  See `16x16x16_B-E35-THREE-DEFECT-TRIPLE-STARS-df8969b91b-certificate.json`
  and the `-even-optimized-certificate.json` sibling. The even
  row-plane inventory exactly checks 8,403 planes for a 2D row space;
  its width-7 column-space selection is a scout, not a proof of
  optimality over separable gauges.
- d12, 4×11 per phase and overlap (4,4,4): odd 6,496→**6,232**,
  all 191,102,976 Brent coefficients +3 exact blocks, zero.
  A fully optimized even comparison is not yet available; do not
  treat the weaker synchronized gauge as a matched rank result.
- No gain in the bounded three-mode raw d8 potential zero search,
  nor the supplemental d8 masked one-mode zero/fusion search with
  exact full common-factor compression on both sides. These are
  only finite search outcomes, not exclusions outside the tested
  chart.

Exact projection and controlled arithmetic tools:
`E35_three_defect_triple_star_masks.py`,
`E35_even_same_masks_competitor.py`,
`E35_even_gauge_control_materialize.py`,
`E35_compile_fmmq_matched_masks.py`,
`E35_compile_triple_star_structured.py`.

The strongest structured d8 forward/adjoint tape comparison is
**odd 2,156+18,955 vs even 2,144+18,943** under identical masks
and the same class of quotient/adjoint pipeline, with independent
coefficient verification of all factors and weights. Thus the odd
chart loses on both product count and linear arithmetic in this
fixture. Summary `16x16x16_B-E35-THREE-DEFECT-TRIPLE-STARS-df8969b91b-structured-matched-tapes.json`.
For d12 the independently rebased even comparison is now also
physical: **6,212** vs **6,232**, both have all 191,102,976 exact
Brent and three blocks. Neither fixture wins for odd.
