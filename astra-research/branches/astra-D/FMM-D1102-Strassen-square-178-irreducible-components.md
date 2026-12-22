# The ordinary Strassen square lies on at least 178 ordered components

Over characteristic zero, the exact rank-49 Brent variety of 4×4 matrix
multiplication, with its 49 factor triples **ordered**, has at least 178
distinct irreducible components through the standard Strassen square. The
dimensions of the identified components are
`197×2, 170×14, 167×18, 156×108, 155×36`. Dimensions distinguish at least
five types even if finite term relabelings are quotiented out. The count 178
is for the ordered space; it is not the number of types modulo relabeling,
a full classification, an exponent result, or an exact-rank lower bound
for 4×4 matrix multiplication.

## Two exact checkerboards

Identify each slot with (i,j) in {0,…,6}², where 0 is the identity Strassen
term. Allow a conditional inner Strassen basis in row i and a conditional outer
one in column j, where at every intersection at least one conditional action
fixes that complete atom. The ordered triples on any fixed atom can be made
literally unchanged by stripping the reciprocal factor scalars. Then the
supports of the two kinds of modifications are disjoint, and the total tensor
is exact: change all inner row subtotals first and all outer column subtotals
second, or sum the independent zero deltas of each modified cohort. Add the
global physical GL4³ gauge and the 98 arbitrary reciprocal scales.

* **155:** inner rows 0,1 fix inner markers 0,1 respectively; outer columns
  0,1 fix outer markers 1,0 respectively. A marker 0 permits global GL₂
  conjugation in that digit; any single rank-one marker permits its three
  split one-dimensional projector stabilizers.
* **156:** inner rows 1 and 3 both fix inner label 1; row 0 fixes inner label 0.
  Outer column 0 fixes both outer labels 1,3; outer column 1 fixes label 0.
  The pair 1,3 has complementary cyclic projectors at one vertex. There the
  gauge h along one projector's complement fixes both complete products.
  The two opposite leg scales on the complementary product are h and 1/h.

The irreducible rational parameter domains contain the base. D1098 certifies
parameter differential rank 155 and full Brent rank 2,197. D1102 certifies
ranks 156 and 2,196 by pinned modular determinants at a rational point
regular at 1009; every one of the 4,096 Brent coefficients is also checked
over Q at both sample points, not just modulo 1009. As in D1080, the
parameter differential bounds dimension below, and the full tangent bounds
the containing component's local dimension above by the same number
(2,352 minus the corresponding full Jacobian rank). This proves the
closures are genuine irreducible components, not merely smaller gauge
subfamilies of a larger component.

## Closed low-span signatures and transport

A row or column is called low when in all three modes the span of its seven
factor matrices has dimension at most five. These are determinantal
conditions: closed and unchanged by the arbitrary global physical and
reciprocal gauges. In row i, all slots whose outer gauge fixes i have one
common outer ray; their factors live in a space of dimension ≤4. Every
exceptional slot adds at most one. The column version uses the common inner
ray. These bounds hold at every point of the corresponding family and hence
on its closure.

In the 155 sample the exact low row and column sets are both {0,1}.
Those indicated low constraints are universal by the one-exception bound.
In the 156 sample the exact low rows are {0,1,3}, and the exact low columns
are {1}; again those constraints are universal (one exception). All its
rows have universal per-mode span at most six (only two active columns).
Some sample column has one mode span seven. Where the modular sample ranks
are used to show a strict inequality, a nonzero minor modulo 1009 suffices
for the rational lift. Claims of a low rank require the proven universal
upper rather than an observed modular rank.

For each of the two separate Strassen digits, use a physical common
GL₂ conjugation sending each of its seven complete atoms exactly to another,
then restore the term ordering by the inverse product relabeling. These are
automorphisms of the full 49-term Brent solution variety which fix its base,
not variable changes confined to a checkerboard family. The finite replay
verifies the six projective conjugation permutations on all three factors,
and the simultaneous cyclic leg permutation on the **whole** tensor. We
do not assert an independent leg permutation on just one Kronecker digit.
A finite trace-safe reciprocal scale correction restores the ordered base
as a factor tuple, since each permuted base atom is literally equal and not
just proportional. Closed span signatures follow their transported labels.

* The 155 family yields 36 distinct low-(row,col) pairs (six choices each
  of the nonidentity row and column marker).
* The 156 family yields 54 distinct signatures: nine row triples and six
  possible low columns. A digit swap yields 54 more, disjoint from the first
  set because every first-orientation row has span at most six and each
  swapped sample has a row of span seven. Digit swap is induced by the
  4×4 commutation matrix at each physical vertex and relabeling (i,j)↔(j,i).

Each opposing sample violates at least one universal low condition of
another closure whenever same-sized signatures differ. The dimensions
155 and 156 are distinct from each other and from all 34 components of
D1080–D1084. This proves the total. The same ordered-slot composed
characteristic-polynomial argument applies to every new component: all
its original nonzero complete products remain nonzero at every finite
point on these closures. We do not exclude an arc leaving their union.

Replay: `OPENBLAS_NUM_THREADS=1 SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_D1102_Strassen_square_178_components.py`.
Exact result SHA256
`eaa7093a928b36b3790bd21a379cadf656174ab0b8b6f361d80cbb3e71bfeee1`.
The symmetry itself is known: [Burichenko, arXiv:1408.6273](https://arxiv.org/abs/1408.6273).
The new count concerns disjoint certified families of the full ambient
Brent variety; inequivalent algorithms or a large Jacobian kernel alone
would not establish it.
