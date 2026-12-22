# Exact negative controls for compression of the ternary Pan bulk

These are scope restrictions, not a global lower bound for matrix
multiplication or for the whole Pan tensor. In particular a candidate
recabling may change the pair spans and involve all coarse labels.

## Arbitrary shared-edge counterterms do not turn one triangle into 15 slots

The unsplit 16-term macro triangle is a concise 14×14×14 tensor.
Project its factor spaces onto 12 independent coordinates supported
away from a chosen edge in each leg, and complete by two further
coordinates. An arbitrary tensor supported on that single edge maps
only to the final two coordinates in each leg. No assumption of
signed coefficient bounds is needed. In the p=2 Koszul flattening
delete every row with an output coefficient in the two edge
directions **and** at least one of the two edge exterior indices.
Every remaining row is unchanged by the arbitrary correction. The
resulting immutable rows alone still have rank 1,206 over F_101,
strictly greater than 15×78 (each simple contribution ≤78). Therefore
the isolated triangle's geometric border rank remains at least 16
after adding any shared-edge-supported correction. This is a
computable certificate, not an extrapolation from random repairs.
Run 'python3 shared_edge_koszul.py'. It also reports p=3 and p=4.

## Uniform native pairspan rigidity across any set of triangles

Let the matched raw two-mode dyads be x_i⊗y_i. For any one of the
three pairs of modes, all cross-wedge columns

    (x_i∧x_j) ⊗ (y_i∧y_j), i<j,

are independent in the ambient macro-cell basis, for every set of
distinct triangles. The support of a column is contained in the
union of the two defining triples, of size 3–6. For each q=3,…,6,
include all columns whose union is exactly the q-label set and keep
only coordinate rows whose four directed edges jointly use exactly
that set. These exact submatrices have full column rank modulo 101,
respectively 120, 1536, 3840, 2560, in **all three** two-mode pairs.
Independence of the whole supply follows by descending on the size of
the support union: a row with support exactly U cannot receive a
column whose union is smaller than |U|, nor from a different union
of the same size. This is valid for any subset of triples and either
weight sign on each triangle. Run
'python3 uniform_pair_wedge_atlas.py' (standard library).

The coefficient of a 2×2 minor of Σ_i c_i x_i⊗y_i is exactly the
same component of Σ_(i<j) c_i c_j (x_i∧x_j)⊗(y_i∧y_j), including
in characteristic 2 by direct expansion (the proved rank claims
are over characteristic 0 and 101). Hence every rank-one line in
the native pairspan is a native dyad, and the dyads themselves are
independent (apply the same argument to a hypothetical relation).
All native opposite-leg factors are nonzero. Any decomposition
with all its dyads in this fixed pairspan requires at least the
original number of products, with no locality assumption on the
third factors.

This statement transfers to the physical ternary Pan charts on
any proper subset of the d macro labels: the E/P coordinate maps
are separately injective on the corresponding raw cell spaces
because the sole row/column dependency has full macro support.
For the full set of d labels the projection has nontrivial kernel
and this argument must not be used. Likewise the above certificate
is on the unsplit native bulk (not the whole correction bank).
The finite p=1,2,3 lower scouts on two triangles sharing an edge
give only 28 against the 32 upper, so general re-factorization
outside the native pairspan remains a distinct question.

The support-union atlas was also replayed directly at 2, 3, 5 and 7,
with the same full ranks in all 12 cells per prime
('uniform-pair-wedge-multiple-primes.jsonl'). This does not claim
other residual characteristics without an integer-minor argument.

## A signed repeated-pair 7→6 route also fails in its clean dictionary

On a negative-negative macro pair whose tree row supports are
disjoint, use four abstract entries x,y,p,q in each mode, with
S=x+y and D=p+q. The allowed literal ternary local factors have no
equal-sign nonzero entries together on x,p or on y,q. Sink one
pure diagonal term of each negative local fine trace, using a fine
Strassen gauge with that pure diagonal term (see 'receivers.py').
Up to the common overall sign the target packet is

    2 S^⊗3 + (D⊗S⊗S + S⊗D⊗S + S⊗S⊗D) + x^⊗3 + y^⊗3.

The native budget is seven products. An exact linear witness with
denominator 8 has value 6 on this packet and absolute value ≤1 on
all 27,648 signed ternary atoms in the displayed four-coordinate
dictionary. If six atoms sufficed, each would need to saturate the
dual. The checker enumerates their exact 160 slots. An integer
meet-in-the-middle exhausts all 695,520 multisets of three slots
(683,040 distinct sums), matching 603,033 range-compatible opposite
halves with no hit. Thus this exact packet needs seven products
within that dictionary. Reproduce through
'python3 replay_edge_pair_dual.py | ./edge-pair-mitm.run' after
compiling 'edge_pair_mitm.cpp'. No status reported by an optimizer
is used in the proof. The corresponding positive-sign packet
(−x^⊗3−y^⊗3) has a dual lower 11/2, but the six-product bounded
search timed out and is not excluded.
