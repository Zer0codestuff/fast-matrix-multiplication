# Reciprocal logical potentials in the odd E35 stencil

This work is about a null direction of the **construction**, not
an unrestricted rank result. Keep the upstream rational weighted
view and write w_D=2−d, w_i=1 otherwise. For linear forms P_i,Q_i
with weighted common sum Σw_i(P_i−Q_i)=0, consider the perturbation

    δY(i,j) = (P_i−P_j, Q_j−P_i, P_j−Q_i, Q_i−Q_j).

A common constant added to P and Q cancels. The independent
unrestricted gamma variable of E35 is not part of this count.
Use two spanning classes: P_i=Q_i (common potential) modulo a
constant, and P=0, Q=s with Σw_i s_i=0 (differential potential).
The first has d free values; the second has d free values.
The ordinary differential generator s_h=d−2, s_D=1 and other
s_i=0 clears the only potential denominator.

## Exact finite one-mode formulation

A complete modular contraction row-isolation on C of the
one-defect chart gives nullity upper 2d+1 (including gamma) for
full logical Y perturbations at d5,d6. The 2d+1 directions above
are subsequently verified by expanding every raw derivative
coefficient **over Q** at d5,d6,d8. With A's deficient adapted
row fixed, r=2d+1 independent linear choices are thus exact at
these witnesses. Applying the same perturbation in A on the
one-defect chart is **not** invariant, as the exact counterchecks
show; do not extend the claim outside the correct predecessor.
After two E35 defects the perturbation in A and C separately is
exact at d6,d8, while the exact d6 mixed coefficient check over
all 144 pairs, with a formal gamma in B, is also zero.

## Direct proof: the cubic polarization is identically zero

The sole nonzero derivative of a common potential occurs in
the column correction (differences of Y2 or Y1). The third-
derivative polarization of such a product is zero because one
of its three factors is a raw defect, independent of **all**
logical potentials. It therefore suffices to check independent
differential potentials A/B/C with P=0, Q=s.

- Ordinary cubic cycles telescope. For each oriented mixed
  triangle the factors vary as differences on its three arcs,
  once each. Fix three distinct labels. When summing all six
  orientations, the trilinear sum is the determinant of their
  three once-cyclic arc-difference vectors, up to convention sign.
  Each vector has component sum zero, so the determinant vanishes.
  In the barred variant there is at most an overall sign, which
  does not alter this cancellation. The weights on a triple
  depend only on the unordered labels, hence factor out.
- The first two boundary factors use the symmetric sum of
  Y0 or Y3 and its diagonal-neighbour term, so their perturbation
  is zero. In a repeated-vertex mixed triangle one factor has
  the difference between the two coincident labels, hence zero.
  For the boundary heptad on (i,D), the five seed derivatives
  are (s_i−s_D,s_D,−s_i,s_D−s_i,s_D−s_i).
  Its first product changes sign when the arrow reverses.
  The other six products are twice the cyclic sum of
  `−b_A a_B (b_C−a_C)`, where a=s_i and b=s_D for each mode.
  Add the reverse arrow: each monomial with two a's or two b's
  has exactly two opposite signed cyclic occurrences. The
  boundary outer weight is the same in both orientations.
- In each ordinary edge's four cyclic prototypes at least one
  derivative is zero: a half-sum-corrected slot for 0 and 3,
  and the invariant π for the other two. Vertex k0/k3 are zero
  (the two synthetic cross entries cancel and the diagonal
  half sums have zero derivative). In the center the phases
  p0,p1,p2 have zero derivative; h, q, and diagonal half sums
  do not change. Defect factors in all column corrections are
  independent of the potential, so their triple is also zero.

These cancellations prove the triple mixed derivative is zero
for all d≥4 without interpolation. The five distinct ordinary
label equality patterns have independent exact integer controls
in `B-E35-LOGICAL-POTENTIAL-TRIPLE-d5-7.json`. The first and second polarizations are certified uniformly
in the following sections.

## Uniform one-mode proof, completed

In unadapted raw coordinates A's removed adapted row means

    (d−2) X_A[D,j] = Σ_{i≠D} X_A[i,j]

for every physical column j. The adapted P matrix indeed has
row of P⁻¹ responsible for X equal to `1/(d−2)` on all other
raw rows and `−1` on D (verify by multiplication of the explicit
basis). No C fill formulas enter the derivative, since it is
linear in the perturbation and independent of the C value before
it. Thus it suffices to check the raw odd stencil with A's row
relation and independent formal gammas in the untouched modes.

The common-potential derivative affects only column-correction
factor differences. In every surviving candidate term this
places A's column-defect factor in the special shifted partner
slot. The two A defect families are zero by the row relation
(their weight on row D is `2−d`; the missing lower row at D is
identically zero). The differential generator is certified by
exact coefficient orbits as follows. Mark ordinary names 0,1
and synthetic D, take 9 ordinary template names, and use the
same constant-denominator orbit normalization as E34. All ordinary
generator names are interchangeable because the actual gamma is
an independent formal coordinate, not anchored to named entries.
The normalized coefficient identity for each orbit is polynomial
in d: the raw complete A/B factors on the E34 grid have degree≤9;
clearing the A row substitution by d−2 adds at most one. A ghost
Y coefficient is grid × (d−2), grid ×1, or zero. Its weighted
row/column sums add at most one degree; inspection of the original
edge/vertex/boundary/center formulas bounds derivative factors by
degree≤9. The only possible division factors (d−3, 4d−11 and small
constants) are already available in the numerator grid for
these derivatives. The orbit falling factorial contributes at
most three degrees. Hence the total degree bound is **31**,
with all nonconstant denominators cleared.

`verify_E35_potential_orbit_derivative.py` and the independent
GMP orbit contraction evaluate all coefficients exactly at
**32** distinct d=11,…,42. Both common-generator types have no
surviving summand after A's row projection. At each d the
ordinary differential generator checks 3,530 coefficient orbits
and 2,473,894 exact summand entries, zero residual; total
79,164,608 entries. The falling-factorial factors specialize to
zero for missing ordinary-label embeddings, so the identities
also hold for realizable rows below d=11. This proves the C
perturbation over Q for **all d≥4**, after A's E35 deficiency,
for arbitrary independent gamma choices and arbitrary subsequent
physical linear projections. Cyclic rotation gives the
corresponding conditional law for the other phases, not an
unconditionally free potential before that phase's successor
has the deficient row.

## Uniform mixed polarization and joint invariance

In the A/C mixed derivative with two erased axes, B has the same
synthetic upper-row deficiency used above for A, now on the other
shared axis. If either potential is common, its derivative can
only strike a column-correction difference. The other derivative
must strike the other Y-dependent factor, since the raw defect
factor is independent of every potential; hence that defect factor
is in B and is identically zero by the B row relation. This accounts
for eleven equality patterns containing a common derivative.

The remaining generator-pair patterns are differential/differential,
with the ordinary labels either equal or distinct. The coefficients
are again polynomial after E34 normalization: each derivative
factor has degree ≤9; B, with one denominator d−2 cleared in the
raw row projection, has degree ≤10; and the orbit factor contributes
at most three. This is the same degree-31 bound. The exact GMP
coefficient certificate `B-E35-LOGICAL-POTENTIAL-CROSS-ORBITS-d11-42.json`,
reproduced by `verify_E35_potential_cross_orbits.py 11 42 --nontrivial`,
checks both patterns at each of the 32 values d=11,…,42, with 47
coefficient orbits per pattern, 26,204 and 26,202 rational summand
entries respectively, zero residual (1,676,992 entries overall).
The 13-pattern independent finite control is the file for d11–11.
The same missing-label specialization as in the one-mode proof
applies for d=4,…,10. B's gamma is a free formal coordinate, so this
identity imposes no anchor restriction on B.

Consequently with two cut axes, A and C may carry independent
potentials over Q (4d parameters, apart from the gamma freedoms).
With all three cut axes, the corresponding single and pair checks
are rotated cyclically, and the cubic polarization already proved
above vanishes. This gives independent potentials in all three
phases (6d parameters, apart from gamma) **simultaneously**, as a
multiaffine identity. The parameters may be any linear forms of
their respective physical inputs, since the proof treats them as
formal scalars. A preliminary same-compiler unmasked d8 recentering
scan found no arithmetic improvement over the existing gamma anchor
among the six alternative choices tested; see
`B-E35-LOGICAL-POTENTIAL-RECENTER-d8-ARITHMETIC.log`. This proves
additional exact freedom, not a rank or arithmetic gain by itself.

In the completed stencil this dimension refers to the logical Y
chart. The common subspace P=Q is **not** a rank-changing freedom:
its only derivative is in the column-correction term whose product
is already zero after the required row deficiency. Modulo these
invisible changes, there are at most d differential directions per
admissible phase, plus gamma. This distinction matters for rank and
circuit searches; it does not change the simultaneous identity.
