# E51 final A/C exchange retains two strong independently projectable bands

In the final E51 chart, shape (2d−k,2d+1,2d+1), the selected rows
K have size k, contain 3, and avoid coordinates 0,1,2,L=d−1.
Let h∈K be the target of the final synthetic-column completion.
Notation X=2d is the odd defect coordinate in the two long axes.
The chart has the previously proved rank upper bound r51(d,k).

## Native B cohort

Slots 2 and 5 of column(i,j) contain B's pure row-X defect factors.
The long-axis right coefficient vectors are the same as in the
one-defect E35 template: the upper Q rows at all d+1 vertices,
the lower Q rows at all real i≠0, and a signed combination replacing
the absent lower i=0 row. These are a basis. For every i the selected
C colour identities delete k partners in each existing cohort: all
j∈K if i∉K; if i∈K, its own diagonal was absent already, so the
other k−1 selected partners plus j=0 (slot2) or j=D (slot5) vanish.
Thus every B direction has exactly d−k surviving copies, including
the synthetic ones. The full A exchange, exact A-side cubic
substitution and C-side column aggregate do not alter this
distribution of surviving B defect slots.

## Native C cohort and a weighted circuit

In the first (now short) coordinate space remove lower coordinates
of all selected h∈K. Write the remaining lower basis vectors as
ell_i. The C synthetic fill maps its removed coordinate to
−C[X,h]−C[X,L]. Therefore the projected upper directions are
a_i=e_i−e_h for ordinary i<L, a_L=−e_h, and the synthetic
direction a_D is proportional to e_h+e_L. Direction a_h=0;
the remaining d upper directions are independent, including a_D.
Up to nonzero scales the lower directions are

    b_i = a_i−ell_i                       for i<L outside K,
    b_i = a_i                             for i in K,
    b_L = a_L+Σ_(i<L,i∉K) ell_i−ell_L,
    b_D = (d−2) a_D+ell_L.

Every nonzero a_i (slot1) occurs d times, except a_1, which has
d−1 copies because the final exchange kills column(1,h),slot1.
This includes the reopened synthetic a_D. Every b_i outside K
and b_D (slot4) occurs d times. For i in K excluding h, only
the partner j=L survives in slot4; it coincides with a_i,
so these k−1 directions have multiplicity d+1. The target b_h
vanishes. This is the raw checked tag profile of the same E51
exchange, not an added independent elimination assumption.

Modulo the d-dimensional upper span, b_i for i outside K
are a basis of the remaining d−k coordinates. The only relation
among the distinct surviving projective directions, in the chosen
scales, is

    Σ_(i∉K) b_i+b_D − Σ_(i∉K) a_i − (d−2) a_D = 0.

Its coefficient on a_1 is nonzero, while the high multiplicity
directions in K are absent from this relation. Choose any w_C
of the independent directions excluding a_1, preferring the k−1
higher multiplicity ones; if the full short axis is absent in
the X row, the dependent d−1 cohort is also lost.

## Two incident masks

Apply the same shared long-axis basis construction as in
B-E35-ONE-DEFECT-DOUBLE-COHORT-BAND.md. Let B row X be absent
on w_B long-axis columns including the shared coordinate X
when w_B>0; let C row X be absent on w_C short-axis columns.
The B and C product cohorts are disjoint by their slot codes.
This yields the exact projected rank upper bound

    r51(d,k) − (d−k)w_B − d w_C − min(k−1,w_C)
              − (d−1)[w_C=2d−k].

No additional suppression is claimed if required physical entries
have not been certified absent. This statement does not assume the
unknown rank of the full E51 tensor or alter that input scheme.
The proof of structural alignments is identical to the one-defect
case; only labelled product multiplicities and the short projective
direction circuit have changed. The raw rank and basis profiles were
checked exactly for d14/k3, d16/k3 and d19/k5; those are checks of
the general construction, not interpolation used as proof.

Reproducer materialize_E51_double_cohort.py. The independent physical
mask verifier is verify_staircase_FMMQ.run. For arbitrary output bands
relabel coordinates; the shared distinguished C row must still be a
member of the missing B column set.

## Inherited C-bond can be preserved

If a pre-existing E51 C-bonded leaf already has omitted C coordinates
only in row X, the shared long-axis basis can preserve them:
G2^T e_X stays a scalar multiple of e_X. Thus projecting the old C
mask, transforming, then projecting the same new mask is identical
to transforming first and projecting (lost source coefficients
cannot leak into retained positions). The B defect cohort is still
pure on each source sampled here; select its demanded directions
exactly as above. In particular the 26×31×31/12,341 C-bonded witness
with its one inherited C coefficient hole admits another B band of
width8 and becomes **12,253**. Its 31 B directions each occur 11
times. All 624,300,196 masked coefficient equations and three
noncommuting trials pass, proof/recipe in
26x31x31_m12253_Q_B-E51-dual-cohort-B8-C0-inherited-C-certificate.json.
This instance does not assume other C-bonded maps have the same
multiplicity unless audited.

## Full Winograd slice

For d≥13, 1≤k≤4, let s=5−k, a=2d−k, b=2d−5, n=2d+1.
Use row widths (a,b), inner widths (2d,n), and column widths
(n,2d). Winograd product 6 has shape (a,n,n) and simultaneous
B/C hole widths (1,s), by the same C21 routing argument in
B-E35-ONE-DEFECT-UNIFORM-OUTER-COMPOSITES.md. Its rank saving is
(d−k)+d·s+min(k−1,s). The complete composition costs

    2 R43(d,k) + 2 r51(d,k) + r51(d,5)
      + 2 (E_even(2d)−39d−11) − ((d−k)+d·s+min(k−1,s)),

on shape (4d−k−5,4d+1,4d+1). Here R43 is the certified
single-axis clean incoming-π E43 bound on (a,2d,n).
For k=1 this simplifies to
(56d³+300d²−134d−201)/3. The symbolic uniform bound may be
tighter than the experimental rank table when that table omits
a newly priced E43 leaf; count those scopes separately.

B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json compares the new
cohort mask against previous one-/two-defect masks and other
recent measured controls in exactly 215,424 uneven cases
(2,448 target shapes, 20 strict rank gains, max 81 using
the pinned leaf cost table). This does not price the optional
inherited C-bond stack. Independent D exact raw audit on the
14,680 d16 fixture is audit_B_E51_double_cohort_exact_support_result.json.
