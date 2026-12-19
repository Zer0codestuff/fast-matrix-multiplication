# Rank savings require quantitative off-target coefficient leakage

For a bilinear rule computing an m×n by n×p matrix product, write N=mnp.
Use the ordinary coordinate basis, and count r nonzero bilinear products.
If L₁,L₂,L₃ are sums of **absolute individual term coefficients** at
entries with exactly one, two, and three mismatched physical indices, then

    L₁/2 + L₂/3 ≥ N−r,                       (a)
    2L₁ + L₂ ≥ 4(N−r),                       (b)
    L₁ + 2L₂ + 3L₃ ≥ 6(N−r).                 (c)

Consequently the total off-target mass satisfies

    L₁ + L₂ + L₃ ≥ (10/3)(N−r).

This follows by adding (b) and (c) and dividing by 3. Inequality (a)
also implies L₁+L₂≥2(N−r) without using any three-mismatch cells.
More specifically, for **each** physical index separately the mass at
entries whose two copies of that index are unequal, whatever happens to
the others, is at least 2(N−r). These results have exact weighted and block
partition versions below. They do not lower matrix multiplication rank.

This is a quantitative obstruction in an independent relative
multiplication-perturbation model. It is not a lower bound for
deterministic IEEE round-to-nearest errors. The model includes an
adversary perturbing one scalar product by a factor 1+δ, |δ|≤ε,
independently of every other leaf product, even with exact encoders and
decoder. No claim is made that any chosen sign pattern of δ can arise
from actual rounding of the indicated sparse operands.

## Coordinates and why the leakage is observable in the stated model

A coefficient position has coordinates

    (A_(i,j), B_(j′,k), C_(i′,k′)).

It is a target if all three pairs (i,i′), (j,j′), (k,k′) match. Let
D(i,j,j′,k,i′,k′)=Σ_s |u_s(i,j) v_s(j′,k) w_s(i′,k′)|, with s ranging
over the r rank-one terms. Sum D over whichever off-target category
is specified. This differs from taking the absolute value **after**
summing the terms: that latter quantity is identically zero off-target.

If A and B have only the indicated unit entries, the correct selected output
is zero at every off-target position. The maximum possible absolute selected
output error in this elementary probe, under the stated leaf model, is
exactly εD: choose each leaf perturbation to align the sign of its output
effect. This makes (1) a lower bound on the aggregate elementary-probe
sensitivities. The chosen output need not be the only nonzero output
in the exact product; it is exactly zero in that coordinate. In fact,
ternary factors can yield *identically zero actual round-to-nearest error*
on these unit probes, because their encoded scalar products can all be
exact. The ratio measured here is strictly a perturbation-model sensitivity.

This quantitatively refines a classical limitation of componentwise-stable
bilinear multiplication, discussed by
[Webb Miller (1975)](https://doi.org/10.1137/0204009).
No claim is made that prior work did not obtain other quantitative bounds.

## Proof by disjoint charging in a single rank-one term

Treat the three factor vectors as nonnegative magnitudes. Their ordinary
tensor product gives the weight of each coefficient position. A target
triangle t=(i,j,k) is represented by its three edges (ij,jk,ki).
Any two of its factor coordinates determine the third, if their
shared physical index matches. In a term with any positive matched
triangle choose a largest one t₀. Write w(t) for the term mass at t.
Terms with no positive matched triangle need no anchor or charges.

- Suppose t≠t₀ differs in exactly one physical index. It differs in
  exactly two factor coordinates. Charge the two complementary crossed
  cells using just one of these changed coordinates and otherwise t₀.
  They have one mismatch, and the product of their two weights is
  w(t₀)w(t)≥w(t)². Hence their total weight after dividing by 2 is
  at least w(t). These two cells each have exactly two anchor coordinates.
  The one changed edge has exactly one changed physical endpoint,
  so it uniquely determines t within these cases.
- If t differs in two or three physical indices, it differs in all three
  factor coordinates. Charge three crossed cells, each using two
  coordinates of t and one of t₀. They are off-target because any two
  t edges would force its third, and it differs from t₀. Each has exactly
  one anchor coordinate. The two changed edges uniquely identify t, so
  these charges are disjoint among all secondary triangles and from the
  first case. Their mass sum is w(t) times the sum of the three ratios of
  corresponding anchor to secondary factor entries. The product of those
  ratios is w(t₀)/w(t)≥1. They thus have total mass at least 3w(t).
  Each has at most two mismatches, so the weighted total with weights
  1/2 for one mismatch and 1/3 for two is at least w(t).

Thus weighted leakage of a term is at least its matched mass other than
one anchor. For exact multiplication, at least N−r target positions were
never chosen as anchors, and each has summand magnitudes summing to
at least one. Summing the disjoint charges within each term proves (1).

The charging coefficient 2 for plain total leakage cannot be improved
**termwise**: take two equal matched triangles differing in a single
index, with one common factor entry and exactly the two appropriate entries
in the other factors. There is one unit of secondary matched mass and two
off-target units. This is not a claim that the universal exact-decomposition
constant is best possible.

## Stronger bound by grouping the charges

Fix the anchor and consider a group of secondary triangles with one
specific nonanchor factor edge e in mode d. Any two distinct triangles
in this group differ only in the physical index outside e. The group has
one shared single-change cell S: use e in mode d and the anchor elsewhere.
Each triangle t has a complementary double-change cell D_t: use the
anchor in mode d and the other coordinates of t. These cells may in fact
have only one changed factor coordinate in the near case. Let t* be the
highest-mass triangle of the group. The weights of S and D_t* have
product w(t₀)w(t*)≥w(t*)², so they sum to at least 2w(t*).
For every other t in the group, cross the remaining two factors between
t* and t in both ways, retaining e. The product of the two weights is
w(t*)w(t), so their sum is at least 2w(t). Each such inner cross has
exactly one mismatch, at the index outside e. Therefore billing S, all
the D_t, and the inner crosses guarantees at least twice the group's
total matched mass. Billing even all ordered inner crosses is valid.

Count reuse across groups within this term:

- Each S is unique by its nonanchor mode and edge and has two anchor
  coordinates. A D_t of a one-index variant is also an S for its other
  changed mode, but these coincidences are unique to that t, as in the
  previous proof, and have one mismatch.
- Each D_t for a higher-distance variant has exactly one anchor
  coordinate; its two other coordinates identify t and the group.
- An inner cross identifies its group from its unique mismatch, whose
  omitted physical index determines the mode of the unchanged edge e.
  Within that group the ordered input triangles are recovered from their
  two varying index values. Two distinct triangles in a group cannot
  both be one-index variants of the anchor: holding the changed edge
  fixed determines the single such variant. Thus an inner cross uses
  at most one anchor coordinate. It can coincide with a D_t but not
  with any S.

Consequently any one-mismatch cell is billed at most twice, and any
two-mismatch cell at most once. A one-index variant occurs in two
groups, so contributes at least four times its mass. Higher-distance
variants occur in three groups, contributing at least six times their
mass. Summing yields (b). If L₁=0 the same argument gives the stronger
specialization L₂≥6(N−r): any positive one-index variant would already
give a one-mismatch cell, and all remaining secondary triangles are
charged at least six times.

## Arbitrary partitions, directional weights, and approximation

Partition each of the three sets of physical indices into nonempty classes,
of possibly nonuniform sizes. A mismatch now means two copies lie in
different classes. Aggregate each factor's absolute entries by its two
class labels. Exact multiplication of their magnitudes gives precisely
the unsigned term mass across each coarse coefficient position. The previous
triangle proof applies on those three sets of class labels verbatim.
It bounds the total nonanchor coarse matched mass by L₁/2+L₂/3, and
the grouped proof bounds it by (2L₁+L₂)/4 as well.

It also permits different weights q_S for the six nonempty subsets S of
physical mismatches of size one or two. Sufficient conditions are

    2q_a ≥ 1  for each single direction a,
    27q_a q_b q_ab ≥ 1  for each pair a,b,
    27q_ij q_jk q_ki ≥ 1.

For a one-index variant the two crossed cells both mismatch that index.
For a two-index variant their three mismatch patterns are {a}, {b},
and {a,b}; for a three-index variant they are {i,j}, {j,k}, and {k,i}.
Use the weighted AM–GM inequality with the indicated products. If a
physical axis has only one class, its impossible variants impose no
conditions. No weight on a three-mismatch coefficient is necessary.

For a coarse compatible block B, let its physical sizes be (a,b,c),
and let r_B be the number of terms anchored to that block. Restrict factors
to it. The terms anchored there make an approximate tensor S_B of rank
at most r_B. Its residual from the exact restricted tensor T_B obeys

    ||T_B − S_B||₁ ≥
        max(0, c(ab−r_B), a(bc−r_B), b(ca−r_B)),               (2)

where ||·||₁ denotes the sum of entry magnitudes. Proof for the first
expression: flatten T_B along its dimension ab. Its rows have disjoint
supports of size c, so T_B T_Bᵀ=cI; each column contains at most one unit.
Let P be the orthogonal projection onto the complement of the column
space of the flattening of S_B. Then

    tr[P(T_B−S_B)T_Bᵀ] = c tr P ≥ c(ab−r_B).

Every entry of T_BᵀP has magnitude ≤1, as entries of an orthogonal
projection do and each T_B column selects at most one row. The displayed
trace is therefore bounded above by the entrywise ℓ₁ norm of the
residual. Repeat for the other two flattenings. This proof works with
complex numbers as well by using conjugate transpose.

In an exact decomposition, the nonanchor coarse matched term mass bounds
||T_B−S_B||₁ from above, by the triangle inequality. Combining with
the disjoint charges proves that the weighted off-target mass across
coarse boxes is at least the sum of the floors in (2). Since Σ_B r_B≤r,
one can minimize the sum of these convex piecewise-linear floors over
integer assignments to obtain a lower bound independent of the witness.
For uniform class sizes (a,b,c), choose the largest flattening in (2)
to get the particularly simple consequence

    L₁/2+L₂/3 ≥ N − min(a,b,c) r,
    2L₁+L₂ ≥ 4 [N − min(a,b,c) r].                              (3)

If using only a partition of the shared inner index into classes of size b,
the only possible mismatch is along that index: the left side in the
first inequality of (3) is exactly half the mass crossing classes.
For singleton classes on just that axis, (3) gives its independent
2(N−r) lower bound. Cyclically repeat for the two outer indices. Summing
these three singleton-axis bounds counts the mass at an entry once per
mismatched index, and proves (c). In particular every fast algorithm leaks
somewhere across each of the three ways to compare the repeated index.
For equal block size b on all three axes, the same combination gives
aggregate **coarse** leakage of at least (10/3)max(0,N−b r).
For unequal uniform sizes, an immediate bound is

    L₁+L₂+L₃ ≥ (4/3) max(0,N−min(a,b,c)r)
                 +(2/3) Σ_{d in {a,b,c}} max(0,N−d r),

where the sum includes the three sizes with multiplicity.

For an approximate decomposition `tilde T`, add the sum of the
entrywise approximation error on the coarse *matched* blocks to the
left side of the theorem. Proof: apply the triangle inequality once more
to T_B−S_B=(T_B−tilde T_B)+(tilde T_B−S_B). Thus along a convergent
low-border-rank degeneration, if a product count forces a positive
bound, the absolute off-target term mass cannot tend to zero.
This observation does not rule out such degenerations.

## How many output entries must be susceptible?

Call an output clean if no off-target term coefficient reaches it.
Every nonzero term contributing to a clean output must have precisely
one A coordinate and one B coordinate, both forming a matched monomial
for this output: a Cartesian product of the two factor supports of size
greater than one would contain a mismatch. Such a term cannot feed any
other clean output, because its A and B coordinates identify a unique
output. Each clean output needs at least n leaves, one for each inner
coordinate. Thus at least

    mp − floor(r/n)

of the output entries are not clean. For 7×7×9 with r=313 this guarantees
at least 19 contaminated outputs, irrespective of how ranks are distributed.

## Reference comparisons and replay

| Kernel | Products | L₁ | L₂ | L₃ | Largest off-target elementary response / ε |
|---|---:|---:|---:|---:|---:|
| Standard Strassen | 7 | 12 | 12 | 0 | 2 |
| Original published Wells 7×7×9 | 313 | 420784/9 | 2331574/9 | 4301806/9 | 2534/9 |
| Local A255 ternary 7×7×9 | 313 | 5498 | 19818 | 19088 | 14 |
| Ternary 314 comparator | 314 | 7026 | 28250 | 33830 | 16 |
| Ternary 313 factors used by the 63-state controller | 313 | 5150 | 17812 | 16272 | 12 |

These are exact values for the fixed factors at a single node. The
phase-controller ternary factors have a largest elementary spurious error
over 23.46 times smaller than the original published Wells factors in this
particular independent perturbation model. This is not a comparison of all
coordinate changes, measured IEEE accuracy, or a full multi-level bound.
The previous local research audited the 313 Wells summands against the
[original pinned public decomposition](https://github.com/paradigma-inc/matmul/blob/64a363965b91d48f08ff06a4f8d22a6feb3768c1/7x7x9_m313_Q.json).
The phase controller's coordinate permutations merely relabel these
one-node probes.

    python3 -B replay.py --verify
    python3 -B coarse.py --verify

The first audit verifies every aggregate tensor coefficient, reconstructs
every charged off-target cell, checks disjointness and computes the exact
maxima and leak weights. The second independently aggregates coefficient
magnitudes at coarse blocks, forms each small signed residual from the
assigned products and checks (2) as well as the new partition inequalities.
No external packages, numerical solver or network access are required.
