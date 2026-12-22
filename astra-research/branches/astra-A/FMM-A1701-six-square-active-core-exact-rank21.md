# A1701 — Exact rank 21 of the frozen six-square active core

**Result.** The active 21-product tensor in the specific exact 153-product six-square multiplication formula of A1454/A1457 has ordinary tensor rank exactly **21** over the algebraic closure of Q, and thus over every characteristic-zero field. It is the physical 13×13×13 tensor below, not the whole multiplication tensor. In particular no 152-product algorithm obtained by replacing only this active sum and leaving the other 132 products unchanged is possible. This is neither a lower bound of 153 for the full tensor nor a border-rank bound.

## Physical tensor and reduction

The inner tensor C is the precise rational 9×9×9 tensor of A1432/A1457 in the independent coordinates of `fmm_a1527_exact_completion_coordinates.py` (omit its (9,9,9) unit, which is not part of C). It is concise, with exact rank 14. In each mode adjoin four independent exterior vectors p,q,r,s to the inner nine-space. Let L denote A1455's distinguished nonzero inner vector in each mode, put R=p+s and v=s−r, and read products in cyclic A,B,C mode order. Then the physical active sum is
```
T = C + cyc(p_A q_B r_C) − cyc(R_A v_B L_C) + s_A s_B s_C.
```
A1454 and A1463 check this equality for the actual active subtotal. A1457 has a full 153-term physical witness. The displayed sum itself gives width 21. The reference to a frozen subtotal is purely about this specified formula.

A rank-one slice under a contraction f can be reserved without assuming it already appears in a formula: if its paired dyad is D and f(A_j)≠0, replace the j-th paired dyad by D, replace the j-th free factor by A_j/f(A_j), and subtract the appropriate multiple of that free factor from the remaining free factors. A1463 checks the three q-dual slices with paired factors (p,r), then after dropping q,r the three R-dual slices with paired factors (s,L) and a minus sign. Within each set, every later contraction kills the prescribed legs of earlier reserved terms, so the three reservations are simultaneous. On dropping q,r the first three reserved products vanish. After reserving the second three, subtract their free-leg factors from the indicated R vectors with sign as appropriate. The difference is killed by the corresponding R-dual by normalization. Thus the remainder belongs to the three inner+s spaces, in the coordinates (R,s,inner). If rank(T)≤20 it would have a completion of width≤14 of the form
```
U = C + s_A s_B s_C + w_A s_B L_C + L_A w_B s_C + s_A L_B w_C,
```
where each w is arbitrary in its inner+s space. This conclusion retains the actual free-leg corrections and imposes no inner-only or generic-ratio assumption. Projecting each s out gives a minimal width-14 formula for C.

## Consequences of a hypothetical width-14 completion

Write its lifted factors as X_i+α_i s_A, Y_i+β_i s_B, Z_i+γ_i s_C and put I_A=supp α, with cyclic notation. All X_i,Y_i,Z_i are nonzero by R(C)=14, and Σα_iβ_iγ_i=1. The bank (Y_i mod L_B)⊗Z_i has dimension at least 13, since it is a bank of paired factors for C/L_B, which has rank 13 (A1543); otherwise a basis of its paired columns would give a lower-width formula. It annihilates α, so its kernel is exactly the line of α. The same holds cyclically. If any Y_i lies on L_B, α is supported solely at this i. A singleton exterior slice must contribute the entire rank-one slice; in
```
M_A = s_B ⊗ (s_C+δ_A L_C) + L_B ⊗ w_C,     δ_A = (w_A)_s,
```
this forces both paired inner factors onto their L lines (and both paired exterior components are nonzero). Iterate around the cycle; the corresponding inner product in C is a nonzero pure L cube. A1572 excludes every nonzero pure cube shift of C of rank at most 13, over the algebraic closure. So there are no L-aligned inner atoms and no singleton supports. More generally, if any exterior slice had rank one, the same exact rebasing identity in the preceding section would exhibit a singleton, still using at most 14 terms (A1643). Thus each M_h has rank exactly 2. Finally if two supports met in just one slot, their mixed double-exterior coefficient, which is L-valued after taking the third-mode inner part, would align that slot's inner factor to L. The triple overlap is nonempty because Σαβγ=1. Hence every pair overlaps in at least two slots.

Fix a circuit I_A of size k. Let p and q be the dimensions of its lifted B and C factor spans, respectively. Using a diagonal invertible weight α on its support, Sylvester's matrix inequality gives p+q≤k+2. The leading B span contains s_B and L_B as M_A has rank 2. Since no inner atom is on L_B, p≥3; q≥2. The trailing lifted C span contains s_C+δ_A L_C. The k leading inner factors therefore fit in a (p−1)-space containing L_B. The k trailing inner factors fit in a q-space containing L_C: if δ_A≠0 their image span already contains L_C, while if δ_A=0 their span drops dimension after forgetting s_C and allows L_C to be adjoined. Quotient C by either physical subspace in that one mode. At least these same k atoms die. Thus **each such quotient admits a formula of width ≤14−k**. This charging argument does not add ranks or sum overlapping bounds.

## Universal quotient ladder

For every mode and every s-dimensional subspace W containing its L, the rank of C/W is bounded below as follows. The variable s in this table is the quotient-space dimension, not the exterior vector.

| dim W | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| lower bound | 13 | 11 | 10 | 8 | 6 | 4 | 2 |
| proof | A1543 | A1676 | A1692 | A1694/95/97 + A1700 | A1698/99 + A1700 | A1698 + A1700 | held-mode conciseness |

A1676 and A1692 each include independently re-derived rational data and exact verification; their exceptional commutator-transport arguments are ordinary-rank arguments. For clarity the higher levels are fully described here. After the L quotient, use the rational normalization and triangular flag of A1540 in each of the three rotations. Diagonal-character rays are vectors in the remaining eight-dimensional held space, whose dual gives the slice parameters. For ̄W=W/L write r=dim ̄W. Delete in both paired modes the vertices whose diagonal characters are in ̄W. In the retained chart, a generic reference is invertible: all retained diagonal linear forms are nonzero, and finite intersections of nonempty Zariski opens over an algebraically closed characteristic-zero field are nonempty. This provides a single matrix slice rank equal to the retained order. In the one-below-threshold case, all commutators would have to vanish if the candidate tensor rank were below threshold (Strassen's order-n inequality rank commutator ≤2(rank tensor−n)).

For a cover edge in the induced triangular support, its commutator entry is an alternating product of two independent forms whenever the restrictions of the two diagonal characters and the edge functional are independent; direct normalization is detailed in A1676. If two/ four dependent-character rays have already been forced into ̄W, the relevant cases below have only one free ray in the quotient by their span. For a projected edge space of dimension three, that ray must lie in the projected edge space to make the entry vanish; if dimension drops, that edge poses no further condition. A1700 computes induced covers and independently intersects *all* these exact subspaces. No approximation, fitted curve, or empirical classification of projective points is used.

* r=3, threshold 8. At most one killed diagonal character leaves a principal slice of rank≥8. Three killed characters span three dimensions by direct census, leaving only 81 finite character spans per rotation. Exactly two killed characters leave order seven and therefore require commuting slices for a putative width≤7. Intersect the projected cover-edge spaces as above: the only positive-dimensional survivor per rotation is one projective line; all isolated survivors are included in the certified finite catalogues.
* r=4, threshold 6. At most three killed characters suffice by slice rank. A tuple of four independent characters fixes a finite candidate. Otherwise the only rank-three four-character span (per rotation, checked exactly) contains precisely its four rays. If some additional character is killed it produces a rank-four tuple, already covered. Exactly those four killed leave order five and require commuting slices for width≤5. The same intersection leaves one projective line per rotation. There are also 110 finite candidates per rotation.
* r=5, threshold 4. At most five killed characters suffice by slice rank. Every six distinct characters have rank at least five, so any six killed contain enough independent characters to fix ̄W, and only 10 such candidates occur in each rotation. All have a paired flattening of rank at least four.

A1700 independently checks all 613 finite catalogue entries (including samples in addition to the required isolated candidates), 592 by paired flattening and 21 by a direct bound using the exact projection/commutator charts. It also recovers the six projective-line families from the edge intersections, verifies the full span and parametrization in actual coordinates, and independently certifies every possible exceptional endpoint. Its 52 flattening-minor polynomials are verified by exact degree-bounded interpolation, and their characteristic-zero gcds list all finite exceptions. Infinity is handled separately, eight endpoints in all; where its flattening is not sufficient it has a certified commutator witness. At level seven the 2D surviving held flattening stays full rank since C is concise. The universal bounds do not assert all levels are sharp.

## Termination of the rank-20 branch

Start with k≥4, p≥3, q≥2. The dimension-two bound (11) forces p≥4 and q≥3: if p=3 or q=2 the charged quotient would have width≤10. Then k≥5 by p+q≤k+2. The rest is the exact same monotone implication, always for the same circuit in the same actual formula:
```
at k≥5,  quotient dimension 3 bound 10  -> p≥5,q≥4 -> k≥7;
at k≥7,  quotient dimension 4 bound  8  -> p≥6,q≥5 -> k≥9;
at k≥9,  quotient dimension 5 bound  6  -> p≥7,q≥6 -> k≥11;
at k≥11, quotient dimension 6 bound  4  -> p≥8,q≥7 -> k≥13;
at k≥13, quotient dimension 7 bound  2  -> p≥9,q≥8 -> k≥15.
```
But there are only 14 slots. Thus every circuit has k=3 and profile (p,q)=(3,2). Two circuits cannot have the same support, since their common paired mode would have both rank 3 and rank 2. As every pair intersects in at least two slots, each intersection is exactly two and all three share a slot. Their union has either four slots (one triple and three pair-only slots), or five (two triple and three private slots).

For four slots, A1637's triangle argument bounds the inner marginal dimensions by (2,2,3) up to permutation, so these four inner atoms can be replaced by at most three over the algebraic closure. In that argument a shared pair gives a mixed nonzero s+δL; the pair is independent in the lifted trailing span, and either collapses to a one-dimensional inner span (δ=0) or stays independent (δ≠0), because L-aligned atoms are forbidden. An inner marginal greater than two requires a cyclic 1→0 transition of the three δ indicators by the rank-one inner-slice Sylvester inequality. There is at most one such transition. A 2×2 plane of matrix slices lies in the span of three rank-one matrices over the algebraic closure, by its section of the determinant quadric.

For five slots, A1640 gives the exact 3×3×3 formal model and determinant; the coefficients a,b,c in that dossier are all nonzero here. Indeed, e.g. a=0 states w_C=δ_C(s_C+δ_A L_C) by the two common weighted means, making M_A rank one; rotate. Reserve the formal rank-one outer slice H. The residual pencil has determinant
```
y(c−ty)(pqrt + btqy + ab(λ+μy)),        t=τσ≠0.
```
Its adjustable last factor gives three distinct projective roots, so the pencil diagonalizes after invertible normalization over the algebraic closure and has rank at most three. Hence the five inner atoms can be replaced by at most four, even when the formal independent levels specialize to dependent ones. Either union profile contradicts R(C)=14. The necessary width-14 completion is impossible. The 21-term upper bound is attained.

## Local reproduction and limitations

Run from this directory using the project's Python environment, working on copies of the output locations if outputs already exist:
```
../../../.local/env/bin/python -Bu fmm_a1463_two_round_clean_pin_bound_twenty.py
../../../.local/env/bin/python -Bu fmm_a1543_independent_rank13_flag_replay.py
../../../.local/env/bin/python -Bu fmm_a1572_pure_cube_absolute_replay.py
../../../.local/env/bin/python -Bu fmm_a1676_independent_same_axis_no_rank10_replay.py
../../../.local/env/bin/python -Bu fmm_a1692_independent_no_same_axis_rank9.py
../../../.local/env/bin/python -Bu fmm_a1700_independent_higher_quotient_ladder_replay.py
```
A1700 output SHA-256 `43645e0e25888a573e5b48366b84241b965c26592557fe777510eed60fa570b3`; its assertions run to completion. The A1692 dossier records the prior replay and exact-data hashes. No modular lift, approximate rank, generic feasibility, or inaccessible external certificate is presumed. To advance the original construction goal one must leave this frozen family, for example by changing several of the 132 external products while checking the global identity.
