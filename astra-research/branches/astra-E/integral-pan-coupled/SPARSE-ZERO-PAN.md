# Zero-total sparse Pan family, strictly ternary

**Theorem.** For n=4h, h≥4, ordinary n-square matrix multiplication has
an ordered exact tensor decomposition over Z (hence over any
associative ring) with
    R(n) = n³/3 + 17 n²/4 + 80 n/3
active products and every factor coefficient in {−1,0,+1}. There is
no division or base-ring assumption hidden in the decomposition.
At n=56 this is 73,360 products, yielding the explicit recursive
exponent log_56(73360)=2.783144174139…, less than 2.784. At n=64 it
is 106,496 vs the exact 112,896 from the strict-ternary 336² baseline
(6,400 fewer). The preceding single-hyperplane ternary Pan family
has 112,532 at n=64, or 6,036 more. These are signed-coefficient
comparisons, not a best-known unrestricted rank or exponent claim.

## 1. Sparse minimal-overhead zero-total dual chart

Take d=2h+2 signed coarse labels p_0,…,p_h of weight +1, and
m_0,…,m_h of weight −1. The total weight S is zero. Put W=diag(w).
For i=1,…,h use
    u_i=e_{p_i}+e_{m_i}, v_i=e_{p_i}+e_{m_0}, q_i=e_{m_i}+e_{p_0}.
The d×2h matrix E has columns u_i,v_i. The dual P has corresponding
rows −q_i^T,u_i^T. All row/column supports in this description have
size two. Direct products give PWE=I and w^T E=0, P w=0. In particular
the zero positive row E[p_0] and zero negative column P[:,m_0]
are deliberate. Both fine blocks use this same chart.
For each of three tensor legs put X^* = E_2 X P_2 with E,P doubled.
Then the weighted trace telescopes to the ordinary trace form,
and both fine-block weighted marginals are zero.

Within this S=0 mechanism a d−2 physical coarse dimension is maximal:
the pairing W restricted to w^⊥ has radical spanned by the all-ones
vector. Thus the two-label overhead is necessary. A prior construction
used separate +1 and −1 weight-total banks and also had this overhead,
but both maps there are denser and its ternary splitting cost remains
quadratic. Here both maps are sparse in a single paired chart, and
the cubic aggregate's splitting cost is linear.

## 2. Exact weighted aggregation at S=0 and the coalescence

Use the symmetric and mixed fine Pan patterns from the older
implicit-canceling formula ([Pan 1982](https://doi.org/10.1016/0898-1221(82)90037-2),
[explicit 2025 restatement](https://arxiv.org/html/2508.01748v1)).
A self-contained coefficient proof is in the preceding 72-stencil
replayer: on the sum over ordered macro triples, monomials using two
different directed arcs vanish by the weighted marginal of their sole
unshared endpoint. Three different arcs give all the eight desired fine
traces, with reverse traces canceling. The monomials using just one arc
carry the weight total of the missing label, S. Hence *all* these
local fine traces vanish at zero total. The division by three in
taking symmetric-aggregate orbit representatives occurs only in a
coefficient identity over Z: non-all-equal cyclic orbits have size
three; the omitted all-equal words give −9w_i D_i^(⊗3). This is
compensated by +9w_i D_i^(⊗3) before the repeated-term rewrite.
Any fixed prime characteristic is licensed by the integral identity,
not by dividing by three in that field.

For an unordered pair of labels i,j set S_ij=X^*(i,j)+X^*(j,i)
and D_i=X^*(i,i), in each separate mode. Weighted balance gives
Σ_(j≠i) w_j S_ij=−2w_i D_i. The combined two-equal terms and
diagonal correction give exactly
    (w_i+w_j) S_ij^⊗3
    + Σ_a (w_j D_i,a + w_i D_j,a) S_ij,a+1 S_ij,a+2
for the pair and two signed copies of D_i^⊗3 per fine label
for the pure diagonal. Indeed the terms with two D factors collect
to −6w_i D_i^⊗3, those with three D factors to −w_i D_i^⊗3,
and +9w_i leaves +2w_i. Both anchors have D=0.

Three kinds of exact deletions/coalescences give the tightened outcome:
1. In two same-fine symmetric cycles, whenever the cycle contains
   m_0→p_0, the other two directed entries vanish. Its remaining term
   is independent of the third label, and the 2h ordinary labels
   have weight sum zero. Delete 2·2h atoms.
2. In each mixed phase, if the cycle contains m_0→p_0, the same
   two entries vanish in every leg. The surviving ternary form is
   constant over the remaining label INCLUDING the two anchors.
   Summing its weight gives zero. The three placements of this edge
   are disjoint, even with repeated labels. Delete 2·3·d atoms.
3. For each same-weight pair, the two forms S_ij and D_i+D_j
   have disjoint physical entry supports. Ordinary same-sign
   E rows and P columns are separately disjoint; with the same-sign
   anchor present, its zero E row or P column gives disjointness
   using the other axis. Hence S_ij+D_i+D_j is ternary. Combine
   the two w_i S_ij^⊗3 copies with two of the three repeated-D atoms.
   This computes that packet in three rather than five products
   per fine label. There are h(h+1) same-sign unordered pairs;
   the total saving is 4h(h+1). The generator uses the uniform
   identity, not a finite CSE/merge heuristic.

All remaining mixed factors are already ternary because their
three component fine blocks are disjoint. A coefficient collision
in a distinct symmetric form requires a same-sign row-support
overlap in E at endpoints u,v AND a column-support overlap in P
on their cyclic successors v,k. The E overlap pairs are p_i–m_i
and p_i–m_0; the P overlap pairs are p_i–m_i and m_i–p_0.
Thus the only possible oriented length-two paths of this sort
are m_0→p_i→m_i and p_i→m_i→p_0 (and their rotation as triples).
They give magnitude two, never three. A factor of height two splits
into its sign support and its signed magnitude-two support; take the
Cartesian products of factor layers, all ternary. For an opposite-weight
repeated pair the three D-combination factors are ternary: D_i,D_j
can clash in a physical entry only if both E and P overlap on that
pair, hence for p_i,m_i, where their weights subtract. The same
support analysis gives all active zero deletions by an exact orbit count.

## 3. Count, exact replay and scope

Permuting the h paired ordinary indices simultaneously preserves the
coordinates and forms. A canonical macro tuple with k ordinary
indices occurs (h)_k times. Each coefficient of a factor depends only
on whether the physical row and column pair-label equals one of those
k labels (independently); use one extra pair to represent every
other possibility. Thus h=4 proves the uniform factor-height and
zero-count ledger for all h≥4. The table counts a representative's
actual layer count, summed over first-occurrence-labelled tuples in
one fine phase and before dividing out duplicate orders:

| Section | k=0 | k=1 | k=2 | k=3 | Multiply |
|---|---:|---:|---:|---:|---:|
| Symmetric distinct | 0 | 60 | 36 | 8 | 2/3 |
| Repeated pair | 0 | 48 | 12 | 0 | 1 |
| Pure diagonal | 0 | 4 | 0 | 0 | 2 |
| Mixed | 0 | 50 | 48 | 8 | 2 |

The multiplier two accounts for fine phases. For the distinct section
each oriented orbit is seen in three cyclic orders; for repeated
unordered pairs it is seen twice. Multiplying the columns by (h)_k
and taking the indicated row multiples yields
(64h³+204h²+320h)/3. The displayed count does not depend on sampling.

Run 'python3 sparse_zero.py 14 --tight --out tight-n56.fmm.gz' and
'python3 verify_sparse_zero.py tight-n56.fmm.gz 14 --tight'.
The checker independently builds E,P from membership formulas,
checks PWE and the explicit EP matrix, then verifies each full sparse
factor row against its designated stencil and verifies two independent
M₂(Z) fixtures. These are compositional coefficient replays, not a flat
56^6 or 64^6 scan. The n16 same-family fixture has a separate flat
16,777,216 coefficient integer replay with zero residual.
By construction the source archives use trace output order, so
transpose the last leg and absorb each global ± sign in it for ordinary
left-to-right evaluation. No hardware speed or arithmetic-minimality
claim.

For public comparison, Pan's 1978 primary account
(Theorems as summarized by the author in [historical §9](https://mathnet.ru/eng/sm8833))
gives (n³−4n)/3+6n², nominally 111,872 at n64 and best recursive
exponent about 2.79512. The present count beats that older bound
at n64 and its exponent, even under the stricter coefficient rule.
However [Pan 1980](https://doi.org/10.1137/0209027),
[Pan 1982](https://doi.org/10.1016/0898-1221(82)90037-2),
and [Schwartz–Zwecher](https://arxiv.org/html/2508.01748v1) give
smaller nominal (broader coefficient or unverified coefficient-class)
upper bounds; the prior local integral Pan at n64 already has
103,433 with nonternary entries. The exact current claim is a better
explicit strict-ternary family than the independently pinned previous
strict constructions, not a survey-completeness or priority claim.
The related [Simultaneous Matrix Multiplication by Tensor Contraction
Aggregation](https://arxiv.org/html/2610.26563v1) uses weighted
padding/filtering for simultaneous products, in a real/complex
orthonormal embedding with a cube-root weight. It is not the sparse
integral primal/dual chart or the exact coalescence shown here.

### Support-two chart obstruction and why only O(n) factors split

For this auxiliary statement assume every E-column and P-row has
support on two opposite-weight labels, both entries equal in sign.
Write their support edges as two bipartite forests on the d labels.
They are forests because after weighting rows, their incidence
columns are independent; each has d−2 edges and two components.
A cross E/P pair meeting in just one vertex contributes ±1 to PWE.
A coincident support contributes 0 (the two endpoints have weights
+1 and −1), and disjoint supports also contribute 0. Since PWE=I,
exactly d−2 cross edge pairs meet in one vertex. Each corresponds
to one oriented three-label path in which there can be a magnitude
two coefficient in the same-fine symmetric stencil. Conversely
every bad distinct symmetric orientation needs such a path and
a path's witness is a shared physical coefficient. This also follows
directly from the displayed two edge lists for our chart. These
conditions do not give a lower bound against all S=0 sparse charts
with same-weight support edges, or independently permuted charts on
the three physical axes: the E/P duality here is within one axis.
