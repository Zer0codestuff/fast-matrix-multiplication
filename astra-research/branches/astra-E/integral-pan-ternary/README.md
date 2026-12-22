# Strict-ternary weighted-tree Pan family

For h≥3 let n=4h. This explicit construction has
R(n)=n³/3+(23/4)n²+(293/12)n+36 active ordered products, with every factor
coefficient in {−1,0,+1}. At n=76 it gives 181,429 products. Tensor powers
of this base have exponent log_76(181429)=2.795974427458…, below powers of
the strict-ternary 8³/336 leaf (log_8 336=2.797439140926…). Exact integer
comparison: 181429^250 < 76^699 and 8^699 < 336^250. This does **not** beat the
unrestricted exponent, or even the best ordinary integer-coefficient
constructions: our earlier signed integer Pan base n=44 uses 36,133
with coefficients of larger absolute value. Pan's historical
n=70/143,640 has a smaller nominal exponent and we do not claim to
exclude a strict ternary realization of it or other prior upper
bounds. The gain is against the specified strict-ternary recurrence.

## 1. Three separate weighted tree charts

The macro vertices are p_0,…,p_h of weight +1 and m_0,…,m_(h−1) of
weight −1 (total weight 1). In physical vertex a=0,1,2 use tree T_a:
its negative spine lists m_(a+r mod h), r=0,…,h−1, and its leaf
p_i attaches to m_(a+i mod h). Leaves p_0 and p_h share the first
negative vertex. The three positive–negative edge sets are disjoint.

A column of E_a is indexed by a tree edge, with support its endpoints,
opposite signs on a negative-spine edge and +1/+1 on a mixed edge.
Removing an edge gives a unique zero-weight component Q. On a spine
edge it is the tail with its leaves; for a leaf edge it is the
complement of the positive leaf. With q the endpoint in Q, the matching
row of P_a is w_q E_a[q,edge] times the indicator of Q. Thus
w^T E_a=0, P_a w=0 and P_a diag(w) E_a=I. To see the last equality,
every other edge has both endpoints on the same side and weighted
sum zero on Q; the one endpoint of the given edge contributes 1
with the normalization. Both matrices are ternary. Double E and P
for the two fine labels, and use X_a^*=E_a X_a P_(a+1) in cyclic
mode a. The weighted trace telescopes and each fine block satisfies
two weighted-zero marginal constraints. The independent replayer
also constructs the transition to the original anchored chart and
checks the integer transition and its inverse. Equality of the
trilinear coefficient arrays gives an ordered identity over every
associative ring, without assuming its entries commute.

## 2. Source and exact ternarization

The raw source is Pan's implicit-canceling aggregation as presented by
[Schwartz–Zwecher, §2.2 and Appendix B](https://arxiv.org/html/2508.01748v1),
before their proposed new mergers. For positive integer weights w_i,
copy macro label i w_i times and restrict equal copies. This gives
the following signed-weight extension.

* A distinct triple contributes its two cyclic orientations per fine
  label with weight w_i w_j w_k. A two-equal multiset i,i,j gives one
  symmetric aggregate with weight w_i² w_j; all-equal i,i,i gives
  (w_i³−w_i)/3 copies. The latter is exactly zero at w_i=±1.
* The mixed-fine table gives one aggregate per ordered triple and
  fine-phase choice, weighted w_i w_j w_k.
* At every macro arc (i,j) the local 2×2 correction is the ordinary
  signed/transposed fine trace multiplied by −(Σ w) w_i w_j.
  On i=j the source's extra gamma scaling contributes +9 w_i times
  each pure same-fine diagonal tensor. Both reciprocal-gamma terms
  multiply a gamma from a fixed leg, so expansion leaves no
  rational dependence other than the displayed copy polynomial.

To justify specialization, fix a weight-one index and eliminate its
row and column in each fine block by the weighted-zero equations.
The resulting equality is coefficientwise polynomial in the remaining
weights, valid on positive integers except finitely many total-sum
levels at which the source packaging of gamma is undefined. It holds
identically, and hence at signed weights. The prior anchored
generator and exhaustive coefficient-orbit verifier supply an
additional independent check of the signed stock target.

In each mode of one fine label write D_i=X^*(i,i) and
S_ij=X^*(i,j)+X^*(j,i). Under weighted balance, for fixed i
Σ_(j≠i) w_j S_ij=−2w_i D_i and Σ_(j≠i) w_j=1−w_i. Expand the
repeated-i aggregate product of S_ij+D_i in the three modes:
the terms with two D factors collect to −6w_i D_i^(⊗3), and the terms
with three collect to (1−w_i) D_i^(⊗3). Adding the source's +9w_i
correction leaves coefficient 1+2w_i on that pure diagonal.
The remaining parts for an unordered pair {i,j} are

    (w_i+w_j) S_ij,0 S_ij,1 S_ij,2
    + Σ_a (w_j D_i,a + w_i D_j,a) S_ij,a+1 S_ij,a+2 .

The D combinations are ternary. The two row endpoints can collide
only on a tree edge. On a mixed edge the opposite weight signs
cancel, and on a same-sign edge the two E coefficients cancel.
The S form is ternary unless {i,j} is a mixed edge of its row tree,
in which case it has height 2. For same-sign pairs the first
coefficient ±2 is realized as two literal products. For opposite
signs the first product is absent. For positive i the local
correction and pure diagonal have two +2 diagonal coefficients and
six signed-unit coefficients, giving ten literal monomial products.
For negative i use ordinary signed Strassen seven for the negative
local correction and subtract the two pure diagonal products. For
i≠j use the usual seven; each factor combines disjoint fine blocks.

For a distinct-label cyclic aggregate, a coefficient collision
in a leg can only come from endpoints of one row-tree edge. For a
same-sign edge, the E coefficients are opposite and the two P
entries of any column have the same sign where nonzero; hence it
stays ternary. For a mixed edge an actual double occurs, because
the two distinct successors share some zero-weight complement of a
positive leaf of the column tree. Thus a leg is bad exactly when the
triple meets a mixed edge of its row tree. Split that factor as
its signed support plus its signed magnitude-two support, then
expand the Cartesian choices of layers. The original cubic mixed
table uses three disjoint fine blocks in each factor and needs no
extra splitting.

## 3. Count and falsification guards

Put d=2h+1. The distinct base count is 4 binom(d,3). Each of the
3(h+1) mixed edges appears in d−2 different unordered triples.
There are 6h+9 unordered triples with two edges of different colours
(counted at their common endpoint), and there is no triangle with
three mixed edges because the mixed graph is bipartite. Three
triples were counted twice with two edges of the same colour, needing
only one split. The distinct total is

    4 binom(d,3) + 4[3(h+1)(d−2) + (6h+9) − 3].

The repeated count is 10h²+6h(h+1)+12(h+1), the last term from the
one bad row tree at each of the 3(h+1) mixed edges. Add 2d³ mixed
products, 7(d²−d) off-diagonal local products, and 10(h+1)+9h local
diagonal products. This gives the stated polynomial. All forms
counted are nonzero: any proper subset of the d row labels E
or column labels P is independent (the single relation has full
support). Each used nonzero fine-block form samples at most three
macro labels per axis, and d≥7. All counted second sign-layers really
occur by the mixed-edge collision criterion. The n=8 diagnostic is
not part of the closed count, because its three edge palettes
overlap; the generator's separate count handles this exactly.

A rejected shortcut treated S+(D_i+D_j) as a product of differences.
It is a product of sums and can have height two. The shipped recipe
does not count the temporary savings from that mistake. Nor does
it infer that D_i=0 from disjoint coordinate supports of its two
one-dimensional factors.

## 4. Replay and public scope

Run 'python3 ternary_pan.py --h 19 --materialize strict-n76.fmm.gz'
and 'python3 verify_compact.py strict-n76.fmm.gz'. The output leg of
FMMQ1 is in trace order and is transposed for ordinary evaluation.
The independent checker reconstructs all three embedded bases,
checks the complete sparse word row-by-row, and runs two deterministic
M₂(Z) matrix fixtures. This is a compositional coefficient replay,
**not** a flat scan of all 76^6 coefficients of the new word.
The n=8 control additionally has a separate flat 262,144 coefficient
integer replay (zero residual). No addition or hardware optimization
is claimed.

The pinned
[Perminov ZT catalogue at 8e63d705](https://github.com/dronperminov/FastMatrixMultiplication/tree/8e63d7055ba069f383fd67d16b3e4ac46bfc4828/schemes/results/ZT)
includes square bases through 16; the exact public 8-cube control
is reproduced in the adjacent ternary-336 dossier. The
[Pan historical account, §9](https://mathnet.ru/eng/sm8833) confirms
the stronger nominal 70-cube formula; the
[1982 source](https://doi.org/10.1016/0898-1221(82)90037-2)
and the [2025 explicit restatement](https://arxiv.org/html/2508.01748v1)
give smaller rational or broader-coefficient counts. The present
comparison is specifically against powers of the fixed 336-product
strict tape, not a completeness claim on published strict tensors.

### Self-contained coefficient check of the raw signed identity

Weight continuation is not needed to trust the result. The independent
'verify_structure.py' checks the following finite proof over Z. Sum the
symmetric product over every ordered macro triple. On non-all-equal
triples, simultaneous cyclic rotation is free of size three; one
orbit representative is precisely the aggregate used above, including
the two-equal triples. The all-equal case in the unrestricted sum is
27 w_i D_i^(⊗3), since w_i³=w_i. Subtract it before dividing the
**identity of integer coefficient arrays** by three; this is not a
division in the evaluated formula. Alternatively, in the 27
monomials of the unrestricted symmetric product, rotate the three
arc names to choose the nine representatives with the first arc fixed.
Adding the 27 monomials of each mixed phase yields 72 entries total.
Exactly 48 use two arcs, one just once, and vanish by the weighted
marginal at its unique endpoint. Three distinct arcs leave the
forward and reverse weighted traces, after dummy-index renaming;
all equal arcs give a local monomial times Σw=1. The script verifies
the entire signed fine-index coefficient ledger: precisely the eight
desired forward fine cycles remain, reverse trace cancels identically,
and the eight extra local entries are exactly the signed/transposed
fine trace subtracted by Strassen. The omitted symmetric all-equal
term contributes −9 w_i, canceled by the raw source's +9 w_i.
This proves the raw word directly for all d and the chosen weights,
including small characteristic, without use of the historical
polynomial continuation argument or a flat n=76 scan.

See 'structural-replay.json' and 'verified76.json'. The latter verifies
every sparse factor (84,450,544 signed nonzeros in 181,429 products)
and 11,552 ordinary matrix outputs over M₂(Z), matching compressed
tape SHA ba4c5c5c191051eb369076bc10cbfd392bd7e99d20e1580a9b9e6cfdc1c6f1fb.

### Negative control on replacing a whole isolated triple by 15 products

The 16 unsplit aggregate atoms on one macro triangle form an exact
concise 14×14×14 tensor. All three pair-column matrices are independent.
A second-exterior Koszul flattening has rank at least 1,206 via a
nonzero modular minor at 101, while any simple tensor contributes at
most C(13,2)=78. Since 15×78=1,170, ordinary **and border rank** of this
isolated tensor are 16 over C/Q (also geometric over characteristic
101). This does not forbid a different 16-term bounded-coefficient
decomposition, or interaction with other triangles or edge banks.
It rules out reducing the leading constant just by independent
15-product replacements of distinct macro triangles. The fixtures
are 'triple_scan.py' and 'triple_koszul.py 2'.

The optional pinned old-stock replay completed independently: 168,805
anchored signed terms, four symmetry generators, 155,520 occupied
coefficient orbits and all 192,699,928,576 coefficient checks with no
violating orbit, in 'stock-orbit/stock76-orbit.json'. This is the old
anchored signed source, not direct flat checking of the 181,429 new
ternary terms; the exact basis and structural replay bridge the two.
Further negative controls are in 'COUPLED-BULK.md' and
'TREE-CLASH-OPTIMALITY.md'.
