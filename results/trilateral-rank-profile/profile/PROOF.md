# A complete rank profile for matrix multiplication restricted on all three modes

Let X,Y,Z be the three physical index sets of ordinary rectangular
matrix multiplication, with sizes x,y,z. Prescribe dimensions
A,B,C on its XY, YZ and ZX factors, respectively. On each factor
retain an arbitrary linear subspace of the given dimension. Let
R_F be the least exact split bilinear rank over a fixed field F.
Set N=max(2,x,y,z). This note gives an integer profile whose value
determines R_F up to a factor N^{o(1)}, uniformly over dimensions
and prescribed retained sizes. It also decides exactly whether
the optimum is zero. The lower estimate loses only polylogarithms.

In particular opposite nested Z neighborhoods, together with
balanced rectangular crops of selected XY edges, attain the
minimum exponent even when the original subspaces were allowed
to be oblique. This applies in all density regimes and to
arbitrary rectangular growth rates. It does not claim a
polynomial-time optimizer for the integer profile or improve the
unrestricted square exponent.

## 1. The integer profile

Use degrees to Z. Choose nonnegative integers u_i, v_j for
0≤i,j≤z, with

    sum u_i=x,  sum i*u_i=C,
    sum v_j=y,  sum j*v_j=B.

Think of u_i X vertices with degree i and v_j Y vertices with
degree j. Write l=z−j. The open positive-surplus region is i>l.
Partition this region into boxes in the following fixed way:

* Pad 0,...,z to a power-of-two interval. For each i>l their
  first separating dyadic node has i in the upper child, l in
  the lower child. If its split is m, set d_i=i−m+1 and d_l=m−l.
* Bucket d_i and d_l separately into ordinary dyadic ranges
  [2^p,2^(p+1)−1], [2^q,2^(q+1)−1]. A box is identified by
  the dyadic parent and p,q. Ignore indices outside 0,...,z.

For box E let s_E and t_E be the total u_i and v_j of its two
degree intervals. Let h_E=2^p+2^q−1. All degree surpluses in
that box lie in [h_E,2h_E]. Boxes with the same dyadic depth
and p,q use disjoint X vertex sets and disjoint Y vertex sets.
This partitions the boxes into O((1+log z)^3) colors. “Color”
means only this matching partition, not a constraint on the graph.

The inactive pool has capacity

    K_0 = sum_{i+j≤z} u_i v_j.

Choose integer numbers k_0,k_E with sum A, k_0≤K_0 and
0≤k_E≤s_E t_E. The lower bound on k_0 is zero as well. For
each k_E>0 define the clipped log balance and tariff

    a = log k_E,
    b = clip(a/2, [max(0,a−log t_E), min(a,log s_E)]),
    G_E = exp Ω_F(b, a−b, log h_E).

Omit terms with k_E=0. Here Ω_F is the known ordinary
rectangular exponent in the three logarithmic physical axes,
not the exponent of a masked tensor. Its homogeneity makes the
base of these logs immaterial if the inverse exponential uses
the same base.

Let P be the minimum of the sum of G_E over all feasible integer
profiles. Empty sums have value zero. Then

    P=0 iff R_F=0;
    if P>0:   P / [C_1(1+log N)^6] ≤ R_F ≤ P · N^{o(1)}.

The constant in the lower bound is absolute; the upper's
subpower factor is uniform for fixed F. This is a finite
variational characterization of the exponent, not only an
existential choice of a shape for each asymptotic family.
There are only polynomially many profile coordinates, but
there may be many feasible assignments of their integer values.

## 2. An entropy shape bound for one box

Use [Li's untwisting lemma, Theorem 2.1](https://arxiv.org/html/2611.04175v1)
with matching physical factors. Here is the exact order of the
type operations, to avoid an invalid joint-type restriction.

For a partial ordinary multiplication tensor, with arbitrary
nonzero weights on its supported physical triples, choose any
rational probability law μ supported on these triples. For
each spectral point φ, write its ordinary rectangle values as
φ(MM(a,b,c))=a^θ_X b^θ_Y c^θ_Z. Then

    log φ(T) ≥ θ_X H(X)+θ_Y H(Y|X)+θ_Z H(Z|X,Y).

The order can be permuted. To see this take n-fold tensor powers
on multiples of a common denominator of μ.

1. On both factors containing X, retain only X words of marginal
   type μ_X. This is a coordinate projection, not a restriction
   to the full joint type. There are Q_X such words; their slices
   have disjoint private factors and share YZ. All are isomorphic
   by reordering time positions. Untwist, yielding a pair wire
   on X of width Q_X and one full canonical X-word slice.
2. In that one slice, on its private factor XY retain Y words
   of the required conditional type given the fixed X word.
   There are Q_Y. These slices have private blocks on XY and YZ
   and share XZ. Permuting time while fixing the X word takes
   one Y word of that type to another, so their full slices are
   isomorphic. Untwist on this factor, keeping the X wire.
3. For the one fixed X,Y word, choose Z words of the required
   conditional type. The resulting pair wire has width Q_Z:
   a fixed XY coordinate faces one matching of the Z words
   on the other two factors. Any nonzero coefficient is removable
   by scaling one endpoint. This step is in the canonical slice,
   not a joint projection attempted at step 1.

The three wires form ordinary MM(Q_X,Q_Y,Q_Z).
Their normalized log widths tend respectively to the three
entropies by multinomial counts. The spectral inequality follows
by monotonicity under asymptotic restrictions, multiplicativity
and the n-th root. This is a shape-aware specialization of
Li's semidirect method. Li's Theorem 2.11 already gives the
volume bound; the claim here needs the separate lengths.

For a single degree box of an arbitrary triangle graph, let the
XY edges number k_E. Each such edge has at least h_E common
Z neighbors, since two subsets of a z-element set intersect in
at least their total size minus z. Choose the XY edge uniformly,
and independently conditional on that edge choose uniformly
from any h_E of its common Z neighbors. Then

    H(X)+H(Y|X)=log k_E,     H(Z|X,Y)=log h_E.

Also H(X)≤log s_E and H(Y|X)≤log t_E. Thus the actual entropy
lengths fit the clipping interval. Convexity and symmetry of
the ordinary Ω in the first two logs give G_E as a lower
bound for the ordinary cost of these entropy lengths.
This argument does not require the h_E neighbors to be the
same for any two edges. Averaging unrelated Z slices instead
could lose a power of N when h_E is small.

## 3. From local shapes to the simultaneous lower bound

Simultaneous radix degeneration takes any rank-r oblique retained
restriction to a triangle mask of the same three dimensions,
with asymptotic rank at most r. See the
[torus appendix of the earlier boundary theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/golden/PROOF.md#appendix-physical-torus-and-one-mask-shape-bound).
An algebraic extension, if needed for untwisting, is allowed on the
lower side; the ordinary rectangular exponent used here is the
same over every field, by
[the exact rectangular rate theorem](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf).
The upper construction works over the original F.

Read the degree profiles and XY edge counts of that mask.
Its edges of nonpositive surplus use at most K_0 slots. For
one color, set all XY edges outside the selected positive
boxes to zero. Within the selected boxes the X supports are
pairwise disjoint, and the Y supports pairwise disjoint.
Therefore XY, YZ and ZX factor variables are disjoint between
boxes, even when the physical Z indices overlap. This is a
direct sum of the box tensors, not a semidirect sum.

For each box use its actual three entropy lengths from §2.
Bin their logarithms into intervals of integer length one,
using all three coordinates. There are O((1+log N)^3) bins.
In one bin with L boxes, round each lower log endpoint down
to the log of the floor of its exponential, retaining side at
least one. This yields one common ordinary rectangle M.
Every spectral point on each box is at least φ(M), by the
entropy inequality and monotonicity of the ordinary lengths.
Choose a point maximizing φ(M). By
[Strassen duality, e.g. Theorem 1.2 of Christandl–Vrana–Zuiddam](https://ir.cwi.nl/pub/27873/27873.pdf)
and additivity of φ on direct sums, the asymptotic rank of
this bin's direct sum is at least L · R̃(M). Ordinary padding
and tiling give the Lipschitz estimate that decreasing any
logarithmic dimension by ε decreases Ω by at most ε.
Thus R̃(M) is within an absolute factor of the ordinary
cost of the original shapes of all L boxes, hence at least
a fixed factor times each G_E there.

Taking the largest bin and then the largest color among the
polylogarithmically many classes proves the lower bound on
the **sum** of their tariffs. In particular we did not sum
individually maximized spectral points on nonisomorphic
rectangles. If the original has rank zero, it has no live
box in its pivot graph; its integer profile therefore has
zero cost.

## 4. Nested coordinate attainment

Start with any feasible profile. Each X vertex of degree i
sees the initial i Z indices and each Y vertex of degree j
sees the last j. This realizes the prescribed two dimensions
exactly. An XY pair outside the active region has no triangle,
so any k_0 positions in the inactive pool are free.

In an active box the union of all possible third indices is
contained in the one interval from z−max j to max i (with
the half-open endpoint convention). Its size is the maximal
degree surplus in that box, at most 2h_E. Pick an actual
XY rectangle among its s_E and t_E vertices with lengths the
ceilings of the clipped balanced lengths, so its area is
at least k_E; retain exactly k_E positions there. The
clipped lengths cannot exceed the integer capacities, and
rounding multiplies each length by at most two. The tensor
in this box is a restriction of ordinary multiplication
on this actual crop with third side at most 2h_E: encode and
discard entries according to the physical masks. Distinct
boxes occupy disjoint XY positions, so their selected
counts do not conflict. They need not have disjoint inputs
for the upper: evaluate each box and sum decoded outputs.
All arithmetic is exact. The inactive pairs add no terms.

The ordinary exact rank upper is uniform up to N^{o(1)}
over shapes with lengths at most 2N. For any ε>0, divide
the normalized log cube into a fixed ε grid, pad to the
upper corner of each cell, and apply the defining ordinary
exponent upper at finitely many corners. Continuity with
the elementary tiling bound gives the claim. Apply this
factor uniformly to each tariff and sum. A zero-cost profile
uses only inactive positions, constructing an exact zero.

## Prior art, scope and replay

The simultaneous echelon torus and clipped one-bank bound
have earlier proofs in the
[paired-label result](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/3688ae7765ab86c4c63f073d1da58272dd6abc50/results/sharp-multiplication-repair).
Li proves semidirect untwisting and a partial support volume
bound. Strassen's duality supplies addition at a common
spectral point. The new conclusion here combines the three
conditional widths with a disjoint dyadic partition of
positive degree surplus and matching nested upper construction.
The [classical tripartite triangle-density theory](https://arxiv.org/abs/0910.1237)
does not in itself determine these optimized anisotropic
rank exponents. No general claim about optimizing arbitrary
fixed masks is made: the integer profile optimizes over
all masks, and then over all oblique spaces by degeneration.

Use the checksum and replay commands in the package README.

Tests enumerate the degree partition, check exact profile
zero data and integral crop coefficients, and verify the
conditional type isomorphisms. They do not replace the
untwisting or spectral theorem.
