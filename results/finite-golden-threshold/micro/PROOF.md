# Exact microscopic ranks at the exceptional golden cutpoint

For ordinary N-square matrix multiplication, let R_N(k) be the
minimum exact rank after retaining arbitrary k-dimensional subspaces
on each of the three modes. All assertions are over any fixed
field. Write τ=(√5−1)/2, q=floor(τN), r=τN−q. On **every**
sequence with r tending to τ, for all sufficiently large N set

    B = (N−1)(q+1),     D = (N−1)²−(N−1)q−q².

Then the sharp microscopic law is

    R_N(B) = 0,
    R_N(B+1) = max(0,1−D),
    R_N(B+2) = Θ(N).

Hence if D≤0 the actual finite zero threshold is B, and if
D≥1 the actual threshold is B+1. The exact integer formula
comes from a single trace book, and still bounds unrestricted
oblique retained ranks. This is a subcritical discrete phenomenon,
not a claim about full square multiplication rank.

In particular put N=s F_{2j}+1 with positive integer
s=o(F_{2j}). Then the **first** retained dimension with nonzero
rank has rank exactly s²+1. The choice s=1 gives infinitely
many rank-two first jumps. The choices s=floor(F_{2j}^b)
for 0≤b<1 give limits 2b/(1+b) for the first-rank exponent;
s=floor(F_{2j}/log F_{2j}) supplies the limiting endpoint 1.
Thus every limit in [0,1] occurs at the actual first positive
rank. In contrast, the [eight noncritical phases](../phases/PROOF.md)
always jump to exponent 1 across a density-one set of sizes.

## 1. The exact count on a low-book mask

Use the generalized completion and integer profile in
[true golden phases](../structure/PROOF.md)
and its [eight-phase extension](../phases/PROOF.md).
At r→τ the profile F is strictly incident-limited,
F(r)=1−τ−r. The rigid winner stays m=1, l=1,
with balance i=0,j=1 after orienting the X exception to be Y-only.
The YZ slack in normalized edge units tends to τ².
This uniqueness is away from the breakpoints of the *leading*
function F, even though τ is a distinct breakpoint of the
integer threshold. Consequently any graph with all pair counts
B+O(1) and maximum book o(N) has o(N) forbidden edges relative
to this complete template:

    normal X sees Y1 of size q and Z1 of size q+1;
    exceptional x* sees all Y and no Z;
    all YZ edges are allowed except Y1×Z1.

Its exact capacities are XY=B+1, XZ=B and YZ
C=N²−q(q+1). This follows also by expanding the three
capacities and observing the strictly incident-limited tent
at r=τ; balancing integer incident counts forces i=0,j=1.

The allowed incident misses in such a graph total o(N), while
allowed YZ misses total at most (τ²+o(1))N.
Thus no forbidden ordinary XY or XZ edge survives, because
it sees a τN-sized template witness group with o(N)
incident misses and at most (τ²+o(1))N YZ misses.
No forbidden Y1–Z1 survives because it sees all but o(N)
normal X vertices. An x*–Z0 edge would see all but
(τ²+o(1))N Y vertices and is also impossible. Each
exceptional x*–Z1 edge requires (τ²−o(1))N missing YZ edges
to its own Y0 group, so at most one such edge can survive.
These conclusions apply along any chosen sequence with no
linear book; they are the same strict inequalities as in the
fifth phase away from its edge, except that slack now tends
to τ² rather than lying strictly above or below it.

Now require exactly k=B+1 edges in every pair. There must be
one x*–z1 edge. Every allowed XY edge must be present,
since XY has no forbidden incidences and its capacity is
exactly B+1. With no forbidden YZ incidences there are
exactly C−(B+1) YZ holes. The book on x*–z1 therefore
contains at least

    (N−q) − [C−(B+1)] = 1−D

triangles. The inequality is useful when that integer is
positive; the number of triangles is always at least zero.

For the corresponding upper, start from the complete template
with no triangle. Add x*–z1 and use the entire YZ deletion
budget C−(B+1) first on its Y0 neighbors. For large N the
budget is nonnegative; if more than its Y0 neighborhood,
remove the rest arbitrarily. The three final counts are
exactly B+1. New triangles have all arisen in this single book,
and their count is exactly t=max(0,1−D). The resulting
integer tensor is a sum of t distinct coordinate products
(and is exactly zero for t=0).

## 2. Why oblique inputs cannot help, and the next size

The simultaneous radix degeneration in the
[boundary proof appendix](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/golden/PROOF.md#appendix-physical-torus-and-one-mask-shape-bound)
maps any rank-h oblique restriction to a pivot mask of the
same cardinalities and border rank at most h, over an
algebraic extension if necessary. For an edge of that mask,
contracting its variable yields a two-factor matrix consisting
of a matching of length equal to its book size: each distinct
third vertex gives different coordinates on both adjacent pairs.
Thus every book size is at most h by ordinary matrix rank
and its closedness under the degeneration.

Here r→τ implies D=o(N) by the exact identity

    D = (wr−1−τ²)N + 1−r²−r,   w=√5,

and wτ−1=τ². So t=o(N). If there were rank less than t at B+1,
its pivot graph would be low-book and the exact argument of §1
forces a book of size at least t, contradiction. This gives
the exact rank from the coordinate construction. The core
already has cardinalities ≥B and can be independently trimmed
to B, giving zero there.

At k=B+2 a rank-o(N) sequence would again give a low-book pivot
mask with the same rigid template and with no forbidden XY edge.
But its required XY cardinality now exceeds the template
capacity B+1. Consequently the rank is Ω(N).
For the upper keep the complete triangle-free template with
XY=B+1, XZ=B and YZ=C. Add one XY and two XZ edges, then
trim YZ to B+2 (it has a positive linear surplus). This creates at most
3N triangles, giving rank O(N) over every field.
Restriction in each bank implies monotonic minimum rank in k,
which proves the asserted exact zero thresholds.

## 3. Fibonacci microphases and exact replay

For N=s F_j+1 with s=o(F_j), take q=sF_{j−1}; this is the
integer part of τN because τN−q=τ−s(−τ)^j and the second term
tends to zero. Cassini gives

    D=s²(F_j²−F_jF_{j−1}−F_{j−1}²)=s²(−1)^{j−1}.

Even j thus gives t=s²+1, and the zero threshold stays B.
For odd j the threshold is B+1 and the next rank is Θ(N).
When s scales as F_j^b, the logs have ratio
log(s²+1)/log(sF_j+1)→2b/(1+b). The formula and realization
do not assert a uniform size bound for all sequences
approaching an arbitrary cutpoint.

Use the manifest and replay commands in the package README.

The exact checker exercises both parities, unbounded integer
Fibonacci replicas, and concrete coordinate witnesses with
all physical trace coefficients verified. It does not infer
the oblique lower bound from finite testing. The prior
continuous dice and tripartite density literature is cited in
the two-phase and eight-phase companion notes; no claim about
bibliographic priority beyond the checked scoped formula is made.
