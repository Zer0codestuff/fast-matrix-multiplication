# Small odd-prime simultaneous phases already force leading constant one

Let a cyclic group of prime order ℓ≥3 act independently on the n
diagonal entries of a common conjugating matrix (modulo global scalar),
over a field containing a primitive ℓth root. For ordinary square matrix
multiplication, projective term-set invariance forces

    r ≥ n(n−1)(n−2).

It follows that the optimal leading constant of n³ is exactly one under
**any fixed odd-prime** diagonal phase group. This contrasts with the
weaker available constant for sign symmetry, and does not rely on the
phases acting independently at the three tensor vertices. For ℓ≥7 the
stronger exact finite n³ answer follows more simply from
[the auxiliary-weight injection](same-phase.md). This note treats the
small primes 3 and 5, where that injection does not distinguish all charts.
No unrestricted rank bound is claimed.

## Setup

Consider the distinct-index ordered target monomials A_ij B_jk C_ki.
Fix an orbit of simple projective terms, and write d for the codimension
of its stabilizer H in the full phase group. The orbit has ℓ^d lines.
The n physical vertex labels are initially affinely independent points
in the full character space (choose the first vertex to be the origin).
Their H-character labels g_i arise by quotienting by a space of
dimension d. On any v original vertex labels the resulting affine span
therefore has dimension at least v−1−d.

The orbit has fixed H-weights a,b,c for the three factors; a supported
ordered target triangle has g_i−g_j=a, g_j−g_k=b, g_k−g_i=c. Thus
a+b+c=0. Coordinate phases never change support. We show that at most
3^d distinct-index triangles are supported per orbit, independent of
weights or cancellations. Since 3^d≤ℓ^d, counting all surviving target
monomials gives the stated result.

## Case counts

**All three weights zero.** A useful triangle sits inside a class
of equal H-label. A class of v vertices consumes v−1 dimensions of loss,
and these losses add across classes: the labels of the total vertex set
span no more than the number of classes minus one. For s=v−1 the
number of triangles is s³−s, superadditive on nonnegative integers.
The total is at most d³−d≤3^d.

**Exactly one zero.** Suppose a=0, b≠0. Use the affine lines of the
one-dimensional span of b. Only keep lines supporting a triangle.
If there are g such lines with v_i vertices each, their aggregate
labels have affine dimension at most g (g−1 translations and one
common direction). Thus Σ(v_i−2)≤d−g+1≤d. Within a line an unordered
triple of distinct physical vertices has at most two permitted
orderings, from the two equal-label vertices. Its contribution is at
most 2 binom(v_i,3). With s=v_i−2≥1 this is s(s+1)(s+2)/3,
a superadditive function. The total is at most d(d+1)(d+2)/3≤3^d
whenever the case is nonempty.

**All weights nonzero and collinear.** The same line budget applies.
There are three distinct H-labels in a supported triangle. If a,b,c
are not all the same there is at most one permitted ordering of any
unordered triple. Two cyclic shifts cannot both have the same
nonconstant weight triple. The reverse orientation would negate
the multiset of three nonzero weights, which is impossible in odd
characteristic for a multiset of odd size. Thus the previous bound
already suffices. If a=b=c, then ℓ=3 and a line has exactly three
possible labels. With class counts x,y,z the contribution is
3xyz≤v_i³/9. As a function of s=v_i−2≥1, (s+2)^3/(9s) is
nondecreasing, so the bound is superadditive. The total is at most
(d+2)³/9≤3^d for d≥1.

**Two independent weights.** Let b,a span a two-dimensional
subspace. Use its affine planes, only keeping planes that support a
triangle. Their aggregate labels have dimension at most g+1,
so Σ(v_i−2)≤d−g+2. The same orientation argument gives at most
binom(v_i,3) triangles per plane. This function in s_i=v_i−2
is superadditive, so the coarser total bound is binom(d+3,3).
For d=0 and d≥3 it is at most 3^d. At d=1 there is just one
useful plane with at most four vertices; at d=2 there are either
two three-vertex planes or one plane with at most five vertices.
In one plane each ordered label triangle is a translate of the
same noncollinear three-point pattern. Its six directed differences
are distinct in odd characteristic, so two distinct translates
intersect in at most one point. Within four label points this permits
at most one translate. Within five label points there can be at
most two, since three would have union at least six. If a physical
label is repeated the number of distinct label points decreases;
one translate has at most two physical choices when v≤4 and at
most four when v≤5. Thus the remaining bounds are 2 at d=1 and 4
at d=2, both below 3^d.

The elementary inequalities start at d=0,1,2,3 as appropriate and
then follow by comparing the ratios of the adjacent polynomial
bounds with 3. The same theorem holds for the border closure:
the property of having no more than r nonzero specified
distinct-index coefficients is a finite union of coordinate
subspaces, hence closed. It does not impose symmetry only on the
target tensor. Also a subgroup of rank h after removal of common
scalars admits a restriction to h+1 affinely independent labels,
so a subgroup-stable algorithm uses at least (h+1)h(h−1) terms.

## Exact small replay

`low_phase_test.py` enumerates all stabilizer annihilator subspaces
for several low dimensions in characteristics 3, 5 and 7 **of the
character groups**, not the coefficient field. It computes the
actual H-character triples for every ordered target triangle using
coset representatives, without using the case inequalities to
produce the counts. It independently checks the finite n³ property
for the tested order-seven actions using all target charts.
