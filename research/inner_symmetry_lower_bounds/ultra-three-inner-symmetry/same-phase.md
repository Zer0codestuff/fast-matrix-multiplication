# Exact rank under simultaneous diagonal conjugation

Partition the n internal coordinate labels into b nonempty classes of
sizes d_1,...,d_b. Independently multiply each class by any Lth root
of unity, and use **the same diagonal matrix to conjugate all three
matrix inputs** of the multiplication trace tensor. Assume L≥7 and
that the field K contains a primitive Lth root, so its characteristic
does not divide L. Projective term lines may be permuted with
arbitrary scalar weights.

The exact minimum product count in this class is

    R_K(⊕_i MM(d_i,d_i,d_i))
        + Σ_(i,j,k not all equal) R_K(d_i,d_j,d_k).                    (1)

The first summand is the actual rank of the direct sum, not a sum
of its ranks. No unrestricted additivity assertion is made.
In particular **one-dimensional classes force exactly n³ products**.
The statement also holds for symmetry-preserving border families
with ordinary border rank in (1). For independent actions at the
three indices, see [three-index.md](three-index.md); the independence
assumption is absent here.

## How to inject character charts into the orbit cost

Let G=(μ_L)^b modulo the common scalar and let Γ be its character group,
written as the zero-sum submodule of (Z/L)^b. Denote class coordinate
characters by e_i; differences e_i−e_j are in Γ. We use the trace
form with weights (e_i−e_j,e_j−e_k,e_k−e_i) in the three factors.
If not all weights vanish, their tuple identifies the ordered
class triple (i,j,k): any nonzero difference identifies its
two endpoints, and a zero difference identifies equality of the
neighboring labels. The allzero chart consists of the direct sum
of the individual class-square multiplication tensors.

For a projective simple term orbit of G with stabilizer H, let
D⊂Γ be the annihilator of H, with |D|=orbit length. Any two target
charts on which this orbit has all three projections nonzero have
the same H-character in each factor. Use the auxiliary weight

    φ(i,j,k) = e_i + 2e_j − 3e_k.

This is the first edge weight plus three times the second, so the
difference between auxiliary weights of any two active charts lies
in D. The map φ is **injective on target charts**: for three distinct
classes, read the three distinct nonzero coefficients 1,2,−3.
For two repeated classes, the coordinates are c and −c with c one
of 1,2,−3; these six values are pairwise distinct and nonzero
modulo L. Thus the singleton class and its position are determined.
No nonconstant triple maps to zero; all diagonal charts map to the
single allzero chart. Consequently the number of active target
charts is at most |D|.

Within one full-character chart the three projections of a line
image differ from the original projection only by scalar factors.
Thus an orbit contributes at most one simple term to that chart,
even with arbitrary scalar weights and duplicates. Apply the rank
lower bound to each chart and sum: every orbit is charged at most its
length. For equality evaluate one optimal algorithm per chart, each
of whose terms is fixed projectively because each factor has a single
character. The argument for border families uses the fixed projections
and the finite union over budget distributions of closed border-rank
sublevels. It does not impose symmetry on the special fiber alone.

## A sharp exponent tradeoff for independent diagonal phases

Let b=Θ(n^β) with 0≤β≤1, and allow the class sizes to be chosen while
requiring b independent class phases modulo an immaterial common scalar.
Over a field K as above the best exponent in this class is exactly

    max(ω_K, 2+β).                                                       (2)

Every format in the sum (1) is concise in its first input, of
dimension d_i d_j; the allzero chart also has first flattening
rank Σ_i d_i². Hence (1) is at least n²b as well as the unrestricted
rank of MM(n,n,n). For the matching upper, put n−b+1=d labels
in one class and let the other b−1 classes be singleton. Then the
exact count for this partition is

    R_K(d,d,d) + n³ − d³.                                                (3)

To justify the allzero rank here, direct sum with k scalar product
tensors increases rank by exactly k. In any decomposition of that sum
the first-factor projections to the k scalar coordinates span the
k-dimensional scalar space. Choose k with independent projections.
There is a linear map on the first input coefficient space fixing
the original tensor's first factor and killing those k vectors:
their span is complementary to the original space. Project the
other two factors onto their original spaces. At most r−k terms
then give the original tensor. The reverse bound is immediate.

All other sector products for the chosen partition have a singleton
vertex and use exactly their naive volume. This gives (3), which is at
most R_K(n,n,n)+O(n²b). Exact rank exponents are insensitive to the
usual square padding and tensor-power rounding. Thus (2) follows.
By contrast, b equal-size classes along compatible dimensions give
the exponent 3β+(1−β)ω_K, since all b³−b noncentral charts have the
same rank and the central direct sum costs at most b such ranks.
In particular, the lower bound is not justified by assuming a
balanced partition. The theorem does not optimize general subgroups
whose phases on different classes have extra linear relations.

## Consequence for an arbitrary prime-phase subgroup

For prime L≥7, let the actual simultaneous diagonal projective
stabilizer of a rank-r formula contain an elementary abelian
subgroup of rank h after removal of common scalars, in any fixed
basis. Then r≥(h+1)³. The physical vertex labels, regarded as
characters of the subgroup after choosing a base physical vertex,
affinely span dimension h. Pick h+1 affinely independent labels.
Restrict all matrices to those coordinates, setting others to zero.
The subgroup induces the full independent diagonal phases there,
and projection commutes with the action (keep a formal support,
including zero projected weights if coincident images combine).
The exact n³ theorem applies in the smaller dimension. For an
ordinary r≤n^(τ+o(1)) family this bounds the rank of every such
one-basis diagonal symmetry subgroup by n^(τ/3+o(1)).
For the special independent-phase partition model, the stronger
bound h+1≤r/n² instead follows directly from (1).

## Cyclic products of any fixed length

The same argument applies to the m-factor trace tensor
tr(A_1⋯A_m), with rank meaning the number of pure m-factor tensors, not
bilinear multiplication count when m>3. It gives the sum of ranks
of the full-character charts under common cyclic diagonal phases
of order L≥2^m−1. Use coefficients

    (1,2,4,...,2^{m−2}, −(2^{m−1}−1)).

Their sum is zero. Every nonempty proper subset has a different
nonzero sum modulo L: without the last coefficient the sums are
1,...,2^{m−1}−1; with it they are their negatives. For a class
assignment the coefficient on that class tells exactly which
positions it occupies. The only collision is the allconstant
assignment, whose chart is the direct sum of the class-square
trace tensors. The auxiliary form is a linear combination of
edge weights because the coefficients sum to zero. Differences
of active charts therefore lie in the same stabilizer annihilator
as before. With all singleton classes, the exact constrained
rank is n^m. This is a result about specified cyclic tensor
products, not a change to any unrestricted FMM exponent.
