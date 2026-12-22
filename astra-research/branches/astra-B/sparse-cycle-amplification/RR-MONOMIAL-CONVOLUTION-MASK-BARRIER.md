# A mask barrier for one monomial additive encoding (not a tensor rank lower)

Let \(G\) be a balanced D-regular prescribed output mask with N
vertices per side and \(D<N/2\). Consider representing the two
physical endpoint sets by injective labels \(a_i,b_j\) in one
abelian group, multiplying the corresponding monomial arrays,
and reading all prescribed outputs by arbitrary linear combination
of the product's coefficient buckets. At width one, a requested
monomial \(A_iB_j\) requires a unique bucket among all ordered
input pairs: every coefficient bucket carries exactly the set
of monomials with its sum, each monomial occurs in only that
one bucket, and none of the other monomials is part of the one
wanted output. A nonzero scalar weight on monomials does not
change this inference. At width two the same obstruction follows
by restricting to lane zero (and requiring injective labels for
that lane). Assume that the multiplication computes all occupied
coefficient buckets, as in a full additive-convolution wrapper.

Then the number U of occupied sums satisfies the exact bound
\[
           U\ \ge\ ND+
                 \big(ND(N-D)(N-2D)\big)^{1/3}.
\]
Thus for \(D=o(N)\) the occupied bucket surplus above E is
\(\Omega(ND^{1/3})\). For the affine example this is
\(\Omega(Q^{7/3})\), already larger than the global
lower-bound surplus \(3Q^2-O(Q^{3/2})\). It rules out a
particular monomial encoding route to an \(E+O(N)\) algorithm.
It does not rule out general tensor decompositions, computation
of only selected convolution coefficients, multiple concurrent
encodings over different groups, or any of the existing
masked bank/tape upper bounds.

**Proof.** Let S be the occupied sums of unrequested endpoint
pairs. The E requested sums are distinct and disjoint from S.
For any requested sum \(a+b\), select \(b'\) so \((a,b')\) is
unrequested; there are \(N-D\) choices. For each such \(b'\),
there are at least \(N-2D\) choices of \(a'\) such that both
\((a',b')\) and \((a',b)\) are unrequested. Then
\[
       a+b=(a+b')-(a'+b')+(a'+b),
       \qquad (a+b',a'+b',a'+b)\in S^3 .
\]
For the fixed a,b the first and last sums recover \(b'\) and
\(a'\), so every triple is distinct. Triples for distinct
requested sums are disjoint because they reconstruct the sum.
Thus \(|S|^3\ge E(N-D)(N-2D)\). This elementary three-path
count is a restricted-sumset argument, not a proof of
absolute novelty on additive graph encodings.

A dense direct encoding cannot evade this by letting two
physical rows share a label at width one: by right-column
regularity, any incident output for one would then collide
with the same column at the other. The same holds for columns.
We explicitly exclude transform methods with several monomial
copies per physical input; their output coefficients can be
combined to cancel unwanted products and no unique-bucket
claim is made there.

## Several encodings and a joint linear decoder

The same obstacle survives any fixed number \(k\) of full
monomial convolution encodings even if the decoder uses all
their coefficients jointly. For encoding i assume every
physical endpoint is assigned one monomial with nonzero
scalar multiplier. The labels, coefficient fields, and
weights need not be the same across encodings (for a joint
rank statement use a common coefficient field). Discarding
the variables of all but one lane reduces width two to this
case; assume each encoding still has one monomial per
physical variable on the retained lane.

In the measurement matrix from the full list of physical
bilinear monomials to the coefficient arrays, each column
has support at most k. Let b be the rank of the columns
of the unrequested pairs, and count bins **separately**
between encodings. Choose b of those columns spanning them.
The union of their supports contains every occupied bad bin
and has size at most kb. Requested monomial columns must be
linearly independent modulo the unwanted column span,
since a linear decoder sends them to independent output units
and all unwanted columns to zero. Consequently the measurement
rank is at least \(E+b\) and its occupied bins number at
least \(E+b\). At least \(E-(k-1)b\) bins are **fresh**,
meaning no unwanted pair maps there. Neither uniqueness
among requested pairs nor absence of requested collisions is
required for these fresh bins.

Write \(g_i\) for the fresh-bin count and \(s_i\) for the
bad-bin count in encoding i. Each fresh bin can be assigned
a representative requested pair. The earlier three-path
count gives \(s_i^3\ge g_i(N-D)(N-2D)\) because no
unrequested pair shares the bin; collisions among requested
representatives are immaterial after choosing one per bin.
Summing and using \(\sum_i |S_i|^3\le k b^3\) proves
\[
             kb^3\ge (E-(k-1)b)(N-D)(N-2D).
\]
Indeed projection of the bad-column space onto *one* encoding
has dimension exactly \(s_i\): its columns in that projection
are nonzero multiples of a coordinate vector for every hit
bad bin. Thus \(s_i\le b\), stronger than the total support
bound when cubing and adding. For fixed k and \(D=o(N)\)
this gives \(b=\Omega_k(ND^{1/3})\): either
\((k-1)b\ge E/2\), or use \(E/2\) on the cubic right-hand
side. Moreover if one wants \(b=O(N)\) with k variable, the
inequality forces \(k=\Omega(D)\), not just an unbounded
number of encodings. Every bilinear circuit computing the
**full measurement** has rank at least its output flattening
rank \(E+b\), even if shared products are allowed across the
encodings. This bound does not apply to a circuit computing
only selected coefficients or to multiple monomial copies
per physical variable within an individual encoding.

## If each encoding can omit arbitrary physical vertices

For the affine graph on \(N=Q^2\) vertices per side, allow
each encoding to have any active endpoint sets of sizes \(a_i,b_i\),
annihilating all other variables. The same measurement-rank and
fresh-bin reasoning remains valid. The local three-path
inequality is now
\[
 (s_i)^3\ge g_i(b_i-Q)_+(a_i-2Q)_+.
\]
If one active side is at most \(4Q\), or their product is at
most \(Q^3\), then affine spectral mixing bounds the number
of requested edges in this active rectangle by \(O(Q^2)\).
Otherwise, putting \(P_i=a_i b_i\), the paths give
\(g_i\le4b^3/P_i\) (where b is the bad-column **rank** as above),
and mixing gives \(g_i\le2P_i/Q\). Their minimum is at most
\(\sqrt{8 b^3/Q}\). Combining over encodings,
\[
                 Q^3-(k-1)b
                    \le k\,O\big(Q^2+b^{3/2}/\sqrt Q\big).
\]
Thus even allowing arbitrary per-encoding endpoint deletions,
the near-\(Q^3+O(Q^2)\) rank target within the full-convolution
wrapper would need \(k=\Omega(\sqrt Q)\) encodings. Full
physical participation at every encoding gives the stronger
\(k=\Omega(Q)\) just proved. These are restrictions on an
attempted wrapper, not on all sparse affine multiplication
circuits.
