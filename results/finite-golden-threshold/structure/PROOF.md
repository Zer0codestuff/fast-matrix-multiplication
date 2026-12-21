# The true finite zero boundary and rank jump below the weighted golden threshold

Let Z_N be the largest equal size k for which ordinary N-square
multiplication vanishes on some three k-dimensional retained linear
subspaces (two inputs and dual output). Let R_N(k) be the minimum
exact rank at those dimensions. All statements hold over every
fixed field. Put τ=(√5−1)/2, q=floor(τN), and r=τN−q.

First, across **all** sizes,

    Z_N = τN² + N F(r) + o(N),

where the continuous piecewise-affine function is

    F(r) = max( -r, -2τ(1-r), min(1-τ-r, τ(2r-1)) ).

It has breakpoints τ/√5, 1/√5 and (1+τ)/√5.

Second, in either phase below the conclusion improves from o(N)
error to an **exact** eventual finite threshold. Take r in any
fixed compact subinterval of one of the two open ranges:

    0 < r < τ/√5:       Z_N = N q;
    1/√5 < r < τ:       Z_N = (N-1)(q+1).

The two open ranges have combined length 1/√5, hence contain
that asymptotic fraction of the irrational rotation phases.
Statements uniform on fixed closed subintervals need not be
uniform arbitrarily close to their endpoints.

In each such phase set δ=k−Z_N. If δ>0 and δ=O(N), then

    log_N R_N(k) = (1 + (log_N δ)/4)² + o(1).

In particular R_N(Z_N+1)=N^{1+o(1)} at a positive-density set
of square sizes, even though Z_N is below τN² by Θ(N) there.
The proof supplies lower bounds for arbitrary oblique retained
spaces and exact coordinate upper algorithms. This is not a new
bound on unrestricted ordinary square rank, nor a classification
of the exact finite threshold in the two other rotation phases.

## 1. Completing a graph near the weighted boundary

By the simultaneous radix torus, exact zero is equivalent to a
triangle-free graph with the exact retained pair counts. An
arbitrary exact decomposition also bounds asymptotic rank of its
pivot triangle mask. For both statements see the
[golden boundary proof and appendix](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/golden/PROOF.md).

We will use in addition a structural completion statement. Suppose
a sequence of tripartite graphs on three N-element parts has every
pair count at least τN²−O(N) and its maximum book has o(N) triangles.
A book is the set of triangles sharing an edge. Then there is a graph
T of the following form such that the original graph has only o(N)
edges outside T. In particular each original pair count is at most
the corresponding T count plus o(N).

Choose the unsplit orientation X. Split Y and Z into Y1,Y0 and Z1,Z0,
with sizes y=|Y1| and z=|Z1|. All normal X vertices meet exactly Y1
and Z1. A bounded number u of exceptional X vertices meet all Y and
no Z; a bounded number v meet all Z and no Y. Between Y and Z use
all pairs except Y1×Z1. Thus T is triangle-free and has capacities

    (N-u-v)y+Nu,     (N-u-v)z+Nv,     N²-yz.

Here y,z=τN+O(1); the constants along a contradiction subsequence
can be taken independently of N.

To prove completion, the small book condition first gives o(N³)
triangles. The triangle removal lemma and the [tripartite cyclic
criterion](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf)
give limiting pair densities exactly τ: along any subsequence
with one strictly larger limiting density and the other two at
least τ, all three strict cyclic inequalities would hold even
after removal. The weighted critical-C5 stability proof yields an
o(N²)-fit to the ordinary C5 template by editing both ways.
Take its old core with uniformly o(N) incident misses, then classify
the other vertices as good or bad by testing their old-core
neighborhoods against the ordinary types with a small fixed
tolerance. This is exactly the construction in
[the book proof, §2](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/golden/PROOF.md).
In particular no good--good forbidden edge survives. Each bad
vertex has a deficit of at least cN to the old core in the weighted
degree score; for a one-sided X vertex this follows from the
strict gap 2τ²−τ. Contributions to noncore vertices are o(N)
per bad vertex. If L is the total number of edits to the final
ordinary C5 template, and b the number of bad vertices, the
normalized weighted deficit is at least c'(L+bN)/N² for a
fixed c'>0: missing good--good edges and bad--old-core
deficits are disjoint, and L is at most the number of missing
good--good edges plus 2Nb.

The oriented cyclic margin of the original graph is at least
−O(1/N), since each density is at least τ−O(1/N). Expanding it
against that template as before gives

    -O(1/N) ≤ margin ≤ -c'(L+bN)/N² + (L/N²)².

Because L=o(N²), this implies **L=O(N) and b=O(1)**. Now, for
each bad vertex ignore its o(N) old-core neighbors in groups
where it has only o(N) degree. The remaining support must be
independent in the template graph of the other two parts:
if there is a neighbor in an incompatible group, its old-core
row has only o(N) misses and the corresponding edge cannot have
more than o(N) common neighbors. Thus the only possibilities
for a bad Y or Z vertex are its two usual types; a bad X vertex
fits its ordinary type, an all-Y support, or an all-Z support.
Assign those types, retaining the label of every good vertex.
The bad vertices' forbidden incidences to the old core or the
o(N) other noncore vertices are only o(N) in total, since
b=O(1). The good--good forbidden incidence set is empty.
Completing all allowed edges gives exactly T as above; this
does not assert that one can complete T by edge additions alone.
The two incident lower capacities force y,z≥τN−O(1); the YZ
capacity gives yz≤τ²N²+O(N), hence y,z≤τN+O(1). This proves
completion. All subsequence uses follow from compactness of the
density triples and the bounded weighted cores in the prior proof.

## 2. Finite exceptional vertices and the four affine pieces

The ordinary C5 with rounded group sizes gives Z_N≥τN²−O(N).
Every extremizer for Z_N is triangle-free, so §1 applies.
Conversely every graph T of its stated form yields a literal
zero at the minimum of its three capacities.

Write y=q+i,z=q+j and m=u+v. The three capacity excesses
over τN², divided by N, are, up to O(1/N),

    i+u-r-τm,     j+v-r-τm,     τ(2r-i-j).

Let l=i+j. The best smaller incident value is
floor((l+m)/2)−r−τm. At fixed p=floor((l+m)/2), we may use
the smaller possible l=2p−m, improving the third capacity.
Thus the normalized excess optimum is

    max_{m≥0, p integer} min(p-r-τm, τ(2r-2p+m)).

If m≥2, decreasing m by 2 and p by 1 leaves the second
expression unchanged and strictly increases the first (by
2τ−1). Hence one need only consider m=0,1. For m=0 the only
undominated p are 0 and 1, giving −r and −2τ(1−r).
For m=1, p≤0 or p≥2 gives at most −τ, strictly below
the whole m=0 envelope, whose worst point is −2τ/√5.
The remaining tent is m=p=1. This gives F(r) exactly, and
the claimed breaks by solving the three intersections.
Each candidate is realized with bounded integer i,j,u,v for
sufficiently large N. Completion gives the reverse bound
up to o(N), so the first-order expansion follows uniformly.

The optimum is rigid in the two ranges in the statement.
In the first range m=p=0 and l=0, and incident balance
forces i=j=0. In the second range m=p=1 and l=1, and with
u=1,v=0 incident balance forces i=0,j=1; reversing Y and Z
covers the alternative. Here is why no apparently equivalent
integer pattern was missed. In these intervals the winning
candidate's first (incident) bound is strictly limiting; any
increase of m by 2 at fixed second bound strictly reduces
that optimum. The three m=0/1 candidate tents are separated
away from the listed breakpoints. For each winning candidate,
using l=2p−m+1 decreases the YZ normalized capacity by τ,
strictly more than its existing slack above the incident
minimum. In the first interval that slack is √5 r<τ;
in the second it is √5 r−1<τ²<τ. Increasing the imbalance
of the two integer incident counts loses at least one
normalized unit. All these gaps are uniform on each specified
compact subinterval. Thus any template sequence achieving
F(r)−o(1) must use exactly these choices eventually.

## 3. Exact finite thresholds and rank above them

Denote by Q_N the claimed exact threshold, namely Nq in the
first phase or (N−1)(q+1) in the second. The stated templates
attain Q_N: the two incident capacities in the first phase
equal Q_N; in the second they are Q_N+1,Q_N, and the YZ
capacity exceeds both for sufficiently large N.

Let k=Q_N+δ, where δ>0 is integer and δ=o(N). We claim that
there are Ω(δ) edges of codegree at least N/log N for any graph
whose three counts equal k. Otherwise take a sequence with
H=o(δ) such edges and delete them. The remaining graph G has
maximum book o(N), its counts are still at least k−H, and
its density window is τ−O(1/N). Apply §1. It is dominated
up to o(N) by a completed template that must be optimal in
the first-order profile; by §2 that is the exact template
of the specified phase. Denote it T.

In G the total missing allowed edges of each of XY and XZ is
o(N): its cardinality is at least Q_N+δ−H, its T capacity is
Q_N or Q_N+1, and G has only o(N) forbidden edges in total
relative to T. For YZ the missing allowed edge count is at
most (s(r)+o(1))N, with s(r)=√5r in the first phase and
s(r)=√5r−1 in the second. These formulas follow by expanding
the exact capacities; the error is bounded in integer units
for the specified templates. Now every forbidden edge of T
would create a linear-size book in G:
- for ordinary X--Y0 use Z1; for ordinary X--Z0 use Y1.
  These groups have τN+O(1) sites, and the applicable XY/XZ
  misses total o(N), while YZ misses at most (s(r)+o(1))N.
- for Y1--Z1 the common neighbors are the normal X vertices
  minus o(N) incident misses.
- for the one Y-only X exception in the second phase, an edge
  to any Z would share common neighbors in Y0. Its size is
  τ²N+O(1); the total XY misses are o(N) and
  s(r)<τ² away from its endpoint. If the Z-only orientation
  was chosen, use Z0 for the symmetric check.

All these books have Ω(N) size in the fixed compact interval.
As G has none, G is a subgraph of T. One of its counts is then
at most Q_N, contrary to k−H>Q_N. This proves the heavy-edge
claim, including δ=1. It proves Q_N is the actual exact zero
threshold: larger dimensions cannot vanish because one can
restrict them further to Q_N+1.

For δ=O(N) and any subsequence with δ/N bounded below,
the Ω(N) book count follows more directly from §1–2: after
deleting o(N) marked edges the completed zero-capacity template
would have minima at least Q_N+δ−o(N), contradicting F(r).
Thus throughout the stated window there are Ω(δ) heavy edges.
A single pair contains a third of them, and their codegrees
are at least N/log N. Use the same-type semidirect untwisting
and one-bank balanced shape bound of
[the retained-rank proof](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/discrete/PROOF.md).
The logarithmic losses are o(1), so the lower exponent is
(1+(log_N δ)/4)².

For the upper, start at the exact template T. Each of the three
pairs lacks at most δ edges to meet k, after deleting any excess.
Every orientation has a missing block of two macroscopic sides
(using the normal X vertices for either X pair). Add the necessary
new edges in a balanced coordinate crop of side ceil(√δ).
Telescoping three differences of the trilinear product gives
three restrictions of ordinary <N,ceil(√δ),ceil(√δ)>, over any
field and with exact arithmetic. Applying the
[known rectangular rate](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf)
gives the matching exponent. Neither this conclusion nor §2
uses the finite census to infer its infinite proof.

## Prior art and verification

[Bondy et al.](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf)
gave the weighted cyclic criterion and the five-cycle template.
[Trybuła](https://doi.org/10.4064/am-5-4-321-332) and
[Savage](https://doi.org/10.1080/00029890.1994.11996968)
treated the corresponding cyclic dice probabilities (including
finite examples). [Baber, Johnson and Talbot](https://arxiv.org/abs/0910.1237)
studied the weighted minimum triangle density. The statements
here concern integer subspace dimensions, their first-order
threshold correction, exact finite thresholds in the specified
rotation phases, and the corresponding rank exponent.
For the structural proof, triangle removal can be supplied by
[Fox](https://arxiv.org/abs/1006.1300); the tensor step also
uses [Li's untwisting](https://arxiv.org/html/2611.04175v1).
We have not found this precise discrete threshold/rank law
in those primary sources and make no absolute bibliographic
priority claim.

Use the manifest and replay commands in the package README.
