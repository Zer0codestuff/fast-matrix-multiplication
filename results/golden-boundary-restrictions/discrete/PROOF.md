# Discrete matrix-multiplication rank at the tripartite cyclic boundary

Let R be the smallest exact tensor rank of ordinary N-square matrix
multiplication after retaining three arbitrary linear subspaces of
respective dimensions k_XY,k_XZ,k_YZ (two inputs and dual output).
This is over any fixed field. Write r_XY=k_XY/N², and analogously, and

    M_X = r_XY*r_XZ + r_YZ - 1,

with its two cyclic rotations M_Y,M_Z. Restrict the density triple
to any fixed compact subset of (0,1)³. Define the **integer template
shortage** K to be

    min over the three choices of unsplit part and u,v ∈ {0,...,N}
       max(0, k_XY - N*u, k_XZ - N*v, k_YZ - N² + u*v),

where X denotes the chosen unsplit part. These three capacities
refer to a complete tripartite 5-cycle blow-up: edges from X only
to Y1,Z1 of sizes u,v, and all YZ except Y1×Z1.

**The exact asymptotic law.** If all three margins are nonnegative,
K=0 gives rank zero; for K>0 the least rank obeys

    log_N R = (1 + (log_N K)/4)² + o(1).

The positive-rank law also holds on a sequence below the weighted
cyclic boundary when K>0 and the largest negative margin is
o(K/N²). This conclusion includes growing ranges where weighted
triangle density alone misses a power of N. It is an ordinary
retained-subspace theorem, not a new unrestricted square exponent
or a fixed finite rank count.

In the equal-dimension case with k=ceil(τ N²), τ=(√5−1)/2,
the set of subsequential limiting rank exponents is the entire
interval [1,25/16]. The lower endpoint occurs at Fibonacci sizes
and the upper endpoint on a positive-density set of sizes. Thus at
the very first integer above the golden threshold, changing just
the square side can change the minimum rank exponent by 9/16.
This is a discrete phenomenon, not field-characteristic dependence.

## 1. A quantitative use of the large-book argument

We use the weighted C5 stability and score analysis of the two prior
notes: [the equal-density book theorem](../golden/PROOF.md)
and [the compact interior cyclic boundary](../interior/PROOF.md).
Here is the strengthened conclusion and precisely where the proof
changes. In a graph on three N-element parts, mark every edge with
at least N/log N incident triangles in the original graph (for
N≥3, natural logarithm). Write H for the number marked, and set

    S = N² max(0,-M_X,-M_Y,-M_Z).

On the fixed compact density set there is a constant c>0 such that
H+S ≥ cK for all sufficiently large N. We make no effective claim
for c. It is important that the threshold is N/log N, not a
fixed maximum book bound; the latter is unnecessary here.

Otherwise take a sequence with K>0 and H+S=o(K).
In particular H=o(N²) and S=o(N²). Delete the marked edges.
The remaining graph G has largest book o(N), hence o(N³)
triangles, and every cyclic margin is at least
−(S+3H)/N² by the elementary Lipschitz bound for the margins.
Deleting o(N²) more edges by triangle removal gives a
triangle-free sequence. On a subsequence its densities converge
to a triple in the compact interior with all three margins
nonnegative. At least one margin is zero, by Bondy's cyclic
criterion. The weighted core reduction and reverse stability
from the companion proof therefore yield C5 structure to edit
error o(N²), also in G before the triangle-removal step.

Apply the same old-core and good/bad assignments in G.
Specifically, an initial C5 edit error o(N²) gives an old core
of all but o(N) vertices with uniformly o(N) incident misses.
A discarded vertex is declared good if its old-core
neighborhood is within δN of some template type, for a fixed
small positive δ. No good--good forbidden edge survives because
it would have Θ(N) common neighbors in the old core. A bad
vertex loses Ω(N) weighted degree to the old core: its
nonvanishing neighborhood groups must fit one allowed pattern,
one-sided support in X has a strict score gap, and for every
other pattern being δN-far costs at least a fixed weighted
fraction of δN. Changing candidate type on only the o(N)
noncore vertices affects a bad vertex's score by o(N).
As in the earlier proof, the score weights (z,y,1) at final
template fractions y=u/N, z=v/N give a deficit at least c₀ L
when L is the number of edits from G to this **literal** complete
template. In particular L=o(N²). The deficit counts missing
good--good edges, plus bad--old-core deficits, minus at most
o(N) extra edges per bad vertex; every differing edge touching
a bad vertex is among at most 2N times their number.

Expanding the oriented cyclic margin of G exactly now gives

    -(S+3H)/N² ≤ M_X(G) ≤ -c₀ L/N² + (L/N²)² .

Consequently L=O(S+H). The original graph differs by at most
L+H from this literal integer template, so each of its three
positive cardinality deficits to that template is ≤L+H.
This gives K=O(S+H), a contradiction. All constants needed
in a contradiction sequence are positive at its fixed interior
limit. This proves the asserted uniform H+S≥cK without
asserting any bound on the triangle removal parameters.

## 2. Tensor lower and matching exact upper

The simultaneous radix torus produces a triangle mask with the
same integer cardinalities and asymptotic rank at most the
given exact rank. If S=0, or more generally S=o(K), the last
section gives H=Ω(K); for K>0 at least one such edge exists.
A single pair contains Ω(K) marked edges, each with at least
N/log N distinct third neighbors. Consequently Ω(N/log N)
third vertices each see Ω(K/log N) of those edges.

Apply the fixed-word-type semidirect untwisting and the one-bank
shape transfer in [the golden-book proof, §3](../golden/PROOF.md).
At every fixed N take tensor powers first. Match the link
slice isomorphisms by reordering positions of a word of fixed
type; they may act separately on the shared edge-mode space.
After untwisting, the long side has normalized log at least
1−O(loglog N/log N), and the two short sides can both be chosen
at half the normalized log of max(1,cK/log N). All loss is
o(1). Continuity of the known all-field ordinary rectangular
formula proves the stated lower. No multiplication algorithm
is assumed to respect the physical support of the original
oblique restriction.

For the upper choose an integer minimizing template in the
definition of K. Delete any excess edges, to leave a
triangle-free coordinate core. Its three remaining deficits
are at most K. When K=o(N²) and S=o(K) (or S=0), both selected
group sizes and their complements are Ω(N). Indeed on any
limiting subsequence the incident capacity constraints give
y≥r_XY, z≥r_XZ, while 1−yz≥r_YZ, and the limiting X-margin
is nonnegative. Therefore those three inequalities are tight
and y,z equal the corresponding target densities.
This supplies one macroscopic missing block in each pair.
Add each missing set of size ≤K inside a balanced square crop
of side ceil(√K) in its missing block. The product telescopes
as the sum of three restrictions of ordinary <N,s,s>, exactly.
If K is comparable to N² the full ordinary product suffices.
For uniformity over intermediate scales, argue by subsequences:
either K/N² approaches zero and the missing blocks are
macroscopic, or K/N² is bounded below and the right side of
the exponent law is 9/4+o(1). As in the golden proof the finite
ordinary shape upper is uniform up to subpower overhead by
fixed-grid padding. K=0 instead needs no correction and yields
the zero tensor. This proves the theorem.

The integer K is efficiently computable: for any integer trial
shortage h and an orientation, use the two smallest nonnegative
integers u,v with N*u≥k_XY−h and N*v≥k_XZ−h. Since the YZ
deficit increases in u,v, h is feasible exactly when
u*v ≤ N²−k_YZ+h. Binary search and the three possible
orientations compute K in O(log N) integer tests.
This is not a search for linear oblique restriction maps.

## 3. The symmetric formula and its range of exponents

For k_XY=k_XZ=k_YZ=k, a template feasibility test uses u=v
because the two minimal feasible sizes are equal. Put
q=floor(τ N), r=τ N−q. The largest zero threshold within the
template family is exactly

    k_template(N) = max(N*q, N²-(q+1)²).

For u≤q, min(N*u,N²−u²) is maximized at q, where its value
is N*q. For u≥q+1 it is maximized at q+1, where its value is
N²−(q+1)². Thus K=max(0,k−k_template). This finite template
threshold is not asserted to be the true zero threshold for
all subcritical k. For k>τ N², the compact-boundary theorem
gives the true minimum exponent from the exact integer K:

    K = k−τ N² + min(r*N, 2τ(1−r)*N+(1−r)²).

Take k=ceil(τ N²). At all sizes K=O(N), and if r is bounded
away from 0 and 1 then K=Θ(N) and the exponent is 25/16.
The set r∈[1/4,3/4] has natural density 1/2, by irrational
rotation equidistribution (the nonzero Fourier coefficients
of the orbit averages vanish by a geometric sum, and intervals
follow by continuous approximation). In fact all intermediate
exponents occur, as follows. Let N=t F_j with
t=floor(F_j^b), 0≤b<1. The Fibonacci identity
F_{j−1}−τF_j=(-τ)^j shows dist(τ N,Z)=Θ(t/F_j),
since t/F_j tends to zero and F_j τ^j tends to 1/√5.
The integer formula then gives K=Θ(t²), hence
log_N K→2b/(1+b). Varying b over [0,1) gives every value
in [0,1), and the positive-density case supplies 1.
Since f is increasing and continuous, the exponents are
exactly [1,25/16].

The same upper endpoint 25/16 holds on that positive-density
set even for k=floor(τ N²): here S=O(1) and K=Θ(N), so the
mildly subcritical extension applies. At Fibonacci N the
floor case instead gives rank zero. This separates the weighted
density threshold from the true finite multiplication threshold.

## Replay

This note uses the immutable golden-book and interior-boundary
arguments, Bondy et al.'s triangle criterion, triangle removal,
Li's untwisting, and the current published ordinary rectangular
law. It does not treat known volume or symmetry facts as new.
Run:

From the release root, run the manifest and replay commands in the main README.

The integer checker compares the optimized algorithm, full
template scan, and symmetric closed formula on independent
finite grids; checks exact Fibonacci integer phase data and
rational inequalities between the exponents; and audits
explicit coordinate telescoping witnesses. The compactness
and asymptotic rank arguments are justified in the text.
