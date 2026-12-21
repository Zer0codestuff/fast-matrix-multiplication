# Eight exact finite golden phases, covering a density-one set of sizes

For ordinary square matrix multiplication restricted to three
arbitrary equal k-dimensional linear subspaces, let Z_N be the
largest k with minimum rank zero. Set τ=(√5−1)/2, q=floor(τN),
r=τN−q and w=√5. The exact thresholds below hold for all
sufficiently large N with r in any fixed compact subinterval of
a listed row. They determine Z_N on a set of sizes of natural
density one. Near any of these thresholds, for integer δ>0
with δ=O(N), the minimum exact rank at k=Z_N+δ satisfies

    log_N R_N(k) = (1 + (log_N δ)/4)² + o(1).

In particular, truly passing the finite zero rank threshold by
one leads to rank N^{1+o(1)}. These are retained-subspace results,
not full ordinary square-rank counts.

| Open range for r | Exact Z_N |
|---|---:|
| (0, τ/w) | Nq |
| (τ/w, (2−2τ)/w) | N²−q(q+1)+2 |
| ((2−2τ)/w, 1/w) | N²−q(q+1) |
| (1/w, τ) | (N−1)(q+1) |
| (τ, (1+τ)/w) | (N−1)(q+1)+1 |
| ((1+τ)/w, (3−2τ)/w) | N²−q(q+2)+3 |
| ((3−2τ)/w, 2/w) | N²−q(q+2) |
| (2/w, 1) | N²−(q+1)² |

The density-one statement follows by equidistribution of τN:
exclude arbitrarily small neighborhoods of the finitely many
ends and cutpoints, then use the uniform result on the remaining
compact sets. The theorem does not fix thresholds along sequences
drifting arbitrarily close to a cutpoint. Their first-order
threshold is already covered by the accompanying result.

## 1. Setup common to all eight phases

This supplement uses three conclusions of
[the finite threshold and two phases](../structure/PROOF.md).
First, the true zero cutoff is τN²+N F(r)+o(N), where

    F(r)=max(-r,-2τ(1-r),min(1-τ-r,τ(2r-1))).

Second, if a graph has all three counts ≥τN²−O(N) and max book
o(N), it has only o(N) forbidden incidences outside a generalized
C5 template T, with u Y-only and v Z-only exceptional X vertices,
m=u+v=O(1), and y=q+i,z=q+j normal group sizes, i,j=O(1).
Its exact capacities are

    A=(N-m)y+Nu,    C=(N-m)z+Nv,    D=N²-yz.

Normal X connects to Y1,Z1; exceptional X has just its one
full neighborhood; allowed YZ is all but Y1×Z1.
Third, the radial torus and the heavy-books shape transfer apply
to every original rank decomposition, not just coordinate
restrictions.

Write a=i+u,b=j+v,l=i+j. If each pair count is at least
τN²+N F(r)−o(N), then for any sequence with r in a fixed
compact subinterval the limiting capacity inequalities require

    a+b=l+m,       a,b ≥ F(r)+r+τm,       τ(2r-l) ≥ F(r).

We apply the inequalities on limit subsequences, with m,i,j
fixed integers there. Any strict slack stated on a compact
interval is uniform. For an actual template and graph define
allowed missing-edge counts L_XY,L_XZ,L_YZ: subtract the actual
pair cardinalities from the corresponding template capacities,
and add the forbidden incidences in that pair. The latter total
is o(N), by setup. Thus for example

    L_XY ≤ [a-r-τm-F(r)+o(1)]N.

In each regime we will show: a graph with these first-order
counts and max book o(N) has **at least one** pair count at most
the exact integer in its row of the table. This is stronger
than an asymptotic estimate of the integer gap.

## 2. Incident bottleneck phases

In the first and fourth rows this assertion and attainment are
proved in the two-phase note. To recall the structure: the
strict incident-limited winner in row one forces m=0,l=0 and
i=j=0. In rows four and five the winner forces m=1,l=1, and
after swapping Y,Z if necessary, u=1,v=0,i=0,j=1. There is
one Y-only X vertex x*, and exact incident capacities are B+1,B
where B=(N−1)(q+1). The inequalities force both incident
allowed misses o(N), with
L_YZ≤[s(r)+o(1)]N for s(r)=wr−1. These rigid winners follow
from decreasing (m,p) by (2,1), which preserves the YZ bound
and strictly raises the incident bound; for the winner here,
an odd extra l would lower the YZ bound by τ, more than the
available slack.

In row five, s(r) is strictly between τ² and τ. No forbidden
ordinary XY or XZ edge survives, since its common template
group has τN+O(1) vertices and YZ misses at most (s(r)+o(1))N.
No forbidden Y1–Z1 edge survives since it sees the normal
X vertices apart from o(N) misses. Finally an exceptional
edge x*–Z0 would see all Y minus at most (s(r)+o(1))N misses,
and so cannot survive. An exceptional edge x*–Z1 may occur
but its presence requires at least (τ²−o(1))N missing YZ
edges between that endpoint and Y0: x* sees all Y except o(N).
Two distinct exceptional endpoints would therefore require
(2τ²−o(1))N distinct missing YZ edges, impossible because
s(r)<τ<2τ². Consequently the XZ count is at most B+1.

B+1 is attainable: starting from the generalized template,
add x*–z1 for one z1∈Z1 and delete all its Y0 neighbors.
Since z1 now has no Y neighbors, no triangle is introduced.
Its required YZ deletions number |Y0|=(τ²+o(1))N; the slack
(s(r)+o(1))N is strictly larger. Both incident counts attain
B+1 and YZ can be trimmed to match. This accounts for the
one-unit change at r=τ, with otherwise identical first-order
behavior.

## 3. YZ bottleneck phases

In rows two and three F=τ(2r−1). We must have l≤1. If l≤0,
even m have incident upper at most −r (compare m=0), and odd
m at most 1−r−τ−1=−r−τ (compare m=1).
Both are strictly below F here. Thus l=1. Even m have
incident upper at most −r and are likewise excluded.
For odd m we need

    ceil(wr+τ(m−1)) ≤ (m+1)/2.

Away from cutpoints m=1 is feasible, m=3 is feasible exactly
in row two, and m≥5 impossible. Indeed m=5 would require
wr+4τ≤3, but r>τ/w gives wr+4τ>5τ>3;
each further increment of m by 2 increases left threshold
2τ>1. For the feasible m the ceiling equals (m+1)/2, so
a=b=(m+1)/2. As 0≤u≤m this permits exactly

    (m+1)/2−m ≤ i ≤ (m+1)/2,   j=1−i.

The maximum YZ capacity is therefore N²−q(q+1) for m=1
and N²−q(q+1)+2 for m=3. Turning both incident inequalities
into equal integers is possible because their first-order
slacks are strictly positive in the relevant compact region.
The total allowed missing incident edges, divided by N, is
at most 2[(m+1)/2−wr−τ(m−1)]+o(1). For m=1 that is at
most 2(1−τ)+o(1)<1, and the bound only decreases with m.
A forbidden Y1–Z1 edge would have N−m common normal-X
template neighbors minus these misses, hence a linear book.
Thus it cannot occur and actual YZ is bounded by its exact
template capacity. Taking the extreme i splitting just
displayed attains the YZ capacity in a triangle-free graph.

In rows six through eight F=2τ(r−1). We similarly must have
l≤2. If l≤1, even m are dominated by m=0 with incident at most
−r, and odd m by m=1 with incident at most 1−τ−r.
Both are strictly worse in this region. Hence l=2 and the
odd choices of m are still excluded by the latter bound.
For even m the feasibility condition is

    ceil(wr+τ(m−2)) ≤ (m+2)/2.

Here m=0 always, m=2 exactly below r=2/w, m=4 exactly below
r=(3−2τ)/w, and m≥6 impossible. For m=6 the argument is
wr+4τ>1+5τ>4, and again the successive threshold increase
is greater than one. The ceiling equals (m+2)/2 for each
feasible m, so a=b=(m+2)/2. Then

    (m+2)/2−m ≤ i ≤ (m+2)/2,   j=2−i.

Put D0=N²−q(q+2). The maximum YZ capacities for m=0,2,4
are respectively D0−1,D0,D0+3, since in these ranges the
minimum i(2−i) is 1,0,−3. Again each extreme is attained by
some complete triangle-free template with both incident counts
at least its YZ capacity for sufficiently large N.

It remains to check exact overshoot by forbidden YZ edges.
For m≥2, the total allowed incident misses divided by N
are at most 2[(m+2)/2−wr−τ(m−2)]+o(1). This is at most
2(1−τ)+o(1)<1, using wr>1+τ, and decreases in m.
Hence a forbidden Y1–Z1 edge would have a linear book and
cannot survive. For m=0, each of the individual incident
misses is at most (g+o(1))N, g=w(1−r)≤τ. A forbidden
edge requires combined missing X neighbors at its two
endpoints at least (1−o(1))N. Two such forbidden edges
with disjoint endpoints require (2−o(1))N combined
misses, more than 2τN+o(N). If shared at one endpoint
one must count that endpoint twice, giving at most
3τN+o(N)<2N, also impossible. Thus at most one forbidden
YZ edge can survive when m=0, capping its actual YZ count
by D0, which does not beat either available m>0 template.
If m=0 is the only choice, r>2/w and 2g<1.
Then even a single forbidden YZ edge has a linear book,
so the exact upper there is D0−1. This gives the remaining
three rows. The reasoning uses the total missing counts
from the actual graph, independent of which adjacent edges
were removed.

## 4. From exact capacity to the rank jump

Let Q_N be the corresponding row of the table. If δ>0 is
integer and δ=o(N), suppose a graph with k=Q_N+δ in each pair
has only o(δ) marked edges of codegree ≥N/log N. Delete these
edges. The cleaned graph has max book o(N), each of its pair
counts exceeds Q_N, and all three have the same first-order
lower bound τN²+NF(r)−o(N). The preceding phase analysis says
some actual count is at most Q_N, contradiction. Uniformly
there are thus Ω(δ) marks, some one pair carries Ω(δ), and
each has ≥N/log N third vertices. If δ=O(N) but δ/N is
bounded below on a subsequence, generalized completion and
the leading function F already give the same contradiction
after deleting o(N) marks. This proves the Ω(δ) heavy-edge
bound and exact impossibility of rank zero at Q_N+1.
Triangle-free constructions above give Z_N=Q_N, since any
higher zero restriction could be further restricted to Q_N+1.

The long side and opposite mask size in the fixed-N semidirect
type extraction then lose at most polylogarithmic factors in N on both sides. The resulting rank lower is
(1+(log_N δ)/4)² in the normalized exponent, by the
[proved shape transfer](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/discrete/PROOF.md).
For upper bounds, in every constructed zero template all
three pairs have a macroscopic missing rectangle; use only
normal X for incident rectangles in exceptional templates.
The one-edge alteration in row five and the trimming cannot
remove those rectangles. Place the three deficits, at most δ
each, in balanced square crops there and telescope the three
differences starting with the zero product. Each is an
exact restriction of <N,ceil(√δ),ceil(√δ)>, giving the
matching exponent by the known ordinary rectangular law.
The actual field plays no role in the combinatorial lower or
the coordinate upper or asymptotic transfer.

## Replay and prior scope

Use the manifest and replay commands in the package README.

The exact arithmetic verifies the constrained phase envelopes,
integer witness capacities, and unit/degree margins. The theorem
uses the earlier C5 stability/degree debt and finite integer
counts, not a claim that an arbitrary near-critical graph is
itself an exact template. For primary dependencies see the
[release overview](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/README.md).
