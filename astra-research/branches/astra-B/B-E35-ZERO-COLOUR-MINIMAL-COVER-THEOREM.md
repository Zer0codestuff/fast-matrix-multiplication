# The opposite-half chart is the unique minimum-codimension way to erase the distinct-arc core

Work over Q or C. On each arc in each phase independently,
allow a linear subspace of its signed 2×2 colour matrix
space, of dimension at least two. This includes arbitrary
rational oblique two-planes, not just the previously tested
coordinate or half-colour masks. Suppose every trilinear
trace on an ordered triple of distinct names vanishes
identically, with m≥5 names. The assumptions concern
only the distinct-arc core: no tensor-rank lower bound
for general matrix multiplication follows.

**Theorem.** The total codimension is at least 4m(m−1).
At equality, after a single cyclic leg permutation, one
whole leg is unrestricted. The other two legs are precisely
an image-in-line condition and the opposite kernel-contains-
line condition, with a choice of one line on each shared
vertex. Up to independent vertex basis changes this is the
uniform opposite-half chart. At cost 4m(m−1)+1 the only
possibility is that same chart with an arbitrary single
hyperplane cut on one arc of the unrestricted leg.

## Local dimensions and the equality condition

Let X,Y,Z be trace-adjacent subspaces of M_2, all dimension
at least two. If two have dimension at least three, rotate
them into X,Y. A dimension-3 subspace contains an invertible
matrix: otherwise take a nonzero rank-one matrix to the
first matrix unit by independent left/right bases. In an
all-singular subspace the entries a_22 vanish by det(E_11+tA),
and a_12 a_21 vanishes. The projected off-diagonal subspace
then lies on one axis, and the original dimension is at most
two. Thus X contains an invertible matrix and span(XY)
contains a linear copy of Y, dimension≥3. Its trace
annihilator has dimension≤1, impossible for Z.

Consequently any zero face costs codimension at least
four, and at exactly four it has dimensions (4,2,2)
in some cyclic order. If X is full, the perfect trace
pairing says YZ=0 product by product. The common linear span
of images of Z is a nonzero line, since otherwise Y=0.
Every Y matrix annihilates this line and every Z matrix maps
into it. The prescribed dimensions make the two spaces equal
to the entire indicated kernel- or image-restricted plane.
A two-plane cannot satisfy both kinds of requirement (even
with different lines): their intersection has dimension one.

## Global equality and sharp first excess

Every oriented arc-phase occurs in exactly m−2 distinct
ordered faces, hence summing the local lower bound proves
the codimension lower bound. At equality each face has one
full leg and two half legs. The full indicators satisfy
f(i,j)+g(j,k)+h(k,i)=1. The preceding Boolean potential
classification applies over the complete off-diagonal graph:
(a) one full leg globally, (b) a shared-vertex split,
or (c) a nonstar phase plus two star arms.

Case (b) is impossible. Suppose f and g share j and h=0.
Fix an arc of C, with endpoints i,k missing at least one
selected j from each class; possible for m≥5. When j lies
in one class C is forced to be an image plane, and when
it lies in the other C must be a kernel plane. Case (c) is
impossible in the same way: take distinct nonstar i,k;
choose the third name j equal to x or to another nonstar
name. The C arc is half in both faces, but the full phase
swaps between B and A. This proves only (a) remains.

For (a), the incident constraints across a fixed shared
vertex force the same line whenever the two other labels
differ. The bipartite graph on those two copies of the
remaining names with diagonal edges deleted is connected,
so the line depends only on the shared vertex. Independent
basis changes at each such vertex send its line to the
fixed line used by the wide opposite-half construction.

If the global cost is minimum+1, parity forces at least
one dimension-3 arc. No two such arcs can lie in the same
face, by the local dimension obstruction. Each dimension-3
arc costs at least one excess in every face it occupies.
Since the sum of face excesses is exactly m−2, there is
exactly one dimension-3 arc; all its faces have dimensions
(3,2,2), and all other faces are good (4,2,2).
Temporarily labeling this one arc as full again gives a
Boolean cover. The same exclusions of (b),(c) use two
good faces: in (b) choose one j of each class and take
i,k from the at-least-three remaining labels, avoiding
the one endpoint forbidden by the exceptional arc. In
(c) choose j=x and a nonstar j', then choose i,k from the
at-least-three remaining nonstar labels, avoiding the one
forbidden endpoint. Every kernel/image contradiction still
holds. Thus (a), and the exceptional arc sits in its full
leg. Removing one face incidence from the line-propagation
graph removes at most one edge on any fixed shared vertex.
For m≥5 that bipartite graph remains connected; hence the
same shared-vertex lines still work. Conversely, restricting
one unrestricted arc by any hyperplane clearly preserves
zero trace. This proves the sharp +1 characterization.

Finite discrete cross-check: certify_E35_zero_colour_minimal_cover.py
enumerates Boolean potentials for m=5,6,7 and checks the
logical image/kernel consistency along all good faces,
including one temporarily hidden full-arc incidence.

## Stability for m≥10: all budgets through minimum+(m−3)

In this wider window the conclusion is again rigid: one
phase survives as the unique full-containing leg, every
one of its arcs may be independently restricted, with
total added codimension q, and the other phases are
exactly the same shared-vertex image/kernel chart.

Let r be the number of dimension-3 arc-planes and F the
number of full arcs across all phases. No face can contain
two 3-planes, so all their incidences charge at least one
excess, giving r≤q. Put h=m(m−1)−F≥0; the codimension
sum counts q=2h−r, hence h≤q.

The key extra combinatorial obstruction concerns full arcs
in two neighboring phases. Given full A(i,j) and full
B(j',k), at least one of i=k, j=k, or j'=i must occur.
Indeed if all three are absent, the valid face (i,j,k)
makes C(k,i) a common-image plane, and the valid face
(i,j',k) makes the same C arc a common-kernel plane.
Both faces contain an unrestricted matrix, so their two
other planes must have dimension two. If j=j' there are
two full phases on the same face, even more directly
impossible. The obstruction holds cyclically and uses
no minimum-count assumption.

For any fixed full B(p,q), the possible full A arcs
therefore lie in rows p,q or in column q: at most 3m−4
off-diagonal arcs. So if at least two phases contain any
full arc, each such phase has size≤3m−4, whence
F≤9m−12 and h≥m²−10m+12. For m≥10 this exceeds m−3.
But h≤q≤m−3, contradiction. No full phase at all is
also impossible since then h=m(m−1)>q.

Now a 3-plane in another phase would forbid every one
of the m−2 incident arcs from being full in the dominant
phase, whereas h≤m−3. Thus each non-dominant arc is a
2-plane, and each occurs in a good face. At each shared
vertex, its line propagation graph is K_{m−1,m−1}
minus the matching of equal labels, further missing at
most h≤m−3 edges. This remains connected. In fact any
two row vertices had m−3 common neighbors. If no common
neighbor remains, then h=m−3 and every deletion hit one
of these two rows. All other rows are intact, and each
of the two rows retains at least one edge. Since at least
two intact rows are available, each of the two rows shares
a neighbor with an intact row and all intact rows share
neighbors. Column vertices still have positive degree
because their original degree is m−2. This proves line
propagation and the characterization. An arbitrary set of
added restrictions within the one dominant leg attains
every such excess simply by preserving the zero trace.

In particular, changing which leg is unrestricted on
genuinely interacting faces cannot be achieved by a small
local redistribution of half-colour cuts. This statement
is about independent arc subspaces, not about arbitrary
coupled-coordinate rank algorithms.

## Sharp stability threshold: min+(m−2) stable, a new chart at min+(m−1)

Keep m≥10. The full-phase obstruction still guarantees only
one dominant full phase up to q=m−2. If a 3-plane were in
another phase, its m−2 incident arcs in the dominant phase
would all have dimension two (a second 3-plane in the face
is impossible). Hence h≥m−2, so h=q=r=m−2. Those m−2
forced 2-planes exhaust every missing full arc, and no
dominant 3-plane is left. A second non-dominant 3-plane is
impossible: if in the same phase, its forced dominant
nonfull arcs are in a different row or in the same row
but omit a different index; if in the other phase, it
forces a column. Neither forced set can fit the first
row-minus-one forced set (m−2≥2). Thus r≤1, contradicting
r=m−2. Accordingly all non-dominant arc spaces are 2.

For h≤m−3, prior connectivity applies. If h=m−2 then
q=r=m−2 and every missing full arc is a 3-plane in the
dominant phase. At each shared vertex a crown graph
K_{m−1,m−1} minus equal-label edges has lost ≤m−2 edges.
It is connected, or just one isolated vertex is removed.
To see this, if there is no isolation, take two rows
without a common neighbor. Erasing all their m−3 original
common neighbors used at least m−3 deletions incident to
those two rows, so at most one other row is non-intact.
Each of the two rows has a neighbor and thus shares a
neighbor with one of the intact rows, of which there are
at least two. Every remaining row connects by the same
argument, and no column is isolated. If a vertex *is*
isolated, all m−2 deletions hit it and the rest of the
graph is connected.

An isolated half-plane still has the prescribed line.
For instance with B dominant and C(k,i) already the
full kernel-plane of line u_i, a nonzero row w annihilating
u_i gives C=v w for arbitrary v. If A(i,j) had any colour
matrix with wA nonzero, the zero trace for this face
would require (wA)B=0 for every B in the 3-plane on the
missing-full arc j→k. A 3-plane cannot sit in that
two-dimensional kernel condition. Thus wA=0 and the
isolated A space is the very same image-plane. The isolated
C case is the dual statement. This covers the threshold.

It is sharp. With B dominant, fix a single J-vertex j0
and a line L on the J colour space. Change all m−1 B arcs
leaving j0 to the image-plane of L (two cuts each). Enlarge
all m−1 A arcs entering j0 to the hyperplane defined by
A(u) in the I image line u_i for every u in L (gaining one
dimension each). Leave the C kernel-plane unchanged.
On any affected face C A B=0 because B maps into L,
A maps L into u_i, and C annihilates u_i. All other faces
retain the old chart. The cost is exactly minimum+(m−1),
and the resulting 3-planes are in a non-dominant phase,
so it is not gauge-equivalent to adding cuts only in the
original unrestricted phase. This gives a precise next
chart to investigate physically rather than a larger
unstructured scan.

## Minimum itself allows nonzero one-dimensional spaces

The minimum and its equality description continue to hold
if a colour space is allowed to be one-dimensional, as
long as no arc space is zero. In a face whose dimensions
sum to at least eight, an occurring line would force the
other two dimensions to be at least three and four
(or both four). A full leg says the adjacent product
must vanish. Multiplication on the appropriate side by
a fixed nonzero matrix from the line has annihilator
dimension two if that matrix has rank one, or zero if it
is invertible. It cannot annihilate the other 3-space.
Consequently no local equality face contains a line.
The same minimum proof applies. This extension does
**not** extend the stability theorem: one may spend one
extra codimension by shrinking an already constrained
2-plane to a line, so the subsequent sharp stability
claims retain their stated dimension-at-least-two premise.
A zero arc space would instead allow another equality
type (4,4,0), so nonzero is essential to this extension.
