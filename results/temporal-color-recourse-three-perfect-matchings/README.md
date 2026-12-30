# The three-matching frontier for exact offline temporal color recourse

**Results.** Let a temporal coloring mean a proper coloring of each supplied
snapshot on the same vertex set, with total cost the sum of consecutive
Hamming distances. Initial colors are free, as in Adamson–Mertzios–Spirakis.
Every result below is about this combinatorial, offline model, not an online
algorithm, actual matching computation, or measured resource performance.

* With two colors and matching snapshots, lifetimes 1 and 2 have optimum
  zero. Already lifetime 3 is NP-complete for a given budget and is as
  difficult to approximate as unweighted MinUncut: in particular, no
  polynomial-time constant-factor approximation exists unless UGC fails.
  This even holds for three pairwise edge-disjoint **perfect** matchings
  whose union is a simple cubic graph.
* Hardness still holds with at most ONE edge present at each instant, from
  and back to the empty graph, with individual insertions/deletions and each
  underlying edge activated exactly once. The union can again be simple
  cubic. All optimum and approximation transfers are exact, up to a known
  constant replication factor for the perfect-matching variant.
* More generally for every fixed palette size k >= 2, the positive-cost
  MinUncut hardness persists under the natural snapshot-degree guarantee
  Delta = k-1 (so k = Delta+1), individual edge updates, a single active
  clique or subgraph thereof at a time, and at most one uninterrupted
  activation interval per underlying edge. For even k, the stronger
  three-snapshot statement holds with each snapshot partitioned into K_k's.

## 1. Prior scope and benchmark

D. Adamson, G. B. Mertzios, P. G. Spirakis, *Maintaining Bipartite Colourings
on Temporal Graphs on a Budget*, SIROCCO 2026,
https://arxiv.org/abs/2511.20338 (v1), DOI 10.1007/978-3-032-26465-7_2.
Theorem 1 proves this hardness for two snapshots consisting of paths;
the variable color is locked by a long path in one snapshot. Section 6
(page 12) explicitly leaves the approximation question for matching
snapshots open, and discusses extensions to degree+1 colors. Their general
two-color approximation is O(sqrt(log(nT))) and their fixed-component
algorithm is exact. We do not improve those general upper bounds.
Theorem 1 also records the NP-hardness and UGC-based constant-factor
hardness of MinUncut, the source of the complexity assumptions here.
Their Proposition 1 already gives a zero-cost NP-hardness result for
larger palettes; our positive-optimum approximation transfer is different.

MinUncut has input a finite simple undirected graph H; a binary label of
its vertices pays one per edge with equal endpoint labels. Denote the
minimum by U(H). The new construction below replaces long paths in a
single snapshot by two complementary occurrence families with a shared
middle family. Each original vertex is represented by a square equality
grid, and a disjoint-row/column certificate makes rounding lossless.
No optimization subroutine for MinUncut or graph matching is needed.

## 2. Three matching snapshots: equality grid

Ignore isolated vertices of H (label them arbitrarily on reconstruction).
For each v of positive degree d_v, make a rectangular bank of d_v by d_v
cells, and in each cell c make two physical vertices c^+, c^-.
Number each incident edge of v by a distinct row 1,...,d_v; the port for
that incidence is the first cell of the row.

The three supplied snapshots are E, M, L, with the following edges.

- M contains c^+ c^- for every cell.
- E contains c^- b^+ for every pair of horizontally consecutive cells
  c,b in that order. For every original edge uv, E also contains the edge
  between the two corresponding port vertices c^+, b^+.
- L contains c^- b^+ for every pair of vertically consecutive cells
  c,b in that order.

Each of E,M,L is a matching: horizontal interior plus/minus positions
are singly occupied, and a port's plus position was free in E. Vertical
positions are likewise singly occupied in L. The three edge sets are
disjoint and the union has maximum degree 3. There are 2 sum_v d_v^2
physical vertices and O(sum_v d_v^2) edges/occurrences.

A proper middle coloring sets every pair to (z_c,1-z_c). For fixed z,
the minimum cost of specifying proper E and L colors is exactly

  W(z) = number of unequal horizontal and vertical neighbors in the grids
         + number of original edges with equal port labels.

Indeed, an outer-snapshot edge with equal middle labels requires a
changed color at at least one endpoint, and exactly one suffices; an
outer edge with opposite labels needs none. These repairs are independent
within each outer matching, and E-to-M and M-to-L costs are charged
separately. A horizontal or vertical edge has equal middle labels iff
the two cell labels differ; a probe (two plus labels) iff they agree.
Thus every temporal coloring has cost >= W(z), and W(z) is achieved
for any z.

For a fixed grid, choose a majority of its d port labels (arbitrary tie
break). If b <= floor(d/2) port labels differ from the majority, pair
each minority port with a different majority port; these 2b rows are
all different. For pair number j use column j: traverse horizontally
from the first row's port to this column, vertically to the other row,
then horizontally back to its port. These are paths in the equality
grid, not a graph-optimization computation. Horizontal segments lie in
different rows for all pairs, and vertical segments lie in different
columns. The paths are edge-disjoint, even if they meet at a cell, and
each contains at least one unequal-label grid edge. Hence b is at
most the number of violated grid equalities.

Replace every cell of each grid by its majority port label. All equality
violations vanish. The increase of original-edge violations is at most
the total number of changed ports, since each port occurs in one original
edge. This is at most the eliminated equality violations. The extracted
labeling of H therefore has cost <= W(z), and <= the temporal solution
cost. Conversely, every label of H lifts to all cells in its grids and
has W exactly its MinUncut cost. Consequently OPT(E,M,L)=U(H), with
solution maps in both directions. All operations in these maps are
straight finite indexing and majority counting.

For T<=2, the union of two matchings is a disjoint union of paths and
even cycles, or isolated edges shared by the two; it has a single proper
two-coloring that can be used at every instant (not necessarily unique).
The first hard lifetime is therefore exactly 3. NP membership follows by
checking the supplied coloring sequence. The exact solution maps prove
the decision and approximation transfers, not merely a gap in objective
values.

## 3. Perfect matchings and singleton activations

Take four disjoint copies of the construction, denoted A_0,A_1,B_0,B_1.
For each unmatched vertex x of E add edges x(A_i)x(B_i), i=0,1. For
each unmatched x of L add x(A_i)x(B_{1-i}), i=0,1. No M vertex is
unmatched. These completions produce three perfect matchings with no
repeated edge between layers (E completion and L completion use
different copy pairs). The union is cubic and simple. An original
schedule copied onto the two A's and bitwise complemented onto the two
B's satisfies every completion edge and has four times its original
cost. Every schedule of the perfect instance restricts to four original
schedules; the best of their four extracted labels has cost at most
one fourth of the total. Thus the new optimum is 4 U(H), with
approximation factors unchanged.

More generally, any sequence of matching snapshots can be serialized in
the same layer order: within a layer replace each edge occurrence by
the singleton edge, with the empty graph between occurrences. Each
vertex was used at most once in a layer. An arbitrary coloring of the
serialized sequence gives, at each occurrence, two opposite labels.
For each physical vertex, its events occur in the same order as in the
original layers. Their successive distinct-label transitions sum to
at most its actual serialized recolorings. Conversely, given just
labels at these events, one can assign its label at all times by
holding it until its next event (and taking its first label initially);
the minimum individual cost is exactly the number of successive unequal
event labels. The same holds for the matching-snapshot sequence:
there are no conflicts at idle times, and proper labels at occurrences
give a proper whole snapshot. Hence both optima are precisely the
minimum total successive-event mismatch, with explicit cost-nonincreasing
solution maps. For E,M,L above or its perfect completion there is no
repeated underlying edge at all. The serialization adds and deletes
each single edge exactly once, starts and finishes empty, and never
has two simultaneous edges.

In fact the general matching-snapshot problem is *exactly*, not just
approximately, reducible back to simple unweighted MinUncut in time
linear in the number of supplied edge occurrences (isolated vertices
can be ignored). Make one binary variable per edge occurrence, prescribing
plus/minus endpoints in its proper coloring. Each pair of consecutive
events of a physical vertex contributes a unit penalty iff its two
physical labels differ. These are equality or inequality penalties
on the occurrence variables, as determined by plus/minus signs.
For a penalty on unequal variable values, insert a two-edge path
between corresponding variable vertices, with a private intermediate
vertex. Minimizing its monochromatic edges over the intermediate label
costs exactly one if the variable values differ and zero otherwise.
For a penalty on equal values, use a three-edge path with two private
intermediate vertices; the cost is one iff the endpoints agree.
All paths have disjoint interiors, so the resulting simple graph is
of linear size and the optimal values and solution maps are exact.
This is a symbolic reduction and uses no MinUncut solver. The prior
general temporal-graph reduction in Adamson et al. uses a broader
auxiliary graph and approximate treatment of constraints; the foregoing
observation is specific to matching occurrences and accompanies the
new hard lifetime and serialization results.

## 4. Every even palette, three snapshots of cliques

Let k=2s. In the perfect-matching construction replace each physical
vertex by a group of s vertices inducing a clique at all three times.
For every active matching edge make the two groups together a K_{2s}.
Each snapshot is now a partition into K_k's and has degree k-1.
An original binary label is represented by one of two disjoint fixed
s-color palettes, with fixed positions. Every binary recoloring costs s
physical recolorings and every proper original edge joins complementary
palettes. Conversely, for any proper k-color temporal schedule, for
each of the k colors a binary group label says whether that color occurs
in the group. In an active pair exactly one group contains that color
(the disjoint cliques jointly use all k colors). Thus each of the k
membership sequences is proper for the original instance. Summing their
binary costs over colors counts the symmetric differences of consecutive
group color sets. This is at most twice the actual number of physical
recolorings, since keeping an identical physical color cannot change its
membership and each changed vertex can delete at most one old and insert
at most one new color. Some membership sequence costs <= (2/k) of the
physical schedule cost. The optimum is exactly s times the perfect
binary optimum and approximation factors are preserved. For k=2 this is
the preceding perfect-matching theorem.

## 5. All palettes, single-clique updating with no reactivated edge

Here is a separate, larger reduction for every fixed k>=2, including odd
k. It has polynomial size and gives positive-optimum hardness; it
does not rely on the previously known zero-cost hardness for k>=3.
Suppose m=|E(H)|>=1, set R=2m+1, Q=(m+1)R, and B=Q+m+1.
For every input vertex and every one of k-2 auxiliary anchor labels,
allocate a bank of B physical terminal vertices indexed 0,...,B-1.
All additional vertices below are private to a specific use. The graph
starts empty.

A **synchronization round**, indexed by q in 1,...,Q, first forces the
following constraints in the union of the snapshots of that round:

1. All terminals in each bank must have the same color. For each bank
   and each index j>0, take a fresh private K_{k-1} with vertices
   disjoint from all other uses. Activate the clique together with
   terminal 0 (a K_k). Delete only the edges from terminal 0, keep the
   private clique, activate terminal j together with it, then delete
   all those edges, leaving the graph empty. A proper coloring constant
   throughout this sequence must use all k-1 colors on the private
   clique, leaving exactly one common available color for terminals 0,j.
   All additions/deletions are one at a time, and every new edge is
   active in just one uninterrupted interval.
2. On the index-q anchor representatives require all k-2 anchor colors
   to be distinct using their clique, added and deleted edge-by-edge.
   For each input vertex, require its index-q representative to differ
   from every index-q anchor using individual singleton edges, each
   inserted and deleted. These never conflict with a repeated clique
   edge, since they are variable-anchor pairs, not anchor-anchor.
   Distinct q's use distinct terminal indices. For k=2 the anchor
   steps are empty.

We have Q rounds in total: put R consecutive rounds into each of the
m+1 gaps, before the first probe, between any two probes, and after the
last. For original edge e_i=uv, use the index-(Q+i) terminals of u,v and
all k-2 anchors to activate one K_k (insert all its edges one at a time,
then delete them). These terminal indices appear in no other probe or
direct synchronization constraint. They do occur in private equalities,
whose edges have fresh private endpoints. Every active graph throughout
is a single clique or a subgraph on its k vertices with all other
vertices isolated. No underlying edge is reactivated: even the private
clique in step 1 stays continuously present through the terminal swap.
The maximum degree of any snapshot is k-1, attained by each full K_k.
The number of rounds, banks, equality gadgets and updates is polynomial
in the size of H for each fixed k.

Given a binary label of H, reserve k-2 fixed anchor colors, use the two
remaining colors for its labels, and assign every bank uniformly.
Each private clique is assigned the complementary k-1 colors of its bank
and its labels never change. All synchronizations are proper with no
recoloring. At a monochromatic original edge probe, temporarily flip
one of its two physical variable representatives to the other available
color and restore after the probe; precisely two recolorings suffice.
Use fixed labels on all other vertices, including private vertices, from
the beginning. Hence the optimum is at most 2 U(H)<=2m.

For any supplied proper schedule of total cost C>=2m, any binary label of
H has cost <=m<=C/2. If C<2m, each gap has a synchronization round of
zero cost, since there are R>2m disjoint blocks of consecutive transitions
and costs are integers. Include the initial and final empty snapshots of
a round in its transition block. Every constant-color round enforces
the constraints of steps 1 and 2. At the selected rounds, each bank is
uniform, all anchors have distinct colors, and variable colors lie in
the two remaining colors. If a bank had different colors at two selected
rounds, all its B terminals would change, contradicting C<2m<B.
Consequently these selected rounds define a single common binary
label of H, using the same two physical spare colors throughout.

Consider an original edge equal in this binary label. At the full
probe K_k the two physical variable representatives are adjacent; at
least one differs from its fixed label at the preceding selected
round and the same terminal must recover that label by the succeeding
selected round. There are at least two actual recolorings in this
interval. The intervals for distinct probes can be taken between the
same chosen gap markers, so their transition sets are disjoint.
Thus C >= 2 times the number of uncut edges of the extracted label.
This proves OPT=2 U(H), with an approximation-preserving map for every
supplied coloring, not only an optimum or bounded-factor solution.
For positive optima the UGC-based constant-factor hardness is inherited
just as in the two-color result. No claim is made of a three-snapshot
hard lifetime for odd k>2.

## 6. Exact controls and limitations

The accompanying standard-library Python verifier works only on finite
integer combinatorial fixtures. It independently constructs the literal
three edge families; enumerates small grid labelings and small temporal
instances; verifies edge-disjoint majority certificates, physical
Hamming costs, perfect completions, serialization, simple path penalties,
clique-palette membership costs, and the private-clique synchronization
round guards. Exact controls supplement the proofs, not a statistical
or performance benchmark. See evidence.json and reproduce.sh.

This establishes the full named matching-snapshot approximation frontier
through an exact equivalence with MinUncut (including the smallest hard
lifetime and even perfect/singleton restrictions) and a positive-cost
degree+1 barrier for all k. It does NOT prove UGC, improve the general
approximation guarantee, yield a measured practical speedup, or give
an exact solver for unrestricted input graphs. Conditional hardness is
only as strong as its stated source assumption.
