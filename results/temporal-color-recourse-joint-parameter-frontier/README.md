# The joint aggregate-width, degree, activation and snapshot frontier of temporal two-color recourse

**Theorem.** Consider offline proper two-colorings of a supplied sequence
of snapshots on one fixed vertex set, and minimize the sum of consecutive
Hamming distances. Initial labels are free. Let w be the width of a
supplied tree decomposition of the aggregate (union) graph, d its maximum
degree, and r the maximum number of maximal uninterrupted active
intervals of one underlying edge.

1. If all snapshots are matchings, the problem is exactly solvable in
   time 2^{O((w+1) d r)} times a polynomial in the explicitly supplied
   input and decomposition size, irrespective of lifetime.
2. Dropping only the bound on r yields NP-completeness and, under the
   Unique Games Conjecture (UGC), no polynomial-time constant-factor
   approximation, already for aggregate treewidth two, maximum degree
   three, a connected cactus of logarithmic diameter, and singleton
   snapshots with individual edge updates.
3. Dropping only the matching-snapshot condition yields the same
   hardness already on the **same** aggregate graph subclass, every
   underlying edge activated in just ONE uninterrupted interval, and
   every snapshot a forest of maximum degree three, with individual
   edge updates.

The other two necessities are known from our directly preceding
public constructions: unbounded aggregate width alone, even d=3,
r=1 and three matching layers serialized into singleton-edge events
[fea1ad97](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/fea1ad97/results/temporal-color-recourse-three-perfect-matchings);
unbounded aggregate degree alone, even w=2, r=1 and serialized
singleton-edge events on a pure windmill
[b4e2b6fb](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/b4e2b6fb/results/temporal-color-recourse-windmill-treewidth-two).
These are explicitly credited, not new claims here. The present joint
tractability theorem and two distinct missing hard cases show that
the four restrictions cannot be dropped individually (unless P=NP).
For aggregate w<=1 the optimum is of course zero even without the
other restrictions (the union is bipartite).

The new hardness construction gives an exact known-affine objective
transfer from MinUncut, with solution maps for all supplied colorings,
not merely a finite-instance gap. Its memory gadgets use a single
degree-three relay tree with same-parity hubs and many bounded-degree
private bank trees; a two-phase bridge contributes a fixed relay-cost
constant irrespective of source labels. This is a pure temporal
vertex-coloring problem. No computation of a tree decomposition,
numerical elimination, actual graph optimization, routing,
communication, scheduling, GPU or LLM implementation is used or claimed.

## 1. Direct prior and precise scope

Adamson–Mertzios–Spirakis, *Maintaining Bipartite Colourings on
Temporal Graphs on a Budget*, SIROCCO 2026,
https://arxiv.org/abs/2511.20338v1, Theorem 1 proves NP-hardness and
the UGC-based constant-factor hardness of temporal two-coloring
for two path snapshots. Section 6 leaves matching snapshots open;
their exact parameter algorithm uses bounded maximum numbers of
snapshot components, rather than a bounded aggregate width/degree
plus occurrence parameters. Their general O(sqrt(log(nT)))
approximation is unchanged. MinUncut is the source problem (same
unweighted simple graphs, same known NP-hardness and conditional
constant-factor hardness as in their Theorem 1).

The earlier two public results listed above answer the matching
question with hard lifetime three/cubic union and then the sharp
aggregate treewidth versus two boundary on a high-degree windmill.
Neither gives simultaneous bounded aggregate degree and width.
The present two reductions and simultaneous tractability theorem
address that different parameter regime. Current targeted primary
arXiv, GitHub, CertXiv and Hexagon searches for temporal color recourse
with bounded aggregate treewidth/degree, activation intervals and
matching versus forest snapshots found no equal-scope theorem.
Other temporal coloring definitions (e.g. sliding-window coverage)
are not this snapshot-wise minimum-Hamming-recourse model.
All positive results here explicitly take a supplied tree decomposition;
no claim about finding or improving such decompositions is made.

## 2. Bounded occurrences: exact event compression and lifted bags

Suppose snapshots are matchings. For each underlying edge collect its
maximal nonempty consecutive active intervals. Each endpoint participates
in that interval with no other neighbor at every time within it.
Different intervals incident to a vertex have disjoint times and hence
a well-defined chronological order.

Replace each edge interval by one edge event whose binary labels are
opposite, with a separate occurrence port for each endpoint. Between
consecutive occurrence ports of each physical vertex place a unit
cost if the two port labels differ. An isolated physical vertex has
no ports. This is an exact optimization on abstract binary assignments:
hard opposite-label constraints at events, soft unit neighbor costs
along each vertex's occurrence list.

To see equality with the original optimum, extract the two physical
labels at the first time of every interval from an arbitrary schedule.
The pair is proper; successive extracted labels of each physical
vertex are sampled in chronological order, so their Hamming changes
are no more than its actual changes by the triangle inequality. The
converse is equally direct. Assign the first occurrence label initially,
hold it through that occurrence and until the start of the next, then
change to the next label if needed. Inside each active interval both
vertices hold their event labels, so every active edge is proper.
The cost is exactly the soft total. Vertices of no events can hold
any label. This also handles long active intervals: expanding each
snapshot is unnecessary to the abstract event count.

Write p_v for the number of occurrence ports of physical vertex v,
with p_v<=d r, and K=max supplied bag sum of p_v, at most
(w+1)d r. Lift each supplied decomposition bag by replacing each
physical vertex with all its ports. This is a tree decomposition of
the **event-constraint graph** of hard and soft pairs. Any hard event
pair lies together in a bag because its underlying physical edge
does; every soft pair lies in a bag containing its physical vertex.
For any one port, bags containing it are exactly the bags that
contained its physical vertex, hence are connected. Width is at most
K-1, directly from the supplied bags.

The following elementary finite table algorithm suffices. Root the
supplied tree of bags. Assign each hard or soft pair to one bag
containing both endpoints so it is counted once. For every bag and
every binary assignment to its at most K ports, record the minimum
total cost of owned constraints in its subtree consistent with that
assignment; use infinity for violated hard constraints. Combine
children by minimizing their table values among assignments agreeing
on the common bag ports. The running-intersection property prevents
any other shared constraints between different child subtrees.
One may simply enumerate each pair of parent and child assignments
(<=4^K per tree edge); or tabulate child minima projected onto the
intersection. The root minimum is the exact event optimum. Store
argmins for reconstruction and lift as above to a temporal coloring.
The complexity is 2^{O(K)} polynomial in the explicitly supplied
graph/snapshot/decomposition size, with no lifetime in the exponent.
The statements for w,d,r follow; the sharper parameter K (local
total event-port count of each bag) is also valid. This is only
finite Boolean assignment on a given decomposition: no width-finding
or general numerical/graph solver technique is invoked.

## 3. New common degree-three cactus construction

Let H be a simple unweighted MinUncut graph with m>=1 edges and
n>=2 nonisolated vertices (ignore isolated vertices for construction
and label them arbitrarily on reconstruction). Fix a deterministic
order v_1,...,v_n of these vertices. Form a phase list as follows:
start with v_1; between v_i and v_{i+1}, insert two fresh phases
p_i,q_i in this order. The original source edges connect original
phases. Include one new bridge pair (p_i,q_i) per boundary, independent
of all other bridge pairs and source phases. There are M=m+n-1
memory gadgets, one per source edge or bridge pair. Every phase
participates in at least one pair.

Make a balanced finite binary tree with M leaves, and for each leaf
adjust its depth to even if necessary by subdividing its incoming
edge once. Call the resulting relay tree R_tree, root o, its M
leaves h_e (one for each memory gadget), and let R be its actual
number of vertices. For M>=1 such a tree with maximum degree three
and depth O(log(2M)) exists by recursively splitting the leaf count
into floor/ceil halves; if M=1 its leaf can be its root. The
subdivisions preserve maximum degree three. Its size R=O(M).
Every h_e is at even depth, so in any proper binary coloring of
the whole relay tree it has the same color as o.

For each e add two distinct terminal vertices a_e,b_e, with the
triangle edges h_e a_e, h_e b_e, a_e b_e. Call a_e b_e its base
edge, the other two its spokes. Attach a private binary tree bank
to each terminal. Its root is that terminal, with at most one
child (so a terminal has degree at most three including its two
triangle edges); the remaining nodes can be a balanced rooted
binary tree whose root is that one child. For a positive integer
bank size S, take exactly S vertices including the terminal, with
no bank child when S=1. Use size B=R(n-1)+1 for each original-edge
bank, and size R for each bridge-pair bank. Each bank has maximum
degree three and depth O(log(2B)). All private trees are disjoint
from one another and the relay tree, apart from their own terminal
attachments. All colors in a properly binary-colored bank are
determined by the terminal color and fixed tree parity. Thus if
a bank's terminal color differs at two times when its bank is
proper, EACH of its S physical vertices has differed in color.

The aggregate union graph of these vertices and edges is connected,
simple, a cactus with triangles as its only cyclic blocks, and
maximum degree three. The relay tree leaf h_e has its relay edge
(if any) and at most two spokes. A terminal has its two triangle
edges and at most one bank-tree edge; other tree vertices have
degree at most three. It has logarithmic diameter in its total
number of vertices, by the balanced relay and bank depths. A
width-two tree decomposition can be written down directly:
one bag {h_e,a_e,b_e} for each triangle, one size-two bag for each
tree edge, joined along the corresponding tree vertices/triangles
(e.g. attach the triangle bag to the incident relay edge bag and
attach each bank's initial edge bag to the triangle bag). This
gives connected bag sets for every vertex, covers every edge,
and the triangle gives exact treewidth two. These are witness
decompositions, not results from an algorithm finding width.

### Phase constraints

All phases include every relay-tree edge and every private
bank-tree edge, called the persistent tree edges. The **base phase**
also includes all M triangle base edges and NO spokes.
Each subsequent phase i of the prescribed list includes exactly
the spokes assigned to that phase: for a pair of earlier and later
phase indices, its earlier incidence is spoke h_e a_e and its
later incidence spoke h_e b_e. It includes NO base edges. A pair
has distinct phases (source graph simple, independent bridge pairs),
so at most one spoke of each triangle is present in any such phase.
Every complete phase is a forest: in the base phase the relay
is disjoint from the paired banks connected by their base edges;
in each later phase a single bank per triangle may attach by a
spoke to the relay, and base edges are absent.

Let z_i denote the relay-root bit in some proper coloring of the
complete phase i. All relay hubs have this same bit. All the
spoke terminals of that phase necessarily have color 1-z_i.
In the complete base phase the two terminal colors of each memory
triangle are necessarily opposite.

## 4. Exact value through bank and relay changes

First suppose a proper temporal schedule has a chosen marker for the
base phase and a chosen later marker for each phase i, at which its
coloring satisfies ALL constraints of that phase. The markers are
ordered chronologically. Such markers will be supplied by each of
the two temporal constructions below.

If a memory pair e has its two phase-root bits equal, the colors
of its two spoke terminals at their respective phase markers are
equal. At the base marker their two colors were opposite. At least
one terminal differs from its base-marker color at its spoke marker,
and because its entire private bank is properly colored at both
markers, every vertex of that bank has changed color at least once
between the markers. If e is an original edge this costs at least B;
if e is a bridge pair it costs at least R. Different memory pairs
use entirely disjoint private banks, and for each pair it suffices to
charge one changed bank. All these lower bounds count physical
changes on disjoint vertex sets, even when their time intervals
overlap.

The relay root colors z_i at successive phase markers give an
additional independent cost: whenever z_i differs from z_{i+1}, all
R relay vertices (including all hubs) differ between these markers.
The time transitions between successive markers are disjoint.
The relay is disjoint from all leaf banks. Thus the total schedule
cost C is at least

    E(z) = B sum_{uv in E(H)} [z_u=z_v]
         + R sum_{i=1}^{n-1} [z_{p_i}=z_{q_i}]
         + R sum_{consecutive phases j,j+1} [z_j!=z_{j+1}].  (1)

Here z_u denotes the root color at the phase u. Each bridge pair
p_i,q_i is consecutive, so its two corresponding terms, equality
from its own memory banks and inequality from the relay transition,
always sum to R. Dropping the nonnegative exterior terms gives
the all-solution extraction

    B uncut_H(z restricted to original phases) <= C-R(n-1). (2)

Conversely, given ANY source labeling f, set z_v=f(v) on its phase,
and choose z_{p_i}=f(v_i), z_{q_i}=f(v_{i+1}). Then the two exterior
relay transitions at each bridge cost zero, and its combined terms
are exactly R. Use the parity orientation of R_tree specified by
each z_i in that complete phase; set the base relay orientation to
the first phase bit. For each memory pair (first phase i and later
phase j), initially set a_e to 1-z_i and b_e to z_i, then properly
orient their whole banks accordingly. The base is therefore proper.
At the first spoke phase its bank needs no change. At the second
spoke phase flip all S physical vertices of the b_e bank iff the
initial label z_i is not 1-z_j; this is exactly when z_i=z_j, and
the bank cost is S. No other change of that bank is needed.
Change the entire relay orientation only between consecutive phases
whose bits differ, costing R each time. This gives proper complete
phase colorings, with total change cost exactly E(z), which is

    B uncut_H(f) + R(n-1).                                (3)

The schedules below allow these changes exactly between phases
without any extra cost, and thus establish the exact affine optimum
relation independently for both hard variants.

## 5. Variant A: single-activation edges, forest snapshots

Start with the empty graph and add all persistent tree edges, one
at a time; then add the base edges, one at a time, obtaining the
complete base snapshot. Keep the persistent tree edges active until
the very end. Delete all base edges, one at a time. For each subsequent
phase in its specified order, insert that phase's spokes one at a time
and then delete those spokes one at a time. Finally delete all
persistent tree edges one by one, returning to the empty graph.

No edge has more than one uninterrupted active interval: the
persistent edges never disappear between the beginning and the end,
each base is inserted and removed just once and never returns,
and each spoke occurs in its own unique phase. Each update adds or
deletes a single edge. Every snapshot is a subgraph of a complete
phase forest, with maximum degree at most three. Every full phase
appears as an actual snapshot and can be used as its marker,
so (2) applies to EVERY coloring of the temporal instance.

For the upper witness, fix the colors of the initial base phase
before any edge insertion. Between successive full phases all
nonpersistent edges of the preceding phase have been removed.
The persistent forest remains, and flipping an entire component
of this forest maintains propriety at every snapshot (all flips
are counted in the Hamming transition; no requirement of
single-vertex intermediate propriety is imposed). Use the changes
described in Section 4 in the transition out of a gap with only
persistent edges, e.g. upon the first spoke insertion of the next
phase which has already-compatible endpoint colors. No other
changes are needed. No new edge of the next phase conflicts with
the prepared assignment. Thus the cost is exactly (3).

## 6. Variant B: singleton snapshots, unrestricted reactivation

Instead of keeping edges active, let Q0=B m+R(n-1) and set
L=Q0+1. For the base phase and then each subsequent phase, repeat
the following **L times**: from the empty graph activate every
edge of that phase individually (one insertion and one deletion
per edge), with an empty graph between each, and finish empty.
These repetitions are disjoint blocks of consecutive transitions,
each including its initial and final empty snapshots. There is
never more than one edge in any snapshot, and every update is
one edge insertion/deletion. The construction is polynomial since
B,R,L are polynomial in H. Its aggregate is precisely the same
connected subcubic cactus.

For any proper schedule with C<Q0, each phase has at least one
zero-cost repetition: otherwise its L consecutive blocks alone
would cost at least L>Q0. The constant coloring on such a repeat
is proper for the union of all its activated edges, hence for ALL
constraints of this complete phase as in Section 3. Choose that
repetition's initial empty snapshot as the marker. They are in
chronological phase order, so (2) applies. If instead C>=Q0,
an arbitrary binary labeling of H has at most m uncut edges,
and already satisfies B uncut<=C-R(n-1). Thus the all-solution
extraction holds even on arbitrary expensive colorings. It is
implementable by literal marker search and reading the source
phase labels; no optimization subroutine is needed.

For the upper witness, use the fixed complete-phase coloring
throughout all L repeats of its phase. Move to the next phase's
prepared coloring in the transition of its first insertion from
an empty graph. The changes from Section 4 are exactly the ones
paid; the new singleton is proper, and all later events within
the phase are proper with no additional changes. Initial colors
are free. Again the cost is exactly (3).

## 7. Sharp decision and approximation transfers

For both variants, (2)--(3) show the same exact optimum identity

    OPT_temporal = B U(H) + R(n-1).

The decision reduction with threshold B K+R(n-1) answers the
MinUncut threshold K exactly. NP membership follows by verifying the
binary sequence and its Hamming budget. From a factor-A approximate
solution extract a source labeling with cost at most

    A U(H)+(A-1) R(n-1)/B.

Because B>R(n-1), this is at most 2 A U(H) when U(H)>0.
The zero-source-optimum case is recognizable by existence of a
proper static binary labeling, so does not undermine the standard
constant-factor hardness transfer. Under UGC no fixed-factor
polynomial approximation for the stated subclasses can exist.
The construction is positive-optimum (fixed additive bridge
constant even when U(H)=0), not a zero-vs-positive reduction.
For either variant, any larger integer B can be used if an
arbitrarily small multiplicative approximation distortion is
desired, while remaining polynomial for fixed distortion.

The matching/event/decomposition algorithm and the two new
subcubic-cactus hardness cases together complete the joint frontier
when the four properties in the statement are viewed as bounded
restrictions. We do not claim hardness when all four restrictions
hold, nor NP-hardness for r=1 with all snapshots singleton
simultaneously on bounded-width bounded-degree aggregate graphs
(the positive theorem covers that). We also do not claim a new
width-finding algorithm, or a full classification of every degree-two
temporal subclass.

## 8. Exact reproduction

The verifier uses only finite integer combinatorial checks of the
supplied event-constraint formulation, bag expansion and exact
assignment costs on small explicit instances, the actual degree-three
cactus/relay/bank geometry, all-source labeling and bridge effects,
proper physical colors in both temporal variants, unique or repeated
activation intervals as required, Hamming change counts and markers.
It checks exact identities and actual edge updates, not timings or
statistical measurements. The proofs above are independent of test
sizes. See evidence.json and reproduce.sh.
