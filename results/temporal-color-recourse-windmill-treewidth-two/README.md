# The sharp aggregate-treewidth frontier of offline temporal two-color recourse

**Theorem.** Offline minimum total changes of a proper two-coloring is
NP-complete in its budget decision form, and under the Unique Games
Conjecture (UGC) it has no polynomial-time constant-factor approximation,
even under all of the following restrictions at once:

* the union graph is a windmill: any number of triangles with one common
  hub and otherwise pairwise disjoint vertices (no additional vertices
  or edges); in particular it is planar, a cactus, radius one, treewidth
  and pathwidth two, degeneracy two, and has a vertex cover consisting of
  the hub plus one leaf per triangle;
* each snapshot has zero or one edge, starting and ending empty, and
  each individual update is one edge insertion or deletion;
* each underlying edge is inserted exactly once and then deleted;
* all triangle base edges (the edges avoiding the hub) occur before ALL
  their spokes; the bases can be in any order, and only the spoke order
  carries the remaining input complexity.

For aggregate treewidth at most one the optimum is always zero (the
aggregate graph is a forest and hence has a single proper two-coloring
usable throughout). Thus the exact treewidth and pathwidth boundary is
one versus two, and hardness already holds on the simple radius-one
cactus subclass, even with no reactivated edge.

**Prior and scope.** Adamson–Mertzios–Spirakis, *Maintaining Bipartite
Colourings on Temporal Graphs on a Budget*, SIROCCO 2026,
https://arxiv.org/abs/2511.20338v1, Theorem 1 proves hardness with
two path snapshots, and Section 6 leaves matching snapshots open.
Their general O(sqrt(log(nT))) approximation and MinUncut conditional
hardness are credited; no new general approximation upper is claimed.
Our preceding public result
https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/fea1ad97/results/temporal-color-recourse-three-perfect-matchings
solves their matching-snapshot question with sharp lifetime three and a
cubic union (new disjoint-row/column equality construction); the cubic
union does not give bounded aggregate treewidth. A different new
construction here collapses the entire union to a one-hub windmill,
including once-only singleton activations. It does NOT assert the
three-snapshot or the bounded-maximum-degree restriction concurrently.
In particular a large number of temporal events remains essential to
this new subclass. Current targeted primary and public
arXiv/GitHub/CertXiv/Hexagon searches before and after the proof found no
equal windmill/cactus aggregate result.

All costs below are consecutive Hamming distances of proper binary
snapshot colorings; the initial snapshot has free colors. The result is
pure offline graph-coloring complexity, no physical routing, matching or
cut optimizer, hardware, scheduling or measured runtime application.

## 1. Exact temporal parity memory on a windmill

Let q be an even number of ordered slots 1,...,q, and let P be a supplied
partition of these slots into disjoint pairs, with no computation of a
matching required. For each slot i create a distinct leaf v_i. Create the
single hub c and put in the union the spoke cv_i for each i and the base
v_i v_j for each pair {i,j} in P. For each base once, insert that edge
into the empty graph and delete it. AFTER all these base events, for
i=1,...,q in this order insert the spoke cv_i and delete it. Include the
empty snapshots between all events.

For an arbitrary proper temporal coloring let z_i be the hub color at
spoke event i. Then its cost is at least

    J(z) = sum_{i=1}^{q-1} [z_i != z_{i+1}]
           + sum_{{i,j} in P} [z_i = z_j].                  (1)

The first summand is a lower bound on hub recolorings by the Hamming
triangle inequality between its consecutive event times. For a pair of
slots, their leaf colors were opposite at their preceding base event.
At their respective spoke events their leaf colors are 1-z_i and 1-z_j.
When z_i=z_j, at least one of the two leaves must have changed from
its base-event color. Distinct bases use disjoint leaves, and all leaf
recolorings are distinct from hub recolorings, so these lower bounds add.

Conversely every binary z has a schedule of cost exactly J(z). For each
pair i<j, initially color v_i=1-z_i and v_j=z_i, so every base is proper.
Keep the hub at z_1 through the base phase and then give it z_i at each
spoke event i, with one flip iff it changes from the preceding event.
At spoke j of each pair change v_j to 1-z_j only when necessary and
leave it there. The base is already gone, and every leaf has exactly
one later spoke event. On empty snapshots one may hold the preceding
colors; make the requisite changes at the event itself. This is proper
and has exactly the stated cost. Thus (1) is an exact equivalence with
explicit solution maps, not a lower bound on some special schedules.

We show that this simple functional on a binary word with paired
positions retains the full approximation difficulty of MinUncut. Its
first terms are soft equalities on consecutive slots and its second
terms are soft inequalities on paired slots. The only hard constraints
in the physical temporal instance are the actual, single active edges.

## 2. A variable grid with only one nonlocal pair per slot

Let H be the source simple graph of unweighted MinUncut, with m>=1 edges
and n' nonisolated vertices. Write U(H) for its minimum monochromatic
edge count. Pick any positive integer W; replace every source incidence
by W indexed copies (not parallel physical edges). Each source edge now
uses W distinct corresponding port pairs. At vertex v of degree d, put
D=W d and create 2D logical rows, each with columns 0,1,...,2D.

Column 0 is reserved; each of the D odd-numbered rows has its port at
column 0, in one-to-one correspondence with the replicated incidences.
The even rows have no original-edge port. Columns 1,...,2D are D
two-column strips (2j-1,2j), j=1,...,D. Each row is a path of horizontal
unit edges, and for every consecutive row r,r+1 and strip j include a
vertical edge at column 2j-1 if r is odd, at column 2j if r is even.
Every grid vertex is incident to at most ONE vertical edge: an
intermediate row uses different columns for its preceding and succeeding
vertical edges. No vertical edge is incident to a port.

The grid is called an equality grid because we want these horizontal
and vertical edges to pay one per disagreement of their logical binary
labels. Let b be the number of minority labels among the D ports, choosing
a majority label arbitrarily on ties. The total number of violated grid
equalities is at least b.

Here is a certificate not relying on matching or flow. If at least b
horizontal edges are violated, we are done. Otherwise strictly fewer
than b rows are nonconstant, since every nonconstant row has a
violated horizontal edge. If b=0 no certificate is needed; if b>0,
among the odd rows of the two port labels, each group contains at
least b rows, so there is a uniform odd row of each opposite label.
In every one of the D distinct two-column strips there is a vertical
zigzag path from the first such row to the other: between consecutive
rows use the designated vertical edge, and within an intermediate row
switch between the strip's two adjacent columns when necessary. These
D paths have disjoint edges (indeed disjoint vertices) across strips.
Their endpoint labels disagree. Therefore at least D equality edges
are violated, which is at least b. This proves the claimed debit in
both cases, including D=1.

Consequently any logical labels can be rounded to one majority port
label per vertex v, deleting all its equality violations and changing
at most that many ports. The increase of original-edge violation count
is at most the number of changed ports, since each port participates
in exactly one replicated original-edge pair. Thus any objective
containing these equality-grid costs plus original equal-label port
penalties is at least W times the MinUncut cost of the rounded label.
Uniformly labeling every grid of v by its source vertex bit attains
exactly W times the source cost when no other penalties are present.

## 3. Encode the entire grid energy in the ordered slots

The following encoding converts the degree-four logical grid locally
into the degree-two time path plus disjoint nonlocal pairs of (1). It
never asks the slot functional to have weighted or hard edges.

For each v, regard all cells in odd-numbered rows as phase +, and
all in even-numbered rows as phase -. Order the phase + slots by the
odd rows consecutively, traversing each from column 0 to 2D; order
phase - by the even rows in the same manner. The gauge chi of a phase +
slot is 0, of a phase - slot is 1. Its logical color a is defined from
its physical hub-event bit z by a=z xor chi.

* Each horizontal grid edge is between consecutive positions in the
  same phase (within a row), and has the same gauge at both endpoints.
  Its consecutive-bit penalty in (1) therefore pays for unequal logical
  grid colors.
* Make a pair in P for each vertical grid edge. Its endpoints are in
  opposite parity rows with opposite gauges, so its physical equal-bit
  penalty in (1) is exactly a logical inequality penalty, as desired.
  These pairs are mutually disjoint. No port is used.
* Pair the odd-row ports of every replicated original edge. They have
  equal gauge 0, so their equal-bit penalty in (1) is exactly the
  required original-edge violation. These pairs do not overlap one
  another or the vertical pairs.

We must use a perfect pairing of all slots to obtain a pure windmill,
without dangling spokes. Before considering ports, the phase + and
phase - each have D(2D+1) grid cells. Vertical pairs consume one from
each phase. The D original-edge ports use phase + only. Thus among
unpaired grid slots, phase - has exactly D more than phase +. Add D
new extra phase + slots at the end of that phase, with no grid role.
Now pair all remaining unused slots of the two phases bijectively
(by their index order). All these pairs have opposite gauges, so their
penalties are additional logical equalities within the same v bank.
No existing pair or port is changed. Time-path adjacency between rows
of the same phase, and between its last row and extra slots, only adds
logical equality penalties. All these extra terms vanish for uniform
logical colors in each bank, and are nonnegative on arbitrary colors.

It remains to join the two phases of each v and then the consecutive
vertex banks into a single linear time word, without creating an
uncontrolled energy penalty for different gauges or labels. There are
2n' nonempty phases; put them in the chosen fixed order, phase + then
phase - per vertex. Between consecutive phases introduce two consecutive
fresh slots p,q and pair them with each other. These are bridge slots
with no other role. The term [z_p != z_q] from their time adjacency
and the term [z_p = z_q] from their pair always sum to 1. For arbitrary
values of the last and first hub bits of the two bordering phases,
make z_p equal the last bit and z_q equal the first. The two exterior
time-adjacency penalties then vanish. Thus each bridge contributes
exactly 1 at the optimum, irrespective of its bordering bits. In
arbitrary schedules its internal contribution is exactly 1 and its
exterior contribution is nonnegative. There are b0=2n'-1 bridges.

The union of vertical, original, padding, and bridge pairs is now a
partition of every slot into pairs. Apply the literal temporal windmill
construction of Section 1. It is finite and polynomial in H and W:
the number of grid slots is sum_v 2W d_v (2W d_v+1);
there are additionally sum_v W d_v padding slots and 2(2n'-1)
bridge slots. Each slot is a leaf of the windmill; the paired leaves
of a triangle have exactly their base and their own spokes. The hub
is adjacent to every leaf and there are no other edges. All triangle
base events are before the hub events; all edges are activated once.

## 4. Exact value, all-solution extraction, hardness

For an arbitrary temporal solution of cost C, read its hub bits at
the spoke times and gauge-transform them in the grid cells. By (1)
and the bridge terms, C-b0 is at least the sum of grid equality
violations and replicated original port violations. All omitted terms
are nonnegative. Round each grid by the majority certificate of
Section 2. The resulting source labeling f satisfies

    W * uncut_H(f) <= C-b0.                               (2)

For any source labeling f, give all grid and padding slots of v the
same logical label f(v) and apply the gauges. Every horizontal,
vertical, and added within-phase or cross-phase equality penalty
vanishes; the original-port penalties sum to W uncut_H(f). Set both
bridge slots equal to their touching phase-end bits so that only the
unavoidable bridge constant is paid. Section 1 gives an actual proper
temporal coloring with cost exactly W uncut_H(f)+b0. Hence the full
optimal value and solution maps satisfy

    OPT_temporal = W U(H) + 2n' - 1.                      (3)

In particular W=1 suffices for an exact decision reduction (subtract
the known constant b0 from the budget). For approximation use e.g.
W=(2n'+1)^2, still polynomial. For a solution within factor A of
(3), (2) yields a labeling with uncut <= A U(H)+(A-1)b0/W.
If U(H)>0 this is at most (1+b0/W) A U(H), less than 2A U(H).
The source U(H)=0 case can be recognized by the elementary condition
that H has a proper two-coloring, and needs no approximation. Thus a
constant-factor polynomial algorithm for this windmill subclass
would imply one for unweighted MinUncut, contradicting the same
UGC-based hardness cited by Adamson et al. NP membership is immediate
from explicit color sequences. This is positive-optimum hardness:
the temporal optimum includes the bridge constant and is not zero
on these instances.

The aggregate graph has a path decomposition of width two: a bag
containing the hub and the two leaves of each paired triangle, in
any order. Adjacent bags contain the hub, every edge is covered, and
each leaf occurs only in its own bag. Since there is a triangle,
treewidth and pathwidth are both exactly two. It is planar, radius
one and a cactus. At aggregate treewidth at most one there is no
cycle, so one static proper two-coloring used at every instant has
zero recourse. The sharp pathwidth/treewidth transition follows.
It is not a statement about temporal-width definitions other than
the ordinary treewidth/pathwidth of the union.

## 5. Exact controls and limits

The standard-library verifier exercises actual windmill edge schedules,
all binary slot words and physical coloring optima on small pairings,
the vertical zigzag strip certificate, all-solution majority rounding,
gauge and bridge identities, literal perfect pairings, original
graph labels and physical temporal witness costs. Counts are exact
integer controls and census entries, not performance or statistical
measurements. Proof (1)--(3) does not depend on fixture size.

No claim is made of NP-hardness with both aggregate maximum degree
three and aggregate treewidth two at once, nor of fixed lifetime on the
windmill class. The result concerns offline color recourse with free
initial labels, not online competitiveness, colorings required to be
proper through arbitrary simultaneous transitions, practical matching,
graph optimization, resource scheduling, or measured hardware speed.
