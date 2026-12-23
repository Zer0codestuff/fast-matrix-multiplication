# Energy-optimal matrix multiplication at optimal synchronous spatial time

23 December 2026. **We resolve the open energy-optimal, sublinear-depth
square matrix multiplication problem in the Spatial Computer Model.**
An ordinary exact product over every field uses \(\Theta(n^2)\)
two-dimensional grid processors with a fixed constant number of
scalar words each, and simultaneously has
\[
\begin{array}{ll}
\text{word-distance energy}&O(n^3),\\
\text{synchronous long-link steps}&n^{1/4+o(1)},\\
\text{wire-depth}&O(n),\\
\text{arithmetic work}&n^{9/4+o(1)}.
\end{array}
\]
A direct message takes one elapsed synchronous step; its distance
is charged separately in energy and wire-depth. The primary paper
also calls the longest receive-to-send message chain its *depth*.
That depth is bounded above by our elapsed time, but the arithmetic
lower bound below does not lower-bound arbitrary message chains. The same construction
can instead run on a strictly nearest-neighbor grid in \(O(n)\) time,
with the same energy and arithmetic-work exponents. We do **not**
claim sublinear nearest-neighbor time. The schedules are deterministic,
data-oblivious scalar arithmetic schedules. As in the formal exponent
model, scalar operations and storage are counted over the base field,
not with a growth or precision cost for individual scalars.

The open problem is stated explicitly in §4.2 and §6 of
[Gianinazzi et al., *The spatial computer*](https://arxiv.org/html/2205.04934v2#S4.SS2).
Their space-sharing Strassen schedule has depth \(O(n^{0.861})\)
and almost-optimal energy \(O(n^3\sqrt{\log n})\), with logarithmic
stack space per entry. We remove that stack while lowering
elapsed long-link time to the arithmetic-limited exponent. The \(9/4\) arithmetic
exponent is prior, from [OpenAI's November 24 proof](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026).
No new scalar-rank seed or arithmetic exponent is asserted.

## 1. Disjoint parent-storage reserve

Work in an \(s\times s\) node square. Its two inputs and one
accumulator are stored on a **reserved area outside all active
child squares**. Assign the three banks to processor slots so
each processor holds a fixed number of entries. Use one fixed
exact \(b\times b\) bilinear seed of rank \(r\), with \(b\ge16\).
In a node where \(s\ge b\), the child side is \(d=\lceil s/b\rceil\).
The padded products are exact after cropping; zero entries need
not be materialized. Put
\[
 m=\lfloor b/8\rfloor,\quad q=m^2,\quad t=\lceil r/q\rceil .
\]
The \(m\times m\) grid of possible child squares fits in a corner
of side \(md\le s/4\), because \(d\le 2s/b\). The other processors
have a fixed positive fraction of the parent area and can store
its input and accumulator banks without depending on \(b\).
Handle the \(r\) products in \(t\) batches of at most \(q\).
Within each batch:

1. Encode the left and right operand blocks directly from the
   reserved parent banks into fresh child inputs. All coefficients
   are central scalars, and the prescribed left-right order of
   block products implements the exact bilinear coefficient identity.
2. Execute these child calls in parallel on their **disjoint**
   grid squares, with the parent banks untouched and outside.
3. Decode their outputs immediately into the reserved parent
   accumulator. Reuse the same child squares for the next batch.

The key change from filling the whole spatial area with simultaneous
children is that there is no ancestral stack sharing a live site.
Every nested active call's persistent state is physically disjoint
from its ancestors' persistent state. Parent arrays are never
copied into a stack that grows with recursion depth.

**A local phase uses fixed memory even for large seeds.**
For every parent-to-child or child-to-parent coefficient, each
scalar's producer and destination are known in advance. Requests
form a bounded-degree bipartite graph on physical source and
destination processors: at most a constant depending on \(b,r\)
requests touch a processor in a phase. Color its edges into matchings,
or greedily separate adjacent edges. In each matching, each source
and destination handles at most one word. Receivers accumulate
one contribution at a time in their assigned slots; no processor
must buffer a full coefficient list or full fanout. Initialize
each output bank explicitly at the beginning of its lifetime.
Thus local scratch per processor is constant even when \(b,r\)
are large, while the number of serialized matching stages
may depend on \(b,r\). The wiring and its colors can be fixed
as part of the schedule, not stored as evolving local data.

Each matching on a node has \(O(s^2)\) messages of length \(O(s)\).
It takes constant long-link depth and \(O(s^3)\) word-distance
energy. For an actual nearest-neighbor implementation, the matching
can be completed to a permutation and routed in \(O(s)\) time
with constant buffers. Here is a direct routing proof. Build the
bipartite \(s\)-regular multigraph from source rows to destination
rows, with one edge for each routed value. Its \(s\) perfect
matchings assign each value an intermediate column. Use a row
permutation to enter these columns, then a column permutation
to reach the destination rows, then a row permutation to reach
the destination columns. Every one-dimensional permutation is
an odd-even transposition schedule of length \(O(s)\), sorting
by fixed destination coordinates; the swaps can be precomputed.
Padding the matching and relaying through parent/child sites is
safe because children do not compute during their encoding
or decoding phases. Routed energy is at most \(O(s^3)\).
Concurrent child communications stay in their individual
squares. Initial and final layout changes between ordinary
row-major slots and a reserved root bank use the same matching
protocol and cost \(O(n^3)\) energy and \(O(n)\) physical time.

For a fixed seed let \(C\ge1\) bound all its local tolls,
including all batches, distinct destinations, coefficient
arithmetic, and control stages. The node contributes at most
\(Cs^2\) arithmetic, \(Cs^3\) energy, \(C\) direct rounds
and \(Cs\) wire-depth or mesh time, apart from descendants.
Elapsed steps and physical time add along the \(t\) batches, not along all \(r\)
individual calls. Work and energy sum over all \(r\).

## 2. Slowly staged seeds, keeping uniform energy

For each \(j\ge1\) choose a fixed bilinear seed
\((b_j,r_j)\) over the desired field with \(b_j\to\infty\) and
\(\log_{b_j}r_j\to9/4\). Existence follows from the prior
exponent and exact bilinear recursion. Increasing the bases
and taking sufficiently close exponents gives, for every \(j\),
\[
      r_j/b_j^3\le1/2,\qquad
      t_j/b_j\le1/2,\qquad
      \log_{b_j}t_j\longrightarrow1/4 .
\]
For the second assertion use \(q_j=\Theta(b_j^2)\) and
\(r_j\ge b_j^2\). The third follows from
\(\log_{b_j}t_j=\log_{b_j}r_j-2+O(1/\log b_j)\).
The bounded tolls \(C_j\) may grow without restriction.

Use the seeds in stages, repeating each one for a **finite**
number of levels before switching to the next. Denote by
\(B_\ell,R_\ell,T_\ell\) the products of base sides,
base ranks, and batch counts respectively **before** level
\(\ell\). At the entrance to stage \(j>1\), require
\[
 C_j R_\ell/B_\ell^3\le 2^{-j},\quad
 C_j T_\ell/B_\ell\le 2^{-j},\qquad
 \log(b_j C_j)\le j^{-1}\log B_\ell .
\tag{1}
\]
This can always be arranged by repeating the preceding seed:
the first two ratios contract geometrically while \(B_\ell\)
grows. The infinite staged sequence depends only on the field
and the chosen seeds, not on \(n\). This is a scalar-schedule
existence result; it makes no bound on computing or storing the
descriptions of the seeds themselves.

Use level \(\ell\) only if its next side product is at most \(n\).
Then all level-\(\ell\) squares have side
\(s_\ell=\lceil n/B_\ell\rceil\), because ceilings compose for
integer divisors. Thus \(s_\ell\le2n/B_\ell\) at every used
level and at the terminal level \(k\), and
\(s_k\le b_{j(k)}\). At each terminal node use e.g. the
classical systolic algorithm, with energy \(O(s_k^3)\),
wire-depth and direct-round time \(O(s_k)\), and work \(O(s_k^3)\).
It runs inside the terminal square after standard layout
matching, with fixed memory.

Total nonterminal energy is bounded by
\[
 O(n^3)\sum_{\ell<k} C_{j(\ell)}R_\ell/B_\ell^3=O(n^3).
\]
Within each stage the summands decay by at least a factor two,
and (1) makes the stage entrances summable. The first stage
is a fixed constant. The terminal energy is \(O(R_k s_k^3)\),
also \(O(n^3)\). Similarly physical mesh time or wire-depth is
bounded by \(O(n)\sum_{\ell<k} C_{j(\ell)}T_\ell/B_\ell\)
plus \(O(T_k s_k)\), for a total of \(O(n)\).

For the separate arithmetic and direct depth bounds, the
logarithms of \(R_\ell\) and \(T_\ell\) are weighted averages
of the seed exponents using weights \(\log b_j\).
Finite early stages have asymptotically vanishing weight;
therefore \(R_\ell=B_\ell^{9/4+o(1)}\) and
\(T_\ell=B_\ell^{1/4+o(1)}\) as \(\ell\to\infty\).
Condition (1) gives both \(C_{j(\ell)}=B_\ell^{o(1)}\)
and \(s_k=n^{o(1)}\). The \(O(\log n)\) nonterminal levels
contribute \(\sum_\ell C_{j(\ell)}R_\ell s_\ell^2\)
arithmetic operations and \(\sum_\ell C_{j(\ell)}T_\ell\)
direct depth. Bounding by the largest term proves
\(n^{9/4+o(1)}\) work and \(n^{1/4+o(1)}\) depth,
including the terminal classical calls.

A simpler version fixes a single sufficiently large seed
for any target exponent slack \(\epsilon>0\). It already
gives \(O_\epsilon(n^3)\) energy, \(O_\epsilon(n)\) wire-depth
and \(O_\epsilon(n^{1/4+\epsilon})\) direct depth. Even taking
large fixed powers of Strassen resolves the published
question about sublinear depth, before optimizing its exponent.

## 3. Lower bounds and model boundary

The prior spatial paper gives the matching \(n^3\) energy
lower in its standard row-major layout by using a permutation
input. This lower also covers arbitrary formal divisions:
for each horizontal cut at a row in the middle third, the
derivative of \(C=AB\) with respect to the \(B\) entries above
the cut has rank \(\Omega(n^2)\) on output entries below it
for a matrix \(A\) reversing all rows. That rank lower
therefore holds on a nonempty Zariski-open set of \(A\).
Choose a basepoint over an algebraic closure meeting this
condition and the whole program's rational regularity
conditions. In the first-order execution, the below-cut
derivative values are linear combinations of derivatives
of messages crossing into the region; its local inputs
have zero derivative. Thus at least that many words must
cross each such cut, regardless of nonlinear encodings
or interactive messages. Summing cuts lower bounds the
total Manhattan word-distance by \(\Omega(n^3)\).
The deterministic schedule is fixed, so the basepoint may
be chosen anew for each separate cut inequality.

The prior formal work lower \(\Omega(n^{9/4})\) and
\(\Theta(n^2)\) processors doing \(O(1)\) scalar arithmetic
per direct step give elapsed synchronous time \(\Omega(n^{1/4})\), even
without energy constraints. This is not a lower bound on the
receive-to-send message-chain metric alone. Under physical link limits, the
\(\Omega(n^2)\) words at a cut having \(O(n)\) edges force
mesh time \(\Omega(n)\). Wire-depth likewise has linear
propagation distance in the standard layout.

The [3-space mesh paper](https://arxiv.org/html/2412.14441v1#S3.SS2)
already obtains diameter-limited **physical time** for
3-D square multiplication using spatial pipelining, and
2-D Cannon gives physical time \(O(n)\). Neither supplies
the exact-energy, arithmetic-optimal, optimal elapsed-time
joint point in the two-dimensional Spatial Computer Model.
The [2025 spatial primitives follow-up](https://htor.inf.ethz.ch/publications/img/gianinazzi-ipdps-2025-spatial.pdf)
treats sparse matrix-vector operations and basic primitives,
not a dense exact solution to the cited open question.

**Exact replay.** `python3 -B verify.py` checks the fixed-seed
batch accumulations on 16,640 integer Brent positions, geometry
on 15,000 integer boxes, and exact routing matchings on 450 mesh
permutations. The asymptotic argument is the proof above; finite
fixtures are not used to infer its exponents.

