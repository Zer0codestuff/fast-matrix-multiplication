# The same random-order P-hardness with one uniform capacity

This strengthens the complexity-barrier theorem in README.md to simple explicit hypergraphs of rank at most seven with **literally the same capacity at every vertex, and every degree at least that capacity**. The common capacity grows polynomially with the input. All random priorities are still one uniformly random permutation of the physical edges; no circuit value is computed by the compiler. This is not a fixed-small-capacity theorem and makes no hardware claim. The earlier rank-five variable-capacity theorem and its separate rank-four literal PB-bM round lower are unchanged.

The direct comparator remains [Bakhshan et al., arXiv:2611.15615v1](https://arxiv.org/html/2611.15615v1), Sections 1–2 and 4.4. Their actual experiments use uniform capacity 1, 3 or 5; our uniform capacity is growing, and this result does not contradict those experiments. No equal-scope uniform random-order hardness was identified in the current direct searches. The construction below needs both a uniform-capacity padding compiler and a robust digital signal regeneration gadget. Merely filling a vertex's unused capacity by fixed-size private edges would not work under uniform random priorities: some of those edges arrive too late.

## A. Quantile and capacity scales

Use the same topologically numbered \(h\)-gate NAND/NOT/constant circuit with fan-out at most two and distinct binary operands as in README.md. Let \(d\) be an integer at least \(\lceil\log_2(32h/\varepsilon)\rceil\), \(0<\varepsilon<1/2\), and set
\[
 b=2^{24}(h+1)^2d,\qquad
 D=2^{12}(h+1)d,\qquad
 L=64D,\qquad
 M=b/16,\qquad
 q_i=M/4+\frac{iM}{2(h+1)}.
\tag{A1}
\]
All these quantities are integers. In particular \(D^2=bd\), \(q_{i+1}-q_i=2L\), \(M/D=256(h+1)\), and \(M/4<q_i<3M/4\). The signal for a bit zero will be an edge count in \([q_i-5D,q_i+5D]\), for bit one in \([q_i+L-D,q_i+L+D]\). These intervals are disjoint, strictly inside \([1,M-1]\); all possibly accepted counts lie between \(q_i-5D\) and \(q_i+L+D\). One common capacity \(b\) applies throughout.

Introduce **two replicas** \(v_i^t,a_i^t\) (\(t=0,1\)) of the gate and clamp resource for each logical gate. A logic group \((i,t)\) has \(M\) distinct edges, each incident to \(v_i^t,a_i^t\) and to **both** gate replicas \(v_j^0,v_j^1\) for every immediate successor \(j\in S_i\). Pad each edge with fresh degree-one private vertices to cardinality seven. Because \(|S_i|\le2\), every edge needs at least one private vertex. Thus a single logic group broadcasts exactly the same chosen count to all recipient replicas, and every successor receives two groups from each predecessor.

Prescribe a desired remaining capacity for each gate and clamp:
\[
 B_i^*=\begin{cases}
 q_i+x_iL,& \text{constant bit }x_i,\\
 q_i+2q_j+2L,&\text{NOT of }j,\\
 q_i+2q_j+2q_k+4L,&\text{NAND of distinct }j,k,
 \end{cases}
 \qquad C_i^*=q_i+L.
\tag{A2}
\]
These are positive integers strictly less than \(b\): \(q_i<3M/4\), \(L/M=1/[4(h+1)]\le1/8\), and even the binary budget is below \(5M(3/4)+4M(1/8)<b\). No Boolean value other than an input bit occurs in these prescriptions.

### Uniform-capacity pads

For each individual target resource \(w=v_i^t\) or \(a_i^t\), independently introduce a fresh filler resource \(f_w\) with capacity \(b\). Create \(16b\) physical filler edges at \(f_w\). If its target desired budget is \(K=B_i^*\) or \(C_i^*\), designate exactly \(16(b-K)\) of the filler edges to also contain \(w\). The others do not touch \(w\). Pad every filler edge with its own fresh private vertices to cardinality seven. All edges are distinct. There is no other incidence at this filler resource.

Draw independent continuous uniform keys on all these physical edges for analysis; their relative order is a uniform random permutation. The first \(b\) edges in a filler group form a uniformly random \(b\)-subset of its \(16b\) edges. The pad count \(p_w\) on the target, among these first \(b\) edges, has hypergeometric mean \(b-K\), so the remaining capacity
\[
 \widetilde K=b-p_w
\]
is within \(D\) of \(K\) except with probability at most \(2\exp(-2D^2/b)=2e^{-2d}\), by the standard sampling-without-replacement Hoeffding inequality. This inequality concerns a uniformly random subset of fixed labeled zero/one entries of size \(b\), not independent votes. It follows, for example, by the usual Hoeffding mgf comparison of sampling without and with replacement. A union bound over the \(4h\) pads gives failure at most \(8h e^{-2d}\).

At key \(1/8\) the expected count of filler edges is \(2b\). The probability that the first \(b\) edges are not all before key \(1/8\) is at most \(\exp(-b/8)\) by binomial Hoeffding. The filler prefix and target pad count are defined purely by the order, not by guessing a greedy solution. We will prove that these prefixes are indeed accepted.

For the logic group \((i,t)\), let its \(k\)-th key be \(U_{i,t,k}\). Write
\[
 \ell_i=q_i-5D,\qquad u_i=q_i+L+D .
\]
The following strict rank separations hold with high probability:
1. All filler \(b\)-th keys precede every logic \(\ell_i\)-th key.
2. All logic \(u_i\)-th keys at a gate \(i\) precede both logic \(\ell_{i+1}\)-th keys at its next gate \(i+1\).

For (1), the expected group count below key \(1/8\) is \(M/8\), at least \(M/8-5D\ge59D\) below \(\ell_i\). The probability of a count \(\ge\ell_i\) is at most \(\exp(-2(59D)^2/M)\). For (2), put a deterministic separator at key \((q_i+3L/2)/M\). The mean count in either group at gate \(i\) exceeds \(u_i\) by \(L/2-D=31D\); its mean in either group at gate \(i+1\) is below \(\ell_{i+1}\) by \(L/2-5D=27D\). Each failure is bounded by \(\exp(-2(27D)^2/M)=\exp(-23328d)\) or smaller. All separator keys are in \((0,1)\). No independence of different cutoff tests is asserted. Together with the pad errors and filler cutoff, the union bound is less than \(\varepsilon\) for our choice of \(d\) (use \(e^{-2d}<2^{-d}\) and \(b/8\ge 2d\)). The resulting event \(\mathcal U\), defined by the exact pad counts and rank separations 1–2, is checkable in uniform NC from the permutation alone. The real-valued keys and deterministic separators are only a way to prove its probability. In particular the event is unchanged by interleaving additional edges not belonging to the filler or logic groups.

## B. Two-copy robust integer recurrence

Define \(\widetilde B_i^t=b-p_{v_i^t}\), \(\widetilde C_i^t=b-p_{a_i^t}\), both within \(D\) of the corresponding desired budget on \(\mathcal U\). These are actual integer quantities, not continuous approximations. Define, in topological order for the analysis,
\[
 c_i^t=\min\left(\widetilde C_i^t,\ 
           \widetilde B_i^t-\sum_{j\in P_i}\sum_{s=0}^1 c_j^s\right).
\tag{B1}
\]
We now prove exact interval preservation for both replicas, without accumulating a rounding error along circuit depth.

A constant zero or one has, from (A2) and (B1), the indicated low or high count interval (a constant one's minimum of two budgets each within \(D\) of \(q_i+L\) is within the same interval).

Both NAND and unary NOT output zero precisely if all their inputs are one. In that case the predecessor sum in (B1) is \(2\sum_{j\in P_i}q_j+2|P_i|L\) up to error \(2|P_i|D\); by (A2) the gate residual lies in \([q_i-5D,q_i+5D]\). This is strictly below the clamp interval, so the resulting count is low. If at least one predecessor is zero, its two signal contributions are together at most \(2q_j+10D\). All others are at most \(2q_k+2L+2D\) (also valid bounds when zero). Thus the gate residual is at least
\[
 q_i+2L-13D>q_i+L+D .
\]
The clamp is the actual minimum, so the output is high and again within just \(D\) of \(q_i+L\). This proves the claimed invariant for both replicas. The factor two from broadcasting two independent replicas is important: with only one input copy, a low error from one gate can propagate through a succession of exact-threshold high gates. Here every high output, except the already controlled constant gates, is reset by its own clamp. All the quantities in (B1) are positive and smaller than \(M\).

## C. Literal physical greedy witness and degree completion

In every filler group take its first \(b\) edges, and in every logic group \((i,t)\) take its first \(c_i^t\) edges. This candidate is feasible at the filler resources (each has load \(b\)), and at the gate/clamp resources by the exact pad ledger and (B1). A rejected filler edge has its filler resource already saturated by earlier selected edges. A rejected logic edge either has its clamp saturated by its earlier selected own prefix and earlier filler pad, or its gate saturated by those gate pad edges, its earlier own prefix, and both selected groups from each predecessor. All selected pad edges precede the reject by rank separation 1 and \(c_i^t\ge\ell_i\). All selected incoming logic prefixes precede it by repeated rank separation 2 and \(c_j^s\le u_j\). Therefore the earlier-saturation certificate of README Section 2 applies physically, regardless of how the other edges interleave. Induction over the total priority order proves precisely this greedy set, not just approximate counts.

To maintain exactly the same capacity \(b\) even at the private vertices **while meeting the standard convention that \(b\) is at most degree**, pad their degrees as follows. Every old private vertex has exactly one genuine filler or logic edge. Let their number be \(P\), add \(r\in\{0,\ldots,6\}\) fresh private vertices so that \(P+r=7s\). There are already far more than \(7b\) old private vertices from the \(4h\) filler groups alone, so \(s\ge b\). Partition these \(7s\) vertices into seven labeled parts of size \(s\), with coordinates \((a,j)\), \(0\le a\le6\), \(0\le j<s\). For every integer \(z=0,\ldots,b-2\) and \(j=0,\ldots,s-1\), add the rank-seven private-only edge
\[
 \{(0,j),(1,j+z),\ldots,(6,j+z)\}
\]
where the second coordinates are modulo \(s\). For fixed \(z\) these form a perfect seven-partite matching, and across shifts all edges are distinct (coordinates at parts 0 and 1 recover \(j,z\)). No such edge is a genuine edge because genuine edges include a nonprivate resource. If \(r>0\), add one edge consisting exactly of the \(r\) fresh private vertices. That edge has rank at most six and is distinct. The private-only padding gives every old private vertex degree \(b-1\) in addition to its one genuine edge; it gives every newly added vertex degree \(b\). Thus every private degree is exactly \(b\). Each gate/clamp resource has at least \(16(b-K)\) pad incidences and its own \(M\) logic incidences. In fact (A2) gives \(K<b/2\), hence more than \(8b\) pad incidences; filler resources have degree \(16b\). So all capacities are literally \(b\) and at most degree.

Every private-only edge is accepted and private constraints can never reject any genuine edge: total incident degree equals capacity on every private vertex. Consequently the uniform random permutation of **all** edges, including these dummy edges, induces an exact uniform random permutation on the genuine edges, and the proof and event \(\mathcal U\) are unaffected. This completion is explicit, not implicit packing or a weighted shortcut. There are \(O(hb)\) genuine edges and private vertices, and at most \(O(hb^2)\) total physical edges and pins including the degree completion. For inverse-polynomial error the size is polynomial in \(h\); all integer indices and capacities have logarithmic bit length. The completion can be enumerated uniformly in NC using modular arithmetic on these explicit indices.

The designated gate's bit is recovered from either replica by comparing its actual count with \(q_i+L/2\), which strictly separates the signal intervals. The random-order event and the actual greedy-set certificate are NC-verifiable exactly as above; reading the decoded bit requires only a sum and comparison. Thus all the complexity conclusions in README Section 3 (including the distribution-only bounded-error implication) hold even in this genuinely uniform-capacity, rank-at-most-seven setting. This strengthening does not rely on the chain round bound, and does not assert that the rank-four chain itself has uniform capacities or that fixed \(b=3,5\) is difficult.

## D. Exact controls

The companion uniform_verify.py uses reduced integer scale parameters preserving the separation inequalities, actual two-copy gate broadcasts, literal filler subsets of prescribed size, and explicit private degree completion with uniform capacities. It checks full physical greedy prefixes, earlier saturation and robust bits under varied exactly known filler load perturbations and interleaved deterministic rank orders satisfying the relevant rank-event tests. The general Hoeffding scale and certificate above are analytic, not inferred from these finite examples. Run uniform_replay.sh for the independent exact output. The original source proof and its three fixture files are byte-identical.
