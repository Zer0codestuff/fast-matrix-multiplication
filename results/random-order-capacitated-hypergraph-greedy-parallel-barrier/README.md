# Random priorities do not parallelize arbitrary-capacity greedy hypergraph matching

**Theorem.** For every topologically numbered Boolean circuit of size \(h\) with bounded fan-in and fan-out, there is a uniform, polynomial-size explicit simple 5-uniform hypergraph with ordinary positive integer vertex capacities (all at most the corresponding degrees). The graph depends on the circuit description and input bits but not on its evaluation or the subsequently drawn order. With probability at least \(1-\varepsilon\) over an *exact uniformly random permutation* of its physical edges, the lexicographically first maximal capacitated matching encodes the circuit's answer. The graph and decoder are constructible in uniform NC (indeed logspace for fixed inverse-polynomial error).

Consequently, a uniform polynomial-work, polylog-depth algorithm that correctly produces the sequential greedy output with high probability on every such fixed graph under random priorities would place P in bounded-error randomized NC. If the permutation and output are available, the reduction also gives one-sided algorithms for both answers and a zero-error expected-polylogarithmic-depth algorithm with polynomial processors. Even sampling the greedy-output distribution to total variation error \(1/10\), without reporting the sampled permutation, would imply P is in bounded-error randomized NC.

For the literal November 2026 PB-bM batch-vote algorithm, a specialization of the same construction to a chain gives \(\Omega((m'/\log m')^{1/3})\) barrier rounds with high probability on explicit simple rank-four hypergraphs with \(m'\) physical incidences. This last round lower bound is unconditional. The broader parallel complexity implication above is conditional, and is not a PRAM lower bound without a complexity separation. Neither theorem applies to unit/fixed capacities or claims a hardware benchmark.

## 1. Scope and direct prior

* [Bakhshan, Grosu, Reinstädtler and Schulz, arXiv:2611.15615v1 (11 Nov 2026)](https://arxiv.org/html/2611.15615v1), Sections 1–2 and 4, Algorithm 1 (sequential exact greedy), Theorem 4.5 (batch-vote reproduces it for every order), Theorem 4.6 (expected linear work), and Theorem 4.8 (up to \(m\) rounds and \(O(m\log^2m')\) span). Section 4.4 explicitly leaves the random-order round improvement, including capacity and rank dependence, for future work. Their CUDA experiments are on capacities 1, 3 and 5, not our growing-capacity hard family. We preserve their algorithm and exact priority semantics.
* [Blelloch, Fineman and Shun, 2012](https://arxiv.org/abs/1202.3205), and [Fischer and Noever, 2017/2019](https://arxiv.org/abs/1707.05124), show polylogarithmic (ultimately logarithmic) round dependence for random-order exact greedy independent set. Applying this to the line graph yields the unit-capacity round bound, not a result for larger capacities. Fixed-adversarial-order lexicographic MIS P-completeness (Cook, cited as reference 22 in PB-bM) alone also says nothing about a random ordering.
* [Blelloch and Brady, SPAA 2025](https://doi.org/10.1145/3694906.3743313) gives the prior work-efficient unit-capacity maximal matching framework credited in PB-bM. Computing an arbitrary maximal solution or approximating an optimum is a different task from reproducing a given greedy run or its random output distribution.
* Boolean Circuit Value is the classical P-complete problem. We use its usual topologically listed NAND/NOT version with constants. Bounded fan-out two follows by replacing repeated signal uses with a binary tree of copies (each copy is two NOT gates); repeated operands of NAND can be replaced with a single NOT. This is a polynomial-size logspace transformation. No circuit obtained by solving its values is used.
* Direct current searches for random-order greedy capacitated matching hardness, hypergraph greedy dependence-depth lower bounds, and random-priority Circuit Value reductions found no equal-scope result. In particular, the named November paper distinguishes the known fixed-order hardness and known random unit-capacity improvement from its open general-capacity dependence depth. The theorem below gives a new high-probability simulation with randomly interleaved physical edges, not a fixed ordered-block reduction.

## 2. A random-order circuit compiler

Number the Boolean gates \(i=1,\ldots,h\) in topological order, with at most two distinct immediate predecessors and at most two immediate successors. Include the input bits as constant gates. Let \(P_i\) and \(S_i\) be the predecessor and successor sets. The permitted gate types are constants, unary NOT and binary NAND.

Choose an integer \(d\ge\lceil\log_2(4h/\varepsilon)\rceil\) with \(0<\varepsilon<1/2\), and set
\[
 M=256(h+1)^2d,\qquad q_i=\frac{i M}{h+1}.
\]
Thus \(q_i\) is integer, positive, and \(q_i+1<M\). Every gate gets one group of *M distinct physical edges*. Introduce separate vertices \(v_i,a_i\) (gate and clamp). For each \(k=1,\ldots,M\), the edge \(e_{ik}\) contains
\[
 \{v_i,a_i\}\cup\{v_j:j\in S_i\}
\]
and enough private degree-one vertices to bring its cardinality to five. All private vertices have capacity one. Every edge has at least one private vertex; all private vertices of different edges are distinct, so the hypergraph is simple and exactly 5-uniform. The broadcast hyperedge contributes one unit to its own gate and simultaneously one unit to each successor; there is no product of multiplicities or implicit edge list.

The clamp capacity is \(C_i=q_i+1\). Assign gate capacity
\[
 B_i=\begin{cases}
 q_i+x_i,&\text{constant bit }x_i,\\
 q_i+q_j+1,&\text{NOT of }j,\\
 q_i+q_j+q_k+2,&\text{NAND of distinct }j,k.
 \end{cases}
\]
The only incident groups at \(v_i\) are \(i\) and \(P_i\). All capacities are positive and at most degree: \(v_i\) has degree \((1+|P_i|)M\), \(a_i\) has degree \(M\), and each private vertex has degree one. There are \(hM=O(h^3\log(h/\varepsilon))\) explicitly listed edges, exactly \(5hM\) pins, and \(O(hM)\) vertices. Integer capacities have \(O(\log(hM))\) bits.

Draw a single uniform random permutation of these distinct edges. For the probability proof only, realize it by independent continuous uniform keys in \([0,1]\), sorted increasingly. Write \(U_{i,k}\) for the \(k\)-th key order statistic in group \(i\). Define the purely combinatorial event
\[
 \mathcal E:\quad U_{i,q_i+1}<U_{i+1,q_{i+1}}\quad(1\le i<h).
\tag{1}
\]
This test only uses the relative ranks in the permutation, and is uniform NC computable. It does not depend on the unknown gate values.

For \(t_i=i/(h+1)\), put \(\eta=1/(8(h+1))\). The number of group-\(i\) keys at most \(t_i-\eta\) is binomial with mean \(q_i-M\eta\); the number at most \(t_i+\eta\) has mean \(q_i+M\eta\). Hoeffding's inequality bounds the probabilities of the former count being at least \(q_i\), and of the latter being at most \(q_i\), by \(\exp(-2M\eta^2)=\exp(-8d)\) each. Outside these two bad events,
\[
 t_i-\eta<U_{i,q_i}<U_{i,q_i+1}<t_i+\eta
\]
(up to probability-zero equality). The windows are pairwise disjoint and increasing. A union bound gives
\[
 \Pr(\mathcal E^c)\le 2h e^{-8d}<\varepsilon .
\tag{2}
\]
No randomness in the hypergraph, no random circuit input, and no correlated priority assignment is required. Taking \(d=\Theta_C(\log h)\) makes the failure smaller than \(m'^{-C}\) for any prescribed fixed \(C\), with larger absolute constant in \(d\).

### The exact prefix witness

For analysis define \(y_i\in\{0,1\}\) to be the actual Boolean value of gate \(i\). Put \(c_i=q_i+y_i\). The elementary NAND identity
\[
  \min(1,2-u-v)=\operatorname{NAND}(u,v)
\]
for bits, and the unary NOT identity \(1-u=\operatorname{NOT}(u)\), give exactly, including constants,
\[
 c_i=\min\left(C_i,\ B_i-\sum_{j\in P_i}c_j\right).
\tag{3}
\]
Now consider the physical edge set \(F\) consisting of the first \(c_i\) edges of each group \(i\), in the order that was actually drawn. This set is feasible: the load at a gate \(v_i\) is \(c_i+\sum_{j\in P_i}c_j\le B_i\), at a clamp \(a_i\) it is \(c_i\le C_i\), and at a private vertex at most one.

Every edge outside \(F\) has a resource filled by earlier edges of \(F\):
* If \(c_i=C_i\), all the \(c_i\) selected group-\(i\) edges precede that rejected edge and already fill \(a_i\).
* Otherwise (3) fills \(v_i\). Own selected edges precede the rejected edge by definition. Every selected predecessor edge precedes it as well: for \(j<i\), event (1) implies \(U_{j,q_j+1}<U_{i,q_i}\) by transitivity. The rejected edge has within-group rank at least \(c_i+1\ge q_i+1\).

Thus \(F\) satisfies the exact greedy characterization. For completeness, for a feasible candidate set with this earlier-saturation property, induction in the given total order shows equality to SeqGreedy: each candidate edge is feasible when reached because the full candidate is feasible and all earlier choices agree; each noncandidate has an already full endpoint. This proves equality edge by edge, rather than only equality of cardinalities. In particular the group-\(i\) count is \(q_i+y_i\). The answer bit is just the final designated group's count minus its known \(q_i\).

The compiler uses replica IDs, capacities, group labels and the circuit wiring, but never evaluates the circuit. Critically, each successor reads the very same selected broadcast edges, rather than an independently sampled copy of a signal. Equation (3) is an exact integer count recursion, not a noisy threshold approximation or a simulation with exponentially decreasing signal sizes.

## 3. Uniform parallel complexity consequence

The standard polynomial-size circuit-value reductions produce a topologically numbered circuit with fan-in at most two in logspace; bounded fan-out two follows from the copy-tree construction above. All indices and capacities in the compiler are explicit polynomial integers. Enumerating all physical edges in parallel, and summing the output group indicator, are uniform NC tasks. Thus a uniform polynomial-work polylog-depth algorithm for exact random-order greedy capacitated matching on *every fixed input graph* would give a randomized NC circuit-value algorithm, by first sampling the permutation independently of the graph and then running that algorithm.

There is no need to assume a black-box ideal source of exact permutations in the computational implication. Assign independent random bit strings of length \(\lceil 4\log_2(m+1)\rceil\) to the \(m\) physical edges, check collisions in NC, and on no collision sort them by a uniform NC sorting network. Conditional on no collision the permutation is exactly uniform by exchangeability; a union bound makes collisions probability at most \(1/(2m^2)\). On collision declare failure (or repeat). Check (1) directly in rank space.

If the claimed greedy algorithm itself can fail or overrun its stated depth, truncate a trial at its stipulated polynomial-work/polylog-depth limit. Verify any returned set by the **exact earlier-saturation certificate** of Section 2. This verification is uniform NC: check all loads and, for each rejected edge, count returned incident edges with smaller priority at each endpoint (even a direct polynomial-work array of comparisons and sums suffices). Thus on success of (1) and the verification, the decoded answer is certain. With high probability the sampler, event and greedy algorithm all succeed. Trying independently again on failure yields a zero-error algorithm with expected polylog parallel time and polynomial processors; for a single truncated trial, accepting only a certified yes answer gives one-sided error, and likewise for the complementary decision problem. In particular P is in bounded-error randomized NC, and in the intersection of its one-sided yes/no variants under this certification. These are explicit consequences, not a claim that those classes are already known to equal or differ from P.

A sampler that returns only a set distributed within total variation \(1/10\) of the actual random-order greedy set also gives the bounded-error implication, without assuming that it exposes its random permutation. Indeed the event “the output group count is exactly \(q_i+1\)” distinguishes an encoded yes from no with probability error at most \(\varepsilon+1/10\). The zero-error certification in the preceding paragraph does not apply to this distribution-only model.

## 4. Literal batch-vote barrier on a chain

This is an additional unconditional lower bound on the actual algorithm, not an inference from the complexity conjecture. Take the chain of \(h\ge3\) gates consisting of a constant zero, followed by \(h-1\) NOT gates each reading its immediate predecessor. The construction above now has rank at most four, and can be made exactly four-uniform by private padding. Keep the same \(M,q_i,d,\eta,t_i\).

Recall PB-bM's synchronous semantics: at the start of a round each unsaturated resource votes for its earliest alive incident edges, up to its remaining capacity; edges with votes at every pin are roots, committed together. Then remove roots and remaining edges incident to a newly saturated resource. The priority prefixes are the invariant of the original algorithm (Theorem 4.5 and preceding lemmas). We count these actual round barriers rather than assuming a particular implementation of the intra-round primitives.

For each \(i\ge2\) let \(T_i\) be the initial cutoff at gate \(v_i\), the \(B_i=q_i+q_{i-1}+1\)-th key in the union of groups \(i-1\) and \(i\). Put \(s_i=(t_{i-1}+t_i)/2\). Counts of the combined \(2M\) independent keys below \(s_i\pm\eta\) have means \(q_i+q_{i-1}\pm2M\eta\). The lower bad event is count \(\ge B_i\), the upper bad event is count \(\le B_i-1\), both bounded by \(\exp(-4M\eta^2)\). Consequently, together with the group-window events from Section 2, with failure probability at most \(4h e^{-8d}\), simultaneously
\[
 U_{i-1,q_{i-1}+1}<T_i<U_{i,q_i}\qquad(2\le i\le h).
\tag{4}
\]
This expressly uses the physical initial vote lists; no independence between the overlapping cutoffs is assumed or needed for the union bound.

In round one, group 1 has exactly \(q_1\) roots (gate \(v_1\) votes for that many, its clamp and successor vote for all those roots). For group \(i\ge2\), denote by \(A_i\) the number of its edges in \(v_i\)'s initial vote prefix. By (4), \(A_i\le q_i-1\). All those edges get the other votes: the clamp votes for the first \(q_i+1\), and for \(i<h\), successor \(v_{i+1}\) votes beyond \(U_{i,q_i+1}\); private pins always vote for their live edge. These and only these \(A_i\) are roots of group \(i\). Set \(A_1=q_1\).

Each gate \(v_i,\ i\ge2\), has after commitment residual capacity
\[
 r_i=B_i-A_i-A_{i-1}>0.
\]
Indeed \(B_i-A_i\ge q_{i-1}+2\). Every clamp is unsaturated after round one, and except for private vertices incident to a root, no resource other than \(v_1\) has saturated. The rest of group 1 is rejected by \(v_1\). No other group's remaining edges are removed in this round.

For \(i\ge3\), the \(r_i\) previously voted but uncommitted edges at \(v_i\) are *all* in its left group \(i-1\): all its initial own-group votes were committed, and the predecessor's committed prefix of length \(A_{i-1}\) was inside its vote prefix by (4). These \(r_i\) left edges remain alive and constitute its entire next vote prefix. In particular no remaining edge of its own group \(i\) receives its gate vote after round one. Group 2 can change because group 1 was removed; otherwise the configuration is stalled.

Here is a simple locality induction. After round one no group \(i\ge2\) has had any further change (take the state at end of round one as baseline). If after some later round groups with indices \(\ge k\), \(k\ge2\), have not changed relative to that baseline, each \(v_i\) for \(i\ge k+1\) still has both of its incident group states unchanged and therefore still votes only left, exactly as just shown. No root in the next round can lie in group \(i\ge k+1\). Rejections from newly saturated resources can change at most the next neighboring group \(k+1\): all nonprivate nonclamp resources are incident to at most the two consecutive groups, and a saturation requires a newly committed root at the resource. Thus in the next round all groups \(\ge k+2\) remain unchanged. After round \(r\ge1\), all groups of index \(\ge2r\) still have their baseline states.

The final group \(h\) has only \(A_h<q_h\) committed edges in that baseline; the exact final result has \(c_h\ge q_h\) by Section 2 (and PB-bM correctness). Hence the algorithm cannot have terminated at any round \(r\) with \(2r\le h\). It performs at least \(\lfloor h/2\rfloor+1\) rounds.

For fixed arbitrary high-probability exponent choose \(d=\Theta(\log h)\). There are \(m'=4hM=\Theta(h^3\log h)\) pins. Therefore with high probability the actual round count, and hence span of this barrier-based algorithm, is
\[
 \Omega(h)=\Omega\left((m'/\log m')^{1/3}\right).
\]
The maximum capacity is \(O(M)\), growing with input; rank is four and each group is a real collection of distinct edges. This does not preclude stronger bounds for a fixed maximum capacity, nor is it a measured GPU time. It does refute an unrestricted extension of the unit-capacity polylogarithmic random-priority round result to arbitrary input capacities, even before asking for a work-efficient implementation.

## 5. Exact controls

The self-contained verifier constructs literal distinct hyperedges and positive capacities, runs sequential greedy and the synchronous batch-vote roots/deletions, checks the exact earlier-saturation certificate and circuit count recursion on certified group interleavings, and checks the physical initial-cutoff and stalled-tail states on chain examples. Small group interleavings are exhaustive up to internal replica relabeling; larger fixtures use specified deterministic interleavings and seeded permutations. These verify finite physical constructions, not the underlying complexity-class conjecture, the asymptotic probability estimate, or any device speed. The proof of (2) and (4) uses ordinary binomial Hoeffding, not experiments.

Replay from this directory using bash replay.sh (standard Python 3, no dependencies). Verify shasum -a 256 -c SHA256SUMS. See evidence.json for machine-readable counts and exact cases.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. Both the base and uniform-capacity replay fixtures were independently reproduced, including 139,619 literal interleavings and 288,107 uniform-capacity physical-edge checks. The circuit input is already topologically numbered. The probabilistic implication is conditional on a uniform efficient exact parallel algorithm, not an unconditional P≠NC lower bound. Capacities grow with input size; no fixed-small-capacity or actual hardware claim.
