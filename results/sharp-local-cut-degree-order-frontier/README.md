# The degree/order locality frontier for locally optimal cuts and edge-potential problems

**Theorem.** For every finite simple undirected graph on $n$ vertices with maximum degree at most a known bound $\Delta$, a locally optimal cut can be computed deterministically in the standard LOCAL model in
$$
\widetilde O\!\left(\min\{\Delta,\sqrt n\}\right)
$$
rounds for $\Delta\ge1$, with zero rounds when $\Delta=0$. Here a cut is locally optimal if every vertex has at least as many opposite-labeled as equally labeled neighbors. The model has unique polynomial-bit IDs, known $n,\Delta$, synchronous communication and unrestricted local computation and message size. The same upper bound therefore holds in the randomized model. For the class of graphs with maximum degree **at most** $\Delta$, the dependence on $(n,\Delta)$ is optimal up to polylogarithmic factors by Balliu et al.'s lower bound, including against quantum LOCAL algorithms (in its nontrivial range). For an input class specified by exact maximum degree, the matching lower is asserted only in their stated range $\Delta\le cn$, fixed $c<1$.

This closes the polynomial gap explicitly identified in Section 1.1 of Balliu, Boudier, d'Amore, Kuhn, Olivetti, Schmid and Suomela, *Distributed Algorithms for Potential Problems* (PODC 2026), [arXiv:2507.12038v4](https://arxiv.org/html/2507.12038v4). Their Corollaries 3.8 and 3.13 give randomized $O(\Delta^2\log^6 n)$ and deterministic $\widetilde O(\Delta^2\log^8 n)$ rounds respectively; Theorem 5.2 and Corollary 5.6 give the lower bound $\Omega(\min\{\Delta,\sqrt{n(1-\Delta/n)}\})$. For a degree cap, apply that lower at degree $\min(\Delta,\lfloor n/2\rfloor)$; this retains the asserted polynomial dependence. The December 29, 2026 check of arXiv, the authors' [publication page](https://jukkasuomela.fi/potential-problems/), current follow-up and GitHub searches found no equal-scope improved upper bound. The threshold-increasing cluster method is credited to Balliu et al.; the new step is a spatially truncated replay of every individual minimal improving action, with a coupled degree/volume bound, not their two successive action-localization steps. We use Ghaffari--Grunau's [near-optimal deterministic network decomposition, FOCS 2024](https://arxiv.org/abs/2410.19516) as a standard subroutine, not a new decomposition result.

This is a theorem on communication **rounds**, not local computation, message count, GPU performance, global maximum-cut optimization, or a practical network implementation.

## 1. A direct spatial replay lemma

Let $x:V\to\{0,1\}$ be any labeling, $P(x)$ its number of cut edges, $x^A$ the result of flipping precisely the vertices in $A$, and $g_x(A)=P(x^A)-P(x)$. A nonempty flip $A$ is inclusion-minimal at threshold $b>0$ if
$$
g_x(A)\ge b|A|,\qquad
g_x(T)< b|T|\quad(\varnothing\ne T\subsetneq A).
$$
Any improving set at this threshold contains such an inclusion-minimal improving set, evaluated in the same current labeling. No bound on its diameter is imposed.

For disjoint $S,T$ with union $A$, let $E(S,T)$ denote edges joining the two subsets, and assign $s_e=+1$ when edge $e$ is uncut in $x$, $s_e=-1$ otherwise. Then exactly
$$
g_x(S)+g_x(T)-g_x(A)=2\sum_{e\in E(S,T)}s_e .
$$
If $A$ is inclusion-minimal at $b$, this implies for every $S\subseteq A$
$$
g_x(S)\ge b|S|-2|E(S,A\setminus S)|. \tag{1}
$$
For $S=A$ this is the assumed improvement, and for $S=\varnothing$ both sides are zero; for a nonempty proper subset use the strict upper bound on the improvement of its proper complement. Thus every spatial fragment of a large minimal improving action keeps its proportional gain apart from its *actual* cross-boundary edges.

Consider an arbitrary chronological sequence $A_1,\ldots,A_H$ of flips, each inclusion-minimal for its own threshold $b_i\ge b\ge1/4$ in the actual preceding labeling $x_{i-1}$, where $x_i=x_{i-1}^{A_i}$. Write $F=\sum_i|A_i|$. Telescoping the true cut potential gives
$$
F\le |E|/b\le4|E|. \tag{2}
$$
Let $v$ be any vertex touched by some action. Write $L_j=\{u:\mathrm{dist}(u,v)=j\}$, $B_r=\bigcup_{j=0}^r L_j$, $a_j=|L_j|$, and
$$
f_j=\sum_i |A_i\cap L_j|,\quad F_r=\sum_{j=0}^r f_j\ge f_0\ge1 .
$$
Unreachable vertices are outside all balls and cause no issue. For fixed $r\ge1$, form a new replay from the **initial** labeling $x_0$ by flipping only $S_i=A_i\cap B_r$ at every original step, including empty steps. Write $y_i=y_{i-1}^{S_i}$. For every $u\in B_r$, $y_i(u)=x_i(u)$, by induction on $i$. Compare the actual replay gain $g_{y_{i-1}}(S_i)$ with the hypothetical gain $g_{x_{i-1}}(S_i)$: all edges internal to $B_r$ give identical contributions; only edges from $S_i$ to the complement of the ball may differ, by at most two each. All such edges have endpoints in $L_r,L_{r+1}$. In (1), the exceptional edges from $S_i$ to $A_i\setminus S_i$ are another subset of these same boundary edges. Let $d_r=\min(\Delta,a_{r+1})$. Since an inner vertex has at most $d_r$ boundary neighbors (the graph is simple), we obtain
$$
 P(y_H)-P(x_0)\ge bF_r-4d_r f_r . \tag{3}
$$
The estimate is on full cut gains, not only edges inside the ball. Replaying only fragments is essential: it preserves every interior label at every time without demanding that a complete original action fit in the ball.

Suppose $4d_r f_r\le\epsilon F_r$ for some $0<\epsilon<b$. Let $C=\{u:y_H(u)\ne x_0(u)\}\subseteq B_r$, the set of vertices flipped an odd number of times in the replay. Then $0<|C|\le F_r$, since (3) gives a strictly positive gain. Moreover
$$
 g_{x_0}(C)\ge (b-\epsilon) F_r\ge (b-\epsilon)|C|. \tag{4}
$$
Thus a single improving flip in the initial labeling exists within the ball.

## 2. Selecting a radius at the optimum degree/order scale

For $n\ge2$ set $M=2n(n-1)$ and $D=1+\lceil\log_2(M+1)\rceil$. Then $F\le M$, and $\log F<D$ (natural logarithm). For every $r\ge1$,
$$
\frac{f_r}{F_r}=1-\frac{F_{r-1}}{F_r}\le \log(F_r/F_{r-1}).
$$
Therefore the sum of these fractions over any initial interval of radii is at most $\log(F/F_0)<D$. If every radius $r=1,\ldots,R$ violates the quiet-boundary condition, then all $d_r>0$ and
$$
 D>\sum_{r=1}^R\frac{f_r}{F_r}>\frac{\epsilon}{4}\sum_{r=1}^R\frac1{d_r}
 \ge\frac{\epsilon}{4}\max\{R/\Delta,R^2/n\}. \tag{5}
$$
Indeed $d_r\le\Delta$, and $d_r\le a_{r+1}$; by Cauchy--Schwarz,
$\sum_{r=1}^R 1/a_{r+1}\ge R^2/\sum_{r=1}^R a_{r+1}\ge R^2/n$.
The latter uses *unweighted physical layer sizes*, while the fractions on the left count repeated flips; these are not conflated.

In particular, for integer $K\ge1$, choose $\epsilon=1/(8K)$ and
$$
 R=\min\{1+32K D\Delta,\ 1+\lfloor\sqrt{32K D n}\rfloor\}. \tag{6}
$$
At least one of the two lower bounds in the maximum in (5) now exceeds $D$ after multiplication by $\epsilon/4$, contradicting the strict inequality. Thus for every touched vertex, there is an improving flip in its radius-$R$ ball by (4). Notice that the radius bound does **not** multiply an action diameter by an auxiliary graph distance; it applies to any length and any spatial diameter of the original actions. Both degree and order branches follow from the same spatial proof. For an isolated touched vertex no strict local gain is possible, but the argument itself also handles zero-size outer layers without any reciprocal of zero.

## 3. Deterministic decomposition and irreversible phase certificates

Fix a known integer cap $K=O(\log(2n))$ on the number of colors in Ghaffari--Grunau's deterministic decomposition theorem. Set $R$ by (6) using this cap, *before* running the decomposition. On the power graph $G^{2R+3}$, obtain a partition into clusters (cores) of diameter $O(\log n)$ in that graph, colored with at most $K$ colors so distinct cores of the same color have no edges between them in the power graph. The algorithm takes $\widetilde O(\log^2 n)$ power-graph rounds. Each such round can be simulated in $2R+3$ ordinary LOCAL rounds by forwarding messages within the corresponding radius; unbounded message size and unique IDs suffice. We may use unused colors as empty phases.

For each core $Q$, let $H_Q=N_R[Q]$ be its closed radius-$R$ enlargement. Read all edges incident to $H_Q$ and the labels on their endpoints using one additional halo. Distinct cores of one color have original graph distance $>2R+3$; hence their enlarged regions have no common vertices and no touching edges. Their read halos are also disjoint. The diameter of the gathered neighborhood in the original network is $O(R\log(2n))$, including paths through other cores if necessary. A designated core leader can collect this radius of data and publish its result in $O(R\log(2n))$ LOCAL rounds.

Start from arbitrary labels, for example all zero. For phases $i=1,\ldots,K$, let
$$
 b_i=\frac14+\frac{i-1}{4K}.
$$
In parallel for each core of color $i$, the leader computes a maximal chronological sequence of inclusion-minimal flips at threshold $b_i$, supported in $H_Q$, keeping the outside labels fixed. All neighbors needed for the gain computations are in the gathered halo. At every iteration, if an improving subset exists in the region, select an inclusion-minimal one; exhaustion over finite subsets is allowed. All gains are strict positive integers, so the sequence terminates. The leader broadcasts the final labels. No two same-phase regions have interacting gain contributions, so the parallel updates coincide with any concatenation of their actual sequences, and every flip is inclusion-minimal on the **global** current graph: every proper subset is within the same region and its full incident-edge gain was checked. The phase ends with no $b_i$-improving subset anywhere in each enlarged region of color $i$, with respect to the actual post-phase labeling.

We prove the final labeling is locally optimal. If some vertex $v$ is unhappy, flipping it alone strictly increases the cut by an integer at least 1. Let $j$ be the color of its original core. Consider the actual post-phase-$j$ labeling and the concatenation of all later flips, followed by this final singleton. When $j<K$, every action in this sequence is inclusion-minimal for a threshold at least
$b=b_{j+1}=b_j+1/(4K)$; the final singleton has this property as well. If $j=K$, use $b=b_K+1/(4K)=1/2$ for the singleton alone. In both cases $v$ is touched and $b-\epsilon>b_j$. Sections 1--2 therefore produce a nonempty $b_j$-improving set in the post-phase-$j$ labeling within $B_R(v)\subseteq H_Q$, a contradiction to maximality of that phase. No past label is presumed frozen, and no success probability or global termination detection is needed.

The total round count is
$$
\widetilde O(R\log^2 n)
=\widetilde O\!\left(\min\{\Delta\log^4(2n),\sqrt n\log^3(2n)\}\right),
$$
where in the displayed expression the tilde on the right can be taken to hide only polylogarithms of logarithms, using the cited decomposition theorem. This includes the initial power-graph neighborhood discovery, the decomposition, and the $K$ gather/compute/broadcast phases. As usual for LOCAL, arbitrary finite computation at one node during a round is free. The stated algorithm is deterministic and exact; it does not merely increase expected cut size. Together with the cited lower, the theorem follows.

## 4. Extension to the full edge-potential setting

The same spatial replay argument applies to the broader class of locally optimal problems on edges (LOPEs) in Balliu et al., Appendix A, Definition A.2. In particular, consider arbitrary finite local strategy sets (possibly dependent on the input vertex and its degree) and an objective
$$
P(x)=\sum_{\{u,v\}\in E}\phi_{\{u,v\}}(x_u,x_v)
$$
where each term ranges over an interval of length at most $\Gamma$. A vertex controls its individual strategy; in the LOPE model this includes all of its owned half-edge labels. There are no additional global feasibility constraints. Assume a known $\lambda>0$ such that every non-locally-optimal vertex has some unilateral update with gain at least $\lambda$; as in the original LOPE definition this can be taken from the finite local problem description. Set $W=\max\{1,\lceil\Gamma/\lambda\rceil\}$. For rational or integer edge potentials the algorithm uses exact finite computations; the stated abstract LOCAL model also permits the exact given finite utility evaluations.

There is a deterministic LOCAL algorithm for this full class with round complexity
$$
\widetilde O\!\left(\min\{n,\Delta W,\sqrt{nW}\}\right) .
$$
For comparison, Balliu et al. Theorem A.11 gives randomized $O((\Delta/\lambda')^2\log^6 n)$ in their normalized edge-range-one convention, with $\lambda'=\lambda/\Gamma$, followed by polylogarithmic derandomization cost. The new upper improves the polynomial dependence in both the degree and the edge-range-to-gain ratio; the min with $n$ is always available because LOCAL permits gathering an entire connected component. We do not assert a matching lower bound in the additional $W$ parameter.

To verify the extension without assuming binary flips, rescale potentials by $1/\lambda$ and shift edge constants; each edge contribution now lies in $[0,W]$. An action $A$ specifies an actual new strategy at each vertex in its nonempty support, different from its previous strategy. Select an inclusion-minimal support among **all** threshold-improving relabelings, retaining the actual new strategies. For a proper subset, keeping just those prescribed new strategies changes precisely that subset, hence violates the threshold by minimality. For a split $S,T$ of $A$, the difference between the sum of the two fragment gains and the full action gain is supported exclusively on $E(S,T)$. Per such edge it is the mixed difference of four values in $[0,W]$, of magnitude at most $2W$. This replaces (1) by $g(S)\ge b|S|-2W|E(S,T)|$; no symmetry of the edge tables is required.

Replay every action's actual new strategy assignments, restricted to the ball. Inside the ball the strategies equal the original at every step because outside vertices cannot write them. An edge across the boundary changes its gain by at most $2W$, so (3) becomes $P(y_H)-P(x_0)\ge bF_r-4W d_r f_r$. The final changed support, although no longer a parity set, is still at most $F_r$ and is nonempty for positive gain. Also $F\le4W|E|$ by the scaled potential budget and density threshold. Replace $M$ by $2Wn(n-1)$ and the two terms in (6) by $1+32K D W\Delta$ and $1+\lfloor\sqrt{32K D Wn}\rfloor$. The proof of (5) now uses $\epsilon/(4W)$ rather than $\epsilon/4$. The same increasing thresholds and power-graph phases therefore work, and the final appended singleton is an actual improving unilateral assignment of scaled gain at least one, not a required flip. For $W\ge n$ use the trivial whole-component gather instead; otherwise $D=O(\log(2n))$, giving the displayed bound. This also covers edge-dependent finite utility tables and block strategies with arbitrarily many local labels. The binary cut problem is the special case $W=1$.

## 5. Reproduction

Run `bash replay.sh` (Python 3 standard library). The verifier enumerates literal small labeled simple graphs and all minimal action/fragment inequalities, simulates chronological full and truncated flip sequences using exact integer gains and rational thresholds, checks every relevant ball and parity support, and tests the integer radius/quiet-shell inequalities on generated layer/flip-count profiles. It also checks actual separated-region phase concatenation and maximality on small instances, and arbitrary ternary edge-utility table relabeling with exact integer gains, not just flips. These are exact finite checks of the proof mechanisms, not a substitute for the universal proof, nor a runtime measurement. No external files or network required.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 95,268 exact controls/counters; these finite checks supplement the proof. The matching degree/order lower is the cited degree-cap family; the further strategy/weight theorem has no matching weight-dependent lower claim.
