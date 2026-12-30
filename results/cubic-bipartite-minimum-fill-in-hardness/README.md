# Arbitrarily large constant-factor hardness of minimum fill-in on cubic bipartite graphs

Research checkpoint, 29 December 2026. Pure graph-theoretic result. The hardness statement uses the named 2026 primary hardness theorem below; no numerical matrix, pivoting, flow solver, hardware or measured performance claim is made.

## Theorem and prior-art gate

For every fixed real approximation factor $r>1$, it is NP-hard to approximate either (i) the number of added edges in a smallest chordal completion, or (ii) the total number of edges in a smallest chordal completion, of a simple **3-regular bipartite graph**, within factor $r$. The approximation may return a completion or its value (with the usual one-sided factor guarantee). Under the cited 2026 hardness theorem, this rules out every fixed constant approximation under $P\ne NP$ alone.

In more quantitative form, there are absolute positive constants $a,A$ and, for each fixed positive integer $h$, a deterministic polynomial-time reduction from 3-SAT issuing a cubic bipartite graph G and positive integral scale s, or deciding directly a bounded-size precursor promise, such that in the constructed large cases:

* YES: a chordal completion of $G$ has at most $A s^2$ total edges.
* NO: every chordal completion introduces at least $a h^2s^2$ edges.

The polynomial degree may depend on $h$, and the scale threshold may also depend on $h$. The result is not a growing-factor lower bound.

**Direct sources.** We explicitly use Édouard Bonnet, *Constant-Factor Hardness of Treewidth and Related Parameters*, [arXiv:2612.04558v1, December 2, 2026](https://arxiv.org/html/2612.04558v1), Lemmas 3 and 5, plus the product calculation of Lemma 4, with citation to its underlying OpenAI [*Constant-factor hardness of uniform sparsest cut*, September 24 2026](https://github.com/openai/math/tree/main/preprints/Constant-factor-hardness-of-uniform-sparsest-cut-September-24-2026). Bonnet's theorem concerns the maximum-width objectives; its Corollary 2 and interval-completion observation do not establish this sum-of-edges theorem. Its equal-size gadget construction can cost order $ns^2$ solely within its $n$ expanders; the clique lower bound in its NO case is order $h^2s^2$. The new parts here are the variable-size port realization with weighted centroid, the tail mass control, and the sum-cost decomposition.

Earlier direct comparators: Wu–Austrin–Pitassi–Liu, [*Inapproximability of Treewidth and Related Problems*, JAIR 2014](https://doi.org/10.1613/jair.4030), arbitrary constant hardness under SSEH; Cao–Sandeep, [*Minimum Fill-In: Inapproximability and Almost Tight Lower Bounds*, arXiv:1606.08141](https://arxiv.org/html/1606.08141), no PTAS under $P\ne NP$, Theorem 1.1, and its distinction between added and total edges. Agrawal–Klein–Ravi's [nested-dissection approximation](https://www.contrib.andrew.cmu.edu/~ravi/KARR-focs90.pdf), and the later Natanzon–Shamir–Sharan [minimum-fill approximation](https://doi.org/10.1137/S0097539798336073), are credited for the classical graph-elimination/ancestor-neighbor accounting, not this hardness gap. December 2026 direct arXiv/GitHub title and full-scope searches found no equal-scope ordinary $P\ne NP$ result for cubic bipartite minimum fill and total chordal completion. The cited recent hardness precursor is an essential external theorem, not proved here.

## 1. Weighted Cartesian hierarchy with controlled volume

Bonnet's Lemma 3 supplies, for each fixed integer $h\ge1$, an NP-hard promise on rationally weighted undirected graphs $J$ with $\nu\ge2$ vertices. Write $\eta=1/40000$, $q=1-\eta$, and let $W=W(h)\ge1$ be a constant bound on the total nonnegative edge weight.

In YES there is a cut $U_*,\bar U_*$, both sides of cardinality at least $\eta\nu$, with crossing weight at most 1. In NO, every nonempty proper subset $U$ satisfies $w_J(\partial U)\ge h|U|(\nu-|U|)/\nu^2$. We may handle any bounded $\nu$ directly by enumerating cuts; the two cases are disjoint for all sufficiently large fixed $h$ (take $h\eta(1-\eta)>1$). Only arbitrarily large fixed $h$ will be used.

Choose an integer $d\ge2$ depending on $h,W$, to be specified below. Set $n=\nu^d$, $s=n^3$. On the Cartesian power $P=J^{\square d}$, an edge changing one coordinate along base edge $e$ has weight $w_J(e)/\nu^{d-1}$; its total edge weight is at most $dW$.

Round each positive weight $b_{xy}$ between distinct endpoints into $\lceil s b_{xy}\rceil$ parallel edges of a loopless multigraph $M$ on the same vertices. Let
$$
 R=\sum_{xy: b_{xy}>0}(\lceil s b_{xy}\rceil-s b_{xy}).
$$
Then $0\le R<n^2$, $R/s<1/n$, and $|E(M)|\le sdW+R$. All constructions and rounding are exact rational/integer operations of polynomial bit length for each fixed $d,h$.

**NO cut inequality.** For any $X\subseteq V(P)$, write $z=|X|/n$. The product cut inequality is $w_P(\partial X)\ge h z(1-z)$. For completeness: each coordinate fiber $Q$ is a copy of $J$, and if $t_Q=|Q\cap X|$, summing base inequalities gives $w_P(\partial X)\ge h\sum_Q t_Q(\nu-t_Q)/\nu^{d+1}$. For every ordered pair $x\in X,y\notin X$, replacing its coordinates in order crosses from $X$ to its complement at least once. A fixed fiber and ordered crossing contributes exactly $\nu^{d-1}$ such pairs, with the other free coordinates arbitrary. Thus $\nu^{d-1}\sum_Q t_Q(\nu-t_Q)\ge |X|(n-|X|)$; substitute. Rounding only increases cuts, so
$$
 |\partial_M X|\ge hs z(1-z). \tag{1}
$$

**YES hierarchy.** At depth $j=0,\ldots,d-1$, split each cell $L$ by membership in $U_*$ at coordinate $j+1$. Its two children are nonempty. Every depth-$j$ cell has $|L|\le q^j n$. Its crossing edges, denoted $E_u$ for cell-tree node $u$, have exact weighted sum $(|L|/n)w_J(\partial U_*)\le |L|/n$: group tuples by their other coordinates. Let $t_u$ be their rounded multiplicities in $M$ and $R_u$ the rounding error on those edges. Then
$$
 t_u\le s|L|/n+R_u,\qquad
 \sum_{\operatorname{depth}u=j} t_u\le s+R_j,\qquad
 \max_{\operatorname{depth}u=j}t_u\le s q^j+R_j,
 \qquad \sum_{j<d}R_j\le R, \tag{2}
$$
where $R_j=\sum_{\operatorname{depth}u=j}R_u$. The splitting edge sets are disjoint.

A terminal cell $L$ at depth $d$ has all coordinates restricted to one of the two sides. In one coordinate, grouping by the other restricted coordinates gives the **total weighted degree** in $L$ (including edges leaving (L)) at most $2W q^{d-1}$: there are at most $(q\nu)^{d-1}$ fibers, each contributes at most $2W/\nu^{d-1}$. Consequently,
$$
 |L|\le q^d n,\qquad
 \sum_{x\in L}\deg_M(x)\le 2sdWq^{d-1}+2R. \tag{3}
$$
Unlike a maximum-width argument, we need incident degree in each terminal cell and summability across levels.

## 2. Variable-size cubic bipartite realization

Use Bonnet's Lemma 5 literally: for each positive integer $b$ a deterministic polynomial-time construction gives a simple bipartite subcubic graph $F(b)$ of size at most (c b) (absolute $c\ge1$), minimum degree 2, edge expansion at least an absolute $\gamma>0$, whose degree-two vertices induce a disjoint union of at least $b+2$ edges. Its size is at least $b$. This follows there by subdividing each edge of an explicit cubic bipartite expander into a length-three path. We do not invent or assume expansion of arbitrary finite gadgets.

For each $x\in V(M)$ choose
$$
 b_x=\max\{\deg_M(x),\lceil hs/n\rceil,1\},\qquad
 F_x=F(b_x),\qquad \ell_x=|V(F_x)|.
$$
For each incident multiedge at $x$ reserve a different degree-two pair. For each multiedge $xy$, join the left port at $x$ to the right port at $y$ and the right port at $x$ to the left port at $y$. Connect all unused pairs cyclically within their own gadget, left endpoint of one to right endpoint of the next. At least two pairs remain; these are new edges since degree-two vertices induce exactly a matching. Thus $G$ is simple, bipartite, and every vertex has degree three. Each port has at most one external edge. Internal edges of $F_x$ are preserved.

Introduce $B= h+2dW+4$. Since $s=n^3\ge n$, $R<s$, and $\ell_x\le cb_x\le c(\deg_M(x)+hs/n+2)$,
$$
 N:=|V(G)|\le c B s. \tag{4}
$$
For the YES terminal cells, lift a cell $L$ to the union of its entire gadgets and denote its physical size $N_L$. Equation (3) gives
$$
 \max_L N_L \le c B q^{d-1}s+2cR. \tag{5}
$$
The graph construction does not use any YES-side information.

### Weighted NO cuts

Assign each physical vertex in $F_x$ weight $1/(n\ell_x)$, so each gadget has weight exactly $1/n$ and all vertices have total weight 1. For a cut $Y\subseteq V(G)$ write $p$ for its total weight and $t=|\partial_G Y|$. Round to whole gadgets by majority in each individual gadget, obtaining index set $X\subseteq V(M)$, fraction $z=|X|/n$, and $j$ moved physical vertices. The preserved internal gadget expansion gives $\gamma j\le t$. Each moved vertex changes at most one external edge, so (1) gives
$$
 2hs z(1-z)\le 2|\partial_M X|\le t+j.
$$
Also $\ell_x\ge b_x\ge hs/n$, so
$$
 |p-z|\le\sum_x {j_x\over n\ell_x}\le j/(hs).
$$
Therefore $hs p(1-p)\le hs z(1-z)+j\le (t+3j)/2\le (1+2/\gamma)t$. Put $\delta=(1+2/\gamma)^{-1}>0$; every physical cut satisfies
$$
 t\ge\delta hs p(1-p). \tag{6}
$$
This is the weighted analogue of the equal-size port argument; the physical graph itself is unweighted.

Any tree decomposition has a bag $D$ such that every component after removing $D$ has weight at most $1/2$: assign each vertex's weight to one bag containing it and use a weighted centroid of the decomposition tree. Combine the components with individual vertices of $D$ as parts. A single physical vertex has weight at most $1/n\le1/2$; a union of parts can be chosen with total weight between $1/3$ and $2/3$ (one part already of size at least (1/3), or accumulate smaller parts). Every crossing edge of that cut meets $D$. Cubic degree and (6) imply
$$
 3|D|\ge (2/9)\delta hs,\qquad
 \operatorname{tw}(G)+1\ge c_1 hs,\quad c_1=2\delta/27. \tag{7}
$$
Every chordal supergraph of $G$ has clique number at least $\operatorname{tw}(G)+1$. With $c_1hs\ge2$, it has at least $c_1^2 h^2s^2/4$ edges. Subtracting the original $3N/2\le 3cBs/2$, for large enough $s$ (only $h,d,W,c,c_1$ determine the threshold), every completion introduces at least
$$
 a h^2s^2,\qquad a=c_1^2/8. \tag{8}
$$

## 3. YES sum-cost chordalization

Use the depth-$d$ hierarchy from Section 1 lifted to whole gadgets. At an internal node $u$, remove a separator $S_u$ consisting of **both physical endpoints** of each original edge crossing its two child cells for which neither endpoint has already been selected at an ancestor. Disregard repeats. Each multiedge becomes two physical edges, so $|S_u|\le4t_u$. These sets are disjoint. Partition the remaining vertices into the residual terminal cells. Assign each vertex to its separator node or residual terminal cell, and order all assigned groups in a postorder of the cell tree (arbitrary order within a group). Complete the graph using this abstract vertex ordering: when a vertex is removed, connect every pair of its remaining neighbors. This yields a chordal graph; the ordering is a perfect elimination ordering of that graph. It suffices to count all its edges, including original ones.

We give the ancestor-neighbor debit explicitly. For any node $u$, let $P_u$ be the vertices in its lifted cell **not** selected by a strict ancestor. Every edge of the original graph from $P_u$ to its complement meets a strict-ancestor separator at its other endpoint: if that endpoint is outside the cell, their child split is at a strict ancestor, where any surviving crossing would select both endpoints; if it is in the cell but not $P_u$, it already is a strict-ancestor separator vertex. This includes empty groups.

For any pair $v,w$ joined in the completed graph there is an original path from $v$ to $w$ whose internal vertices precede both in the ordering, by induction over removal and path concatenation (erase cycles if needed). Hence:

* Groups of $v,w$ cannot be incomparable: a path out of their subtree must meet a later strict-ancestor separator distinct from both.
* If $v$ belongs to a strict-ancestor group of the group $u$ of $w$, then $v$ has an original neighbor in $P_u$. Indeed, $w\in P_u$, while $v\notin P_u$. The path cannot enter $P_u$ via a strict-ancestor vertex other than $v$, since that vertex is later than $w$. Its crossing into $P_u$ must immediately leave $v$.
* At a fixed depth $j$, the sets $P_u$ are disjoint. Any one ancestor vertex $v$ has original neighbors in at most three such sets. Its number of completed edges into groups at that depth is thus at most three times the maximum group size at that depth.

The first fact in particular bounds all completed edges by same-group pairs plus strict-ancestor pairs measured in the third fact.

For $0\le j<d$ use (2), and abbreviate $A_j=\sum_{\mathrm{depth}u=j}|S_u|$, $D_j=\max_{\mathrm{depth}u=j}|S_u|$. Then
$$
 A_j\le4(s+R_j)\le8s,\qquad
 D_j\le4(sq^j+R_j),\qquad
 \sum_{i<j} A_i\le4(js+R). \tag{9}
$$
The same-group pairs at all internal depths are at most
$$
 \frac12\sum_{j<d} A_jD_j
 \le 16s^2\sum_{j\ge0}q^j +16sR. \tag{10}
$$
Strict-ancestor pairs ending at internal depths total at most
$$
 \sum_{1\le j<d}3D_j\sum_{i<j}A_i
 \le48s^2\sum_{j\ge1}(j+1)q^j
       +48s(d+1)R. \tag{11}
$$
Here $R\le s$ and $\sum_j R_j\le R$; the bound uses actual disjoint crossing sets rather than charging their rounding errors repeatedly.

At the terminal cells, same-group pairs plus strict-ancestor pairs are at most
$$
 \big(\tfrac12N+12(ds+R)\big)\, \max_L N_L
 \le cB' s\,(cBq^{d-1}s+2cR), \tag{12}
$$
where we can take $c B'=cB+12(d+1)$, using (4) and (5). In particular there is an absolute constant $C_2$, depending only on $c$, such that (12) is at most
$$
 C_2(B+d+1)^2q^{d-1}s^2+
 C_2(B+d+1)sR.
$$

Choose $d\ge2$, as a function only of $h,W$, large enough that
$$
 (B+d+1)^2 q^{d-1}\le1.
$$
This always exists since $B=h+2dW+4$ is affine in $d$. For all sufficiently large $n\ge B+d+1$, the rounding terms in (10)–(12) are bounded by absolute multiples of $s^2$, since $R<s/n$. The infinite sums in (10) and (11) are finite constants depending only on the fixed $\eta$. Therefore a single absolute $A$, independent of $h,W,d,n$, bounds the total YES edge count by $A s^2$, as asserted.

This sum-cost argument is essential: multiplying the maximum separator size by the full physical size would introduce the unbounded factor $dW+h$, and equal-size gadget padding introduces another factor $n$.

## 4. Gap, complexity and scope

Given any fixed $r>1$, choose the integer $h$ so large that $a h^2>r A$ and $h\eta(1-\eta)>1$. Next choose $d$ by Section 3, with (h,W(h)) fixed. All constants and tree-size thresholds are now fixed. For sufficiently large $n$, (8) and the YES bound distinguish the two cases from either objective's $r$-approximate value: in YES the returned value is at most $rAs^2$, in NO it is at least $ah^2s^2$. If the product size is below the fixed threshold, then $\nu$ is bounded by a constant depending on $r$; directly enumerate all cuts of the original $J$ and decide its promise using Lemma 3. Thus there is no need to assume that the starting reduction always has unbounded output size.

The Cartesian power has (
u^d) vertices, $s=n^3$, the port budget has $O_{h,d,W}(s)$ total size, each gadget is constructed in polynomial time in its parameter, and every intermediate weight is rational with polynomial binary size. For each fixed $r$ the entire reduction is deterministic polynomial time. This proves the claimed hardness implication via the named primary theorem, for both objectives on the same cubic bipartite instances. No growing-factor hardness, numerical kernel, runtime measurement or approximation algorithm is implied.

## Reproduction

The 24,660 companion exact finite controls check the literal weighted Cartesian cuts and degree mass, the variable-size cubic port graph and weighted cut ledger, and the physical postorder chordalization/ancestor-neighbor debit. The infinite hardness implication rests on the proof and named external theorem, not on finite testing.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 24,660 exact controls/counters; these finite checks supplement the proof. The hardness invokes the explicitly cited recent weighted-product hardness theorem. The result is a graph completion theorem, not a numerical elimination or matrix-factorization algorithm.
