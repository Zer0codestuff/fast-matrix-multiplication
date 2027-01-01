# A bounded-core theorem for all odd-path edge inducibility, sharp five-vertex paths, and an unbounded conjecture refutation

Frozen 1 January 2027 UTC. Pure finite extremal subgraph counting, not a graph-solving or path-finding algorithm, estimator, or hardware result. Pending independent current-primary/proof review.

## 1. Statements

Let $\rho(P_k,m)$ be the maximum number of vertex subsets inducing the $k$-vertex path in a finite simple graph with exactly $m$ edges. Isolated vertices make no difference. Wang, Zhao and Lu, *Edge Version of the Inducibility via the Entropy Method*, EJC 33(2) (2026), P2.17, arXiv:2509.17502v2, Conjecture 1.10 (arXiv numbering), conjecture

$$
 \rho(P_{2l+1},m)=(1+o(1))\,4\left(\frac{m}{2l+2}\right)^{l+1}
 \qquad(l\ge 2\ \text{fixed}).
 \tag{1}
$$

We prove three results together.

**Theorem A (bounded core, all odd paths).** For every fixed integer $l\ge2$:

1. There is a constant $C_l>0$, given by a maximum of a particular explicit homogeneous polynomial on a compact finite-dimensional simplex described in Section 2, such that
   $$
   C_l m^{l+1}-O_l(m^l)\le\rho(P_{2l+1},m)\le C_l m^{l+1}+O_l(m^{l+2/3}).
   $$
2. There is an integer $B_l$ independent of $m$ such that **every extremal graph for $\rho(P_{2l+1},m)$ has a vertex cover of size at most $B_l$**. In particular its non-isolated vertices outside a bounded core form independent classes of identical neighborhoods in that core. This exact structural conclusion, not just an asymptotic approximation by a bounded core, is the main general theorem.
3. Near extremizers can be made bipartite with one bounded shore by deleting $O_l((\varepsilon+m^{-1/3})m)$ edges if their count is at least $(C_l-\varepsilon)m^{l+1}$ and $\varepsilon+m^{-1/3}$ is sufficiently small (depending on $l$).

**Theorem B (exact $P_5$ for large $m$).** For all integers $m\ge 10^{18}$ (a deliberately loose threshold),

$$
 \rho(P_5,m)=g(m):=\max_{0\le y\le \lfloor m/2\rfloor}
                y\left\lfloor\frac{(m-2y)^2}{4}\right\rfloor .
 \tag{2}
$$

Every extremizer is, up to isolated vertices, an unbalanced blow-up of $P_5$: the vertices in positions 2 and 4 are singletons $a,b$; the positions 1,3,5 have sizes $x,y,z$ and consist respectively of vertices adjacent only to $a$, to both $a,b$, and only to $b$. There are no other edges. Here $x+2y+z=m$, $|x-z|\le1$, and $y$ is a nearest integer to $m/6$, with the two possibilities both optimal if $m\equiv3\pmod6$. Thus $C_2=1/54$, proving (1) at $l=2$. There is also deletion-only stability with $O((\varepsilon+m^{-1/3})^{1/2}m+1)$ edge deletions to a balanced-ratio member of this family when the number of copies is at least $(1-\varepsilon)m^3/54$.

**Theorem C (unbounded-factor refutation of (1)).** For every integer $l\ge4$,

$$
 \rho(P_{2l+1},m)\ \ge\ (l+1)
               \left(\frac{m}{2l+2}\right)^{l+1}-O_l(m^l).
 \tag{3}
$$

This disproves (1) for every odd path with at least nine vertices, and the factor between our lower coefficient and the conjectured coefficient is $(l+1)/4$, unbounded as $l\to\infty$.

The universal bounded-core conclusion and exact asymptotic reduction hold also for $P_7$, but we do not claim its numerical coefficient, nor numerical sharp coefficients for all higher odd paths. The structural reduction is not presented as an algorithm or complexity improvement.

## 2. A finite polynomial for the asymptotic constant

Fix $l\ge2$. For a finite anchor set $A$, assign weights $w_T\ge0$ to its nonempty subsets $T$ subject to the budget

$$
 \sum_{\varnothing\ne T\subseteq A}|T|w_T=1.
 \tag{4}
$$

For an ordered tuple of distinct anchors $\mathbf a=(a_1,\ldots,a_l)$, with underlying set $S$, define $W_{\mathbf a}(U)=\sum_{T:T\cap S=U}w_T$. Let

$$
 \Phi_l(w)=\frac12\sum_{\mathbf a}
 W_{\mathbf a}(\{a_1\})
 \left(\prod_{j=1}^{l-1}W_{\mathbf a}(\{a_j,a_{j+1}\})\right)
 W_{\mathbf a}(\{a_l\}).
 \tag{5}
$$

The trace sets in each product are distinct since $l\ge2$ and the anchors are distinct. If a bipartite graph has shore $A$, with $s_T$ vertices on the other shore whose neighborhood is $T$, the number of induced $P_{2l+1}$ having their even positions in $A$ is exactly $\Phi_l(s)$. Every factor counts the choices for the corresponding odd vertex; choices from different factors cannot coincide because their traces on $S$ differ. All within-shore pairs are nonedges; the displayed traces force exactly the adjacency pattern of the path. Each unordered copy contributes two orientations and no others. The edge budget is $\sum |T|s_T$. Thus the normalization in (4) makes $\Phi_l$ homogeneous of degree $l+1$ in the edge count.

Let $C_l$ initially be the supremum of (5) over all finite anchor sets and weights satisfying (4). It is positive: for $l$ distinct anchors in a row use private types $\{a_1\},\{a_l\}$ with weights $2/(2l+2)$ each, and the $l-1$ consecutive-pair types with weights $1/(2l+2)$ each. This yields

$$
 C_l\ge c_l:=\frac4{(2l+2)^{l+1}}.
$$

It is finite: writing $d_i=\sum_{T\ni i}w_T$, we have $\sum_i d_i=1$. For any anchor tuple and any fixed anchor position $j$, the product in (5) is bounded by

$$
 d_{a_j}^2\prod_{i\ne j}d_{a_i}.
 \tag{6}
$$

Indeed assign odd positions $0,\ldots,l$ to neighboring anchors: the $j$th anchor receives both positions $j-1,j$; each earlier anchor $i<j$ receives position $i-1$, and each later anchor $i>j$ receives position $i$. These are exactly all $l+1$ odd positions without repetition. Every assigned type is counted in the corresponding $d_i$. Summing while ignoring distinctness gives a finite bound (e.g. $\Phi_l\le1$).

**Finite support.** The part of (5) containing a given anchor $i$ is at most $l d_i^2$, by (6) summed over its at most $l$ positions and all other anchors. Delete $i$ from every type, merging resulting types and discarding the empty type. The budget declines by exactly $d_i$. All path terms not using $i$ are unchanged, because the traces on their chosen anchors are unchanged. The value remaining before rescaling is therefore at least $\Phi_l-l d_i^2$. If $F=\Phi_l(w)$, $0<d_i<F/(2l)$ and $d_i<1$, rescaling to budget one gives

$$
 F_{\rm new}\ge\frac{F-l d_i^2}{(1-d_i)^{l+1}}
       >F.
 \tag{7}
$$

For the strict inequality use $l d_i^2<F d_i/2$ and $(1-d_i)^{l+1}\le1-d_i$. Zero-degree anchors may simply be discarded. Starting with any $F\ge c_l$, repeatedly delete anchors with $d_i<c_l/(2l)$ and rescale. The value never decreases, and the process terminates because each step removes an anchor. Every remaining positive degree is at least $c_l/(2l)$, so there are at most $K_l=\lceil 2l/c_l\rceil$ anchors. Values below $c_l$ cannot raise the supremum, and the positive example reaches at least $c_l$. Consequently

$$
 C_l=\max_{w_T\ge0,\ \sum_{T\subseteq[K_l],\ T\ne\varnothing}|T|w_T=1}
           \Phi_l(w).
 \tag{8}
$$

The maximum exists because the simplex is compact. This bounded-dimensional formula is a mathematical structural statement, not an optimization procedure.

For later use the deletion argument is quantitative. If $F\ge c_l/2$, deleting a positive degree $d<c_l/(4l)$ gives $F_{\rm new}\ge F(1-d/2)/(1-d)$, hence increases $F$ by at least $c_l d/4$. The sum of the relative degrees removed in such a sequence is at most $4(C_l-F_{\rm initial})/c_l$. The total lost fraction of the original edge budget is at most that sum (a later degree fraction is measured relative to its smaller current budget). The terminal anchor count is at most $\lceil4l/c_l\rceil$.

## 3. Asymptotic reduction of arbitrary graphs

Let $G$ have $m$ edges, and use degree $d(v)$ (sum of degrees $2m$). Count paths by either orientation; losing a factor two in error estimates is harmless. In an induced $P_{2l+1}$ call the vertices in its even positions anchors, and those in odd positions the odd vertices.

Take $D=m^{2/3}$ and $H=\{v:d(v)>D\}$, so $|H|\le2m^{1/3}$. Paths having a low-degree anchor are at most $O_l(m^l D)$: for a fixed anchor tuple, the assigned-neighbor bound analogous to (6) counts choices for all odd positions, charging two to the specified low anchor and one to each other anchor. Summing its squared degree over the low vertices gives at most $D(2m)$; each other anchor contributes at most $2m$. Sum over the $l$ possible designated low positions.

Paths having any odd vertex in $H$ are at most $O_l(|H|m^l)$. Indeed fix its odd position $j$ (numbering the odd vertices from $0$ to $l$) and that vertex, at most $(l+1)|H|$ choices. For each anchor tuple, charge the remaining $l$ odd vertices one per anchor: anchors $i\le j$ receive position $i-1$, and anchors $i>j$ receive position $i$. The bound for choices is exactly $\prod_i d(a_i)$, whose sum over all anchor tuples is at most $(2m)^l$.

Both exceptional categories total $O_l(m^{l+2/3})$. Every other path has all its anchors in $H$ and odd vertices outside $H$. Delete edges within either shore to obtain the bipartite crossing graph $G'$. None of these particular induced paths is lost: each uses only crossing edges, and deleting non-path pairs cannot destroy it. Let $m'$ be the number of crossing edges. By Section 2 the count in this orientation category is at most $C_l(m')^{l+1}\le C_l m^{l+1}$. This proves the claimed upper bound.

For the lower bound choose a maximizer of (8), and give the other shore $\lfloor mw_T\rfloor$ vertices of every type $T$. By (4) its edge count is at most $m$. The path count in the chosen orientation category is $C_l m^{l+1}-O_l(m^l)$, by the finite polynomial (5) and rounding each of a bounded number of coordinates by less than one. Add disjoint copies of a single edge to fill the missing edge count, which cannot decrease the count of paths with at least five vertices. This proves the lower bound and exact leading coefficient formula (8).

Quantitative pruning also proves the bounded-shore approximation. Suppose $G$ has at least $(C_l-\varepsilon)m^{l+1}$ copies, and put $\delta=\varepsilon+m^{-1/3}$. The preceding upper bound on the nonexceptional category implies $(m'/m)^{l+1}\ge1-O_l(\delta)$, so the discarded edges number $O_l(\delta m)$. Normalize the neighborhood weights of the crossing graph to budget one. Their value is at least $C_l-O_l(\delta)$, because the nonexceptional paths all survive. For sufficiently small $\delta$ this value is at least $c_l/2$. Apply the quantitative anchor pruning at the end of Section 2. Each deleted type incidence corresponds literally to removing all its edges to that anchor, and rescaling is only used to measure relative budgets. The total additional edge loss is $O_l(\delta m)$ and the surviving anchor set has size at most $\lceil4l/c_l\rceil$. This proves Theorem A(3) by deletion alone.

## 4. Every exact extremizer has bounded vertex cover

Apply Section 3 with $\varepsilon=O_l(1/m)$ to an exact extremizer $G$, using the lower bound. It gives a bounded anchor set $A$ such that deleting $O_l(m^{2/3})$ edges leaves a graph with one shore $A$. Let $R$ be all edges of the original graph not crossing between $A$ and its complement; by retaining all original crossing edges if necessary we have $r=|R|=O_l(m^{2/3})=o(m)$.

Paths with anchors all in $A$ and odd vertices all outside it number at most $C_l(m-r)^{l+1}$, by removing noncrossing edges and using (8). Paths with any odd vertex in $A$ number $O_l(m^l)$, by the same one-per-anchor charge in Section 3 with $|A|=O_l(1)$.

It remains to consider paths with all odd vertices outside $A$ and at least one even anchor $v$ outside $A$. Both edges from that anchor to its adjacent odd vertices belong to $R$. Charge both those choices to $v$ using $d_R(v)^2$, and each of the other odd positions to a distinct other anchor as in (6). The sum of the resulting bounds is

$$
 O_l\left(\left(\sum_v d_R(v)^2\right)(2m)^{l-1}\right)
   = O_l(r^2m^{l-1}).
$$

The last step uses $\sum_v d_R(v)=2r$, hence $\sum_v d_R(v)^2\le4r^2$. These categories exhaust every induced path, including possible occurrences of multiple core vertices in either parity. Therefore

$$
 C_lm^{l+1}-O_l(m^l)\le
 C_l(m-r)^{l+1}+O_l(m^l+r^2m^{l-1}).
$$

Since $m^{l+1}-(m-r)^{l+1}\ge r m^l$, divide by $m^l$ to obtain $C_l r\le O_l(1+r^2/m)$. Because $r=o(m)$ and $C_l>0$, the quadratic term is absorbed for large $m$, giving $r=O_l(1)$.

Adding both endpoints of every edge of $R$ to $A$ yields a vertex cover of the original extremal graph of size $O_l(1)$. Finitely many small values of $m$ can be absorbed into the bound by simply taking every nonisolated vertex. This proves Theorem A(2).

In particular, for each fixed $l$ there are only finitely many possible graphs on the bounded core and at most $2^{B_l}$ independent neighborhood types outside it. Counting incidences of any fixed induced path in such a structure is a polynomial in the integer class sizes (using falling factorials for repeated vertices of the same type). This is an exact finite-type consequence of the bounded-cover theorem; no complexity or implementation assertion is made.

## 5. Sharp five-vertex paths and deletion stability

For $P_5$ let the anchors be $a,b$ (positions 2,4), which must be nonadjacent. Write $x=d(a),y=d(b),z=|N(a)\cap N(b)|$. The number of paths with this unordered anchor pair is at most

$$
 z(x-z)(y-z)\le \frac{2}{27}xy(x+y).
 \tag{9}
$$

The middle vertex is in the common neighborhood and the two ends lie in the two exclusive neighborhoods; additional forbidden adjacencies can only reduce the count. To prove the inequality, assume $x,y>0$, set $t=z/(x+y)$ and $p=xy/(x+y)^2\le1/4$. Then $0\le t\le1/2$ and

$$
 \frac{z(x-z)(y-z)}{xy(x+y)}
 =t\left(1-\frac{t(1-t)}p\right)
 \le t(1-2t)^2\le2/27.
$$

The final maximum is at $t=1/6$ (the derivative is $(1-2t)(1-6t)$); the zero-degree cases give zero. Also the crude alternative bound $z(x-z)(y-z)\le x^2y/4$ will be useful.

Take $D=m^{2/3}$ as before. Paths with a low-degree anchor number at most $D m^2=m^{8/3}$ by the crude bound and $\sum d=2m$. Among the high anchors $H$ put $s=\sum_{a\in H}d(a)\le m+2m^{2/3}$, since the internal edges of $H$ number at most $2m^{2/3}$. If $s>0$ define $p_a=d(a)/s$, summing to one. Summing (9) gives for the high-anchor count $F_H$:

$$
 F_H\le\frac{2s^3}{27}\sum_{a\in H}p_a^2(1-p_a)
     =\frac{s^3}{54}\left(1-4\sum_{a\in H}p_a(p_a-1/2)^2\right).
 \tag{10}
$$

Indeed $\sum_{a<b}p_ap_b(p_a+p_b)=\sum_a p_a^2(1-p_a)$; the last identity uses $p(1-p)=1/4-(p-1/2)^2$. If $s=0$, the high-anchor count is zero. This proves $\rho(P_5,m)\le m^3/54+O(m^{8/3})$. The unbalanced blow-up in Theorem B has count $xyz$ (exactly its two singleton anchors are in positions 2 and 4) and edge count $x+2y+z$. Taking $x=z=2u,y=u$ gives $4u^3$ from $6u$ edges, hence $C_2=1/54$.

For an explicit stability estimate suppose the count is at least $(1-\varepsilon)m^3/54$, write $e=m^{-1/3}$ and $\delta=\varepsilon+100e$, and assume $\delta\le1/100$; the remaining range is trivial with a larger absolute constant. Then $F_H\ge(1-\varepsilon-54e)m^3/54>0$. By (10), $s/m\ge1-\delta$ and $s/m\le1+2e\le1+\delta$. Since $(1+2e)^3\le1+8e$ for $e\le1/10$, it also follows that

$$
 V:=\sum p_a(p_a-1/2)^2\le\delta/4.
$$

Thus the total probability mass outside $[1/4,3/4]$ is at most $16V\le4\delta$. Each probability in that interval differs from $1/2$ by at most $\sqrt{\delta}$ (since $p\ge1/4$). There must therefore be exactly two such probabilities: three would have total greater than one, and one could not account for mass at least $1-4\delta$. Denote their vertices by $a,b$. Hence all other high-anchor degree mass is at most $4\delta s$.

By (9) and $p_i+p_j\le1$, high-anchor pairs involving at least one other vertex contribute at most $(2/27)s^3\cdot4\delta\le20\delta\,m^3/54$. The pair $a,b$ itself must contribute at least $(1-21\delta)m^3/54$, so it is nonadjacent. Therefore $m_0=d(a)+d(b)\le m$ counts exactly all edges incident to one of them, and $m_0\ge(1-\delta)(1-4\delta)m\ge(1-5\delta)m$. Each of their degrees differs from $m/2$ by at most $2\sqrt\delta\,m$.

For $t=|N(a)\cap N(b)|/m_0$ we have

$$
 (1-21\delta)m^3/54
 \le z(d(a)-z)(d(b)-z)
 \le m_0^3 t(1/2-t)^2.
$$

Using $0\le t\le1/2$, $m_0\le m$, and the identity

$$
 1/54-t(1/2-t)^2=(t-1/6)^2(2/3-t),
$$

we get $|t-1/6|\le\sqrt{7\delta/3}$. Thus the common neighborhood has size $m/6+O(\sqrt\delta m)$; the exclusive neighborhoods have size $m/3+O(\sqrt\delta m)$. Delete the at most $5\delta m$ edges not incident with $a$ or $b$. Further delete edges to shrink the three classes to sizes $2u,u,2u$ for the largest nonnegative integer $u$ permitted by the original three sizes. The number of additional deletions is $O(\sqrt{\delta}m+1)$. Unused vertices are left isolated. This proves deletion stability as claimed.

## 6. Exact eventual arithmetic for $P_5$

Let $g(m)$ be the right-hand side of (2). It satisfies

$$
 m^3/54-m\le g(m)\le m^3/54\qquad (m\ge1).
 \tag{11}
$$

For the lower bound choose an integer $y$ nearest $m/6$ and balanced integers $x,z$ of sum $m-2y$. Writing $\eta=y-m/6$ with $|\eta|\le1/2$, the continuous product is $y(m-2y)^2/4=m^3/54-(m/2)\eta^2+\eta^3$. Rounding the two end sizes reduces this by at most $y/4$. These losses total at most $m$ (the case $m=1$ also satisfies (11)). The upper bound follows from the one-variable continuous maximum.

Consider an exact extremizer for $m\ge10^{18}$. By (11) use $\varepsilon=54/m^2$ in stability, so $\delta\le101m^{-1/3}$. We obtain two nonadjacent anchors $a,b$ with $r\le505m^{2/3}$ edges $R$ not incident to either. In particular $r\le m/1000$ in the stated range.

Paths whose anchors are exactly $a,b$ number at most $g(m-r)$ by (2)'s elementary three-class edge budget. Every other induced $P_5$ has an anchor outside $\{a,b\}$ incident to an edge of $R$. To see this, if both anchors are outside and both have no such edge, their only possible neighbors are $a,b$, too few to supply three distinct odd vertices. If one anchor is $a$ or $b$ and the other is outside with no edge of $R$, the latter can have at most one neighbor consistent with the nonadjacency of the two anchors. This is again impossible.

Let $U$ be the outside vertices incident with $R$. Then $|U|\le2r$ and $d(v)\le d_R(v)+2$ on $U$, whence

$$
 \sum_{v\in U}d(v)^2\le4r^2+16r.
$$

By the crude pair bound following (9), all paths with at least one such anchor number at most $(2m)(4r^2+16r)/4=2mr^2+8mr$. If $r\ge1$, (11) gives

$$
 g(m)-g(m-r)\ge\frac{m^3-(m-r)^3}{54}-m\ge rm^2/24,
$$

where the stated range $r\le m/1000$, $m\ge10^{18}$ suffices directly. But $2mr^2+8mr<rm^2/24$ in this range. Hence the extremizer would have strictly fewer than $g(m)$ paths, contradiction. Thus $r=0$.

All edges of an extremizer are incident to one of the two nonadjacent vertices, so it has exactly the three-class structure of Theorem B plus isolated vertices. The count is exactly $xyz$ and maximization yields (2). The balanced end sizes are forced (for large $m$ the count is positive). To identify the optimal $y$, let $m=6q+r_0$ with $0\le r_0<6$, and $\pi=m\bmod 2$. The polynomial being maximized on the integers is

$$
 f(y)=y((m-2y)^2-\pi)/4.
$$

It increases up to $(2m-\sqrt{m^2+3\pi})/6$ and decreases thereafter on $[0,m/2]$. Thus only the nearest integers on either side of this point matter. For $r_0\ne0$ these are $q,q+1$; for $r_0=0$ the point is exactly $q$. The exact difference is

$$
 f(q+1)-f(q)=q(r_0-3)+\frac{(r_0-2)^2-\pi}{4}.
$$

It is negative for $r_0=1,2$, positive for $r_0=4,5$, and zero for $r_0=3$ in the stated range. This proves the claimed nearest-integer rule and precisely the tie case.

## 7. Unbounded refutation for all odd paths of length at least nine

Take an even cycle on $2l+2$ vertices, and replace every other vertex by an independent class of $u$ twins, joining each twin to the two neighboring singleton vertices and adding no other edges. There are $l+1$ singleton vertices and $l+1$ twin classes. The edge count is $2(l+1)u$.

Omit any one singleton, keep all the other singletons, and choose one vertex from each of the $l+1$ twin classes. The induced graph is exactly the original cycle with one vertex deleted, i.e. $P_{2l+1}$. Distinct omissions and choices give distinct vertex subsets. There are at least $(l+1)u^{l+1}$ such paths. For general $m$ take $u=\lfloor m/(2l+2)\rfloor$ and add disjoint single-edge components to fill the budget. This proves (3). For $l\ge4$, $l+1>4$, disproving (1).

## 8. Prior art and exact controls

- Y. Wang, X. Zhao and M. Lu, [*Edge version of the inducibility via the entropy method*, arXiv:2509.17502v2](https://arxiv.org/html/2509.17502v2), [EJC 33(2), P2.17 (2026)](https://doi.org/10.37236/14422). Their Theorem 1.3 establishes the general power order; Theorem 1.5 gives the odd-path upper coefficient $1/(4l^l)$; Conjecture 1.10 asks for (1). For $P_5$ the old upper is $m^3/16$. The exact finite, deletion-stability, and bounded-cover theorems here are distinct. Their even-path conjecture is already contradicted by the independent work below; we do not claim that result.
- T.-W. Chao, A. Cohen Antonir, A. Li and H.-H. H. Yu, [*Edge inducibility via local directed graphs*, arXiv:2509.24064](https://arxiv.org/abs/2509.24064), determine all graphs on at most four vertices and give bounds for $P_6$ and the pentagon. This is a separate primary source on the same problem.
- [*Sharp bounds, stability, and arithmetic fluctuations for induced pentagons*, arXiv:2610.40691](https://arxiv.org/abs/2610.40691), already gives an exact result for the **cycle** $C_5$; no claim about that cycle is made here.
- Z. Liu and C. Wu, [*A sharp asymptotic bound for odd cycles in planar graphs*, arXiv:2608.13162](https://arxiv.org/abs/2608.13162), concerns a different planar vertex-budget/non-induced cycle problem and its weighted cycle-path reduction.

Current primary searches through 1 January 2027 UTC, including arXiv, GitHub, aiXiv and Hexagon searches for precise edge-inducibility, $P_5$, $m^3/54$, odd-path conjecture, and bounded-cover phrases, did not identify an equal-scope resolution. Novelty is provisional pending independent release review.

The standard-library companion checks integer scalar inequalities, the arithmetic maximization, finite type-polynomial incidence and pruning comparisons, and explicit path constructions. These are literal finite controls, not practical graph operations or a substitute for the universal proof.
