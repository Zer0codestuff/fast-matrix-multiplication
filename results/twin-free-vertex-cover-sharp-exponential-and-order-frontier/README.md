# Sharp exponential and order frontiers for vertex cover in twin-free graphs

## 1. Statements and scope

All graphs are finite, simple and undirected. A graph is **twin-free** here if no two distinct vertices have the same **open** neighborhood. Write $i_{\max}(G)$ for the number of inclusion-maximal independent sets, $\alpha(G)$ for their largest cardinality, and $\tau(G)=|V(G)|-\alpha(G)$ for the minimum vertex-cover cardinality.

For integers $k\ge 2$ and $n\ge 1$, respectively, define

$$T(k)=\max_{G\,\mathrm{twin\text{-}free},\ i_{\max}(G)=k}\tau(G),\qquad
D(n)=\max_{G\,\mathrm{twin\text{-}free},\ |V(G)|=n}\big(\tau(G)-i_{\max}(G)\big).$$

**Theorem.** For every integer $k\ge2$,

$$2^{\lfloor(k-2)/2\rfloor}+k-2\ \le\ T(k)\ \le\ (k-1)2^{\lfloor(k-2)/2\rfloor}.\tag{1}$$

Consequently $\log_2 T(k)=k/2+O(\log k)$ and $\lim_{k\to\infty}T(k)^{1/k}=\sqrt 2$. For every integer $n\ge9$,

$$n-3\sqrt n-4\ \le\ D(n)\ \le\ n-3\sqrt n+2.\tag{2}$$

In particular the proposed polynomial bound in the question below fails exponentially; the proposed fixed-order bound fails by a linear amount. The exponential base in (1) is exact, and the coefficient of the entire $\sqrt n$ deficit in (2) is exact up to a bounded additive error. We do **not** claim a constant-factor-tight estimate for $T(k)$, its precise value for every $k$, or an exact integer formula for $D(n)$.

### Direct prior-art gate

* Stijn Cambie and Stephan Wagner, *The Minimum Number of Maximal Independent Sets in Twin-Free Graphs*, Electronic Journal of Combinatorics 31(4) (2024), #P4.71, [DOI](https://doi.org/10.37236/12789), [final author paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p71/pdf). Their §5 Question 24 (printed p18) asks for $T(k)$; they propose a quadratic order in $i_{\max}$ and a separate upper of roughly $n/2$ for $\tau-i_{\max}$. Their Lemma 6, Proposition 7 and Corollary 14 already establish the membership-pattern injection, the coarse exponential order bound, and the extremal split graph used as a building block in our lower bound. We credit all three. The new upper in (1) uses neighborhood traces inside a **largest** independent set, their domination relation and a two-sided cardinality budget. The new fixed-order estimate (2) combines that same membership-pattern injection with the forbidden triangle on patterns of size two; it is not the previous maximum-order theorem.
* Stijn Cambie and Nika Salia, *Set systems without a simplex, Helly hypergraphs and union-efficient families*, [arXiv:2210.16211v1](https://arxiv.org/abs/2210.16211v1), §2.3 and Theorem 10: related Helly and union-efficient extremal family cardinality results in a uniform setting, not (1) or (2).
* Peter Frankl and Jian Wang, *Stability for Helly-type and triangle-free families*, [arXiv:2608.24349v1](https://arxiv.org/abs/2608.24349v1), August 25, 2026: improves the uniform nonstar Helly maximum-cardinality theorem; not the maximum number of sets outside a largest star for unrestricted sizes.
* Jianhua Tu and Lei Zhang, *Maximal and maximum independent sets in true-twin-free graphs*, [arXiv:2612.34756v1](https://arxiv.org/html/2612.34756v1), December 21, 2026, introduction: cites Cambie--Wagner and explicitly distinguishes open-neighborhood twins; studies the **maximum number** of independent sets of the stated types under a different, closed-neighborhood condition.

Direct current searches (January 1, 2027 UTC), including arXiv, GitHub, 2025--26 preprints, the exact Question 24, twin-free vertex cover, nonuniform Helly diversity and fixed-order deficit, did not identify an equal-scope answer. Literature priority is not a proof of uniqueness. This is purely a static cardinality theorem; no actual vertex-cover, matching, or graph-processing algorithm, GPU/LLM claim, implementation or timing is offered.

## 2. Membership patterns

List the distinct maximal independent sets $I_1,\ldots,I_k$. For $v\in V(G)$ let

$$S_v=\{j:v\in I_j\}\subseteq [k].$$

Every pattern is nonempty because a singleton independent set in a finite graph extends to a maximal one. Any nonadjacent pair of distinct vertices extends jointly to a maximal independent set, so

$$uv\in E(G)\quad\Longleftrightarrow\quad S_u\cap S_v=\varnothing \qquad(u\ne v).\tag{3}$$

We recall Cambie--Wagner's injection. If two patterns coincide, the vertices cannot be adjacent. If their open neighborhoods differ, one has a neighbor $w$ that is not adjacent to the other. The independent set containing $w$ and the other vertex extends to a maximal independent set missing the first, contradiction. Conversely, vertices with the same open neighborhood are nonadjacent, and every maximal independent set containing one must also contain the other (which can be added without conflict). Thus twin-freeness is exactly injectivity of $v\mapsto S_v$.

Moreover, any nonempty pairwise-intersecting subfamily of the patterns has a common coordinate: its corresponding vertices are pairwise nonadjacent by (3), hence belong jointly to one maximal independent set. This is the ordinary Helly property of these star patterns.

## 3. Upper bound on $T(k)$: two-sided neighborhood-trace budget

Choose a largest independent set $A=I_1$, of size $\alpha(G)$. For each $x\in\{2,\ldots,k\}$ define

$$J_x=A\cap I_x,\qquad P_x=\{j\in\{2,\ldots,k\}:J_j\subseteq J_x\},\qquad p_x=|P_x|.$$

We have $x\in P_x$ and $1\le p_x\le k-1$. Define the outside group

$$B_x=\{v\notin A:x\in S_v\subseteq P_x\}.$$

These groups cover all of $V(G)\setminus A$. Indeed, take any $v\notin A$. The vertices in $A\setminus N(v)$ together with $v$ form an independent set. It extends to some maximal $I_x$ with $x\ne 1$, since it contains $v$. As $I_x$ is independent and contains $v$,

$$J_x=A\setminus N(v).$$

For every $j\in S_v$, $I_j$ also contains $v$, so $J_j\subseteq A\setminus N(v)=J_x$. Therefore $x\in S_v\subseteq P_x$, and $v\in B_x$. This includes the case $A\setminus N(v)=\varnothing$.

First count the group by its own patterns. They are distinct subsets of the $p_x$ coordinates $P_x$, and they all contain $x$. Hence

$$|B_x|\le 2^{p_x-1}.\tag{4}$$

For the opposite count, $B_x\subseteq I_x\setminus A$. Since $A$ has maximum cardinality, $|I_x\setminus A|\le |A\setminus I_x|$. Every $u\in A\setminus I_x$ belongs to $I_1$, but to none of the coordinates $j\in P_x$: otherwise $u\in J_j\subseteq J_x$ would put it in $I_x$. The patterns of these vertices are again distinct. There are only $k-1-p_x$ other optional coordinates, so

$$|B_x|\le |I_x\setminus A|\le |A\setminus I_x|\le 2^{k-1-p_x}.\tag{5}$$

The exponents in (4) and (5) are nonnegative integers summing to $k-2$. Their minimum is at most $\lfloor(k-2)/2\rfloor$. The groups need not be disjoint; their union bound immediately gives

$$\tau(G)=|V(G)\setminus A|\le\sum_{x=2}^k|B_x|\le (k-1)2^{\lfloor(k-2)/2\rfloor}.$$

The proof covers disconnected graphs and isolated vertices as well. If $k=1$, the graph is edgeless and $\tau=0$; twin-freeness then allows at most one vertex. The finite maximum defining $T(k)$ exists by the pattern injection ($|V(G)|\le2^k-1$) and the examples below.

## 4. Lower bound on $T(k)$

Let $H_m$ ($m\ge0$) consist of a clique $C$ of size $m$ and an independent set of $2^m$ vertices $a_S$, one for every subset $S\subseteq C$. The only edges between the two displayed parts are those joining $a_S$ to a member of $S$. This is precisely the split-graph building block of Cambie--Wagner Corollary 14, with its possible isolated vertex included. For $m=0$ it is a single vertex.

Every maximal independent set is either the displayed independent part, or consists of one clique vertex $c$ together with all $a_S$ such that $c\notin S$. Those are maximal and distinct. Thus $i_{\max}(H_m)=m+1$, $|V(H_m)|=2^m+m$, and $\alpha(H_m)=2^m$ (for $m\ge1$, the alternative independent-set size is $1+2^{m-1}\le 2^m$). The graph is twin-free: the $a_S$ have distinct open neighborhoods, adjacent clique vertices cannot be twins, and each clique vertex has a neighbor among the $a_S$ whereas every $a_S$ has neighbors only in $C$.

Put $m=\lfloor(k-2)/2\rfloor$ and $\ell=k-2-m\ge m$. Take disjoint copies of $H_m$ and $H_\ell$ and place every possible edge between their vertex sets. This is a connected, twin-free graph. Across the two sides vertices are adjacent, and within each side neighborhoods have gained the same outside vertices so distinction is preserved. Its independent sets lie wholly in one side; consequently its maximal independent sets are exactly those of the two sides. The graph therefore has

$$i_{\max}=m+\ell+2=k,\qquad
\tau=(2^m+m+2^\ell+\ell)-2^\ell=2^m+k-2.$$

Together with §3 this proves (1), including the exact exponential base. The known building block and the all-cross combination alone give the lower estimate; the essential new statement is its matching leading exponential rate for **all** twin-free graphs.

## 5. The sharp fixed-order deficit

Write $n=|V(G)|$, $k=i_{\max}(G)$ and $a=\alpha(G)$. All patterns are distinct and nonempty. Let $s$ count the patterns of size one and $e$ count those of size two. Then $s\le k$. View each size-two pattern as an unordered pair of distinct coordinates; the graph on the $k$ coordinates with these pairs as edges is triangle-free. Indeed, the three different pairs forming a triangle would be pairwise intersecting but have no common coordinate, which contradicts §2.

For completeness the triangle-free edge bound $e\le k^2/4$ follows from the following elementary count. For each of its edges $uv$, the neighborhoods of $u$ and $v$ in this triangle-free coordinate graph are disjoint, hence $d(u)+d(v)\le k$. Summing over the edges gives $\sum d(u)^2\le ke$. By Cauchy--Schwarz, $(2e)^2\le k\sum d(u)^2\le k^2e$. The case $e=0$ is trivial; division proves the bound when $e>0$.

Summing memberships over vertices counts the cardinalities of the actual $k$ maximal independent sets, each of size at most $a$. Every pattern outside the size-one class has size at least two; every pattern outside the first two classes has size at least three. Therefore simultaneously

$$ka\ge\sum_v|S_v|\ge 2n-s\ge2n-k,$$
$$ka\ge\sum_v|S_v|\ge3n-2s-e\ge3n-2k-k^2/4.$$

Equivalently,

$$a+k\ge\max\left(k+\frac{2n}{k}-1,\ \frac34 k+\frac{3n}{k}-2\right).\tag{6}$$

If $k\ge2\sqrt n$, then $k+2n/k\ge3\sqrt n$ by monotonicity on that range (the derivative is $1-2n/k^2\ge1/2$). If $k\le2\sqrt n$, the second term before subtracting 2 satisfies $\frac34 k+\frac{3n}{k}\ge3\sqrt n$ by the arithmetic-geometric mean inequality. Thus $a+k\ge3\sqrt n-2$ in either case. Since $\tau-k=n-(a+k)$, the upper bound in (2) follows.

For the lower bound fix an integer $n\ge9$. Set $p=\lfloor\sqrt n\rfloor$ and $q=\lceil n/p\rceil$. There are $pq$ unordered pairs with one element from each of two disjoint label sets of sizes $p$ and $q$. Omit exactly $pq-n$ pairs: the first $pq-n$ diagonal pairs under respective labelings $1,\ldots,p$ and $1,\ldots,q$. Since $0\le pq-n<p\le q$, no endpoint loses more than one pair, and every endpoint belongs to at least two retained pairs ($p\ge3$). There are exactly $n$ retained distinct pairs.

Define a graph whose vertices are these retained pairs; two distinct vertices are adjacent exactly when their pairs are disjoint. A pairwise-intersecting family of these pairs either has one member, or contains two different pairs sharing an endpoint $z$. The two other endpoints belong to the same label part, so a pair intersecting both must itself contain $z$. Accordingly every independent set is contained in an endpoint star. Each endpoint star contains at least two distinct pairs, and the preceding fact makes it maximal. The endpoint stars are distinct: two different endpoints can share at most one pair. This proves that the maximal independent sets are exactly the $p+q$ endpoint stars. Each vertex belongs to precisely the two stars given by its endpoints; these membership patterns distinguish all vertices. Section 2 then proves twin-freeness. The largest star size is at most $\max(p,q)=q$. Finally,

$$q\le p+2\quad\text{because}\quad n<(p+1)^2\ \,\text{and }n\text{ is integral}.$$

Its parameters satisfy

$$\alpha+i_{\max}\le q+(p+q)=p+2q\le3p+4\le3\sqrt n+4.$$

This produces the lower in (2) for *every* such $n$, not just a subsequence of perfect squares. Combining the two inequalities establishes the full sharp $\sqrt n$ correction to the linear leading term of $D(n)$. Both quantitative conclusions concern the parameters in Question 24; neither asserts a practical graph-computation method.

## 6. Exact independent controls

`verify.py` contains only fixed finite mathematical controls: every labeled graph of order at most six, the literal two-side split constructions up to fixed dimensions, and the literal order-parameter examples across a fixed range. Every tested set and every bound uses integers. No real data, generalized graph solver, benchmark or stochastic claim is involved. Literal maximal independent set checks on tiny graphs and structural star checks on larger fixed examples complement, but do not replace, the universal proofs above.
