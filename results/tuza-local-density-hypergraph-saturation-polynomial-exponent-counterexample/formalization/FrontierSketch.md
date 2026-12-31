# Proof map

The arity is $r=k+1$. The vertices form actual dependent finite classes of sizes $2,3,\ldots,r+1$. Pattern transversals use at most one distinguished vertex, except for the all-distinguished edge $E$. Each other edge has an actual distinct neighbor with $r-1$ common vertices. Hence $E$ has local optimum exactly $1$ and the pattern's minimum-over-edges local density is $1$ (`Pattern`).

In an ordinary saturated host $H$, a missing shadow-independent $r$-tuple can complete only the special edge, since any other pattern edge shares a pair with an old edge. Every ordinary pattern vertex is adjacent in old edges to at least two distinguished roles. If no pair of tuple positions shares a low-degree neighbor, all ordinary vertices of the witness are in the high core (`Saturation`).

The bank of ordinary classes 2 through $r$ has $L=\sum_{i=2}^{r}i$ positions, so $2L=r(r+1)-2$. The support of an injective bank has at most $r$ vertices: $r+1$ outside support vertices together with the actual bank form a complete $r$-partite hypergraph of class sizes $2,\ldots,r+1$, into which the pattern injects. The union of supports over all banks has size at most $r|C|^L$ (`Support`).

The smallest distinguished role of the completion witness belongs to the support of the witness bank, so every distinct tuple either has a shadow pair, has a low-degree common neighbor, or meets the union of supports (`Frontier.cover_eligible`). Finite cylinder injections and union counting imply that if $m$ is too small, a tuple avoids all these events and collisions. The integer threshold defining the high core is $n^2<100r^4m\deg(v)$; its cardinal is bounded using the shadow-degree sum at most $r^2 m$. The resulting arithmetic bound is $n^{2L+1}\le (1000r^6m)^{2L}$ (`TupleCount`). The final theorem substitutes the exact bank-size identity (`Frontier`).

The proof is noncomputable only in the usual finite choice/decidability sense. There are no extra mathematical assumptions or external solver certificates.
