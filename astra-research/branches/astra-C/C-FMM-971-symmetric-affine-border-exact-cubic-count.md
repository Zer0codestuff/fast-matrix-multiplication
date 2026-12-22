# C971 — exact partially symmetric border rank of incidence quadratic systems

Internal. Let \(G\) be a balanced bipartite, \(D\)-regular graph with \(N\) vertices per side, no 4-cycle, and \(E=ND\). Consider the partially symmetric tensor with one output per edge and slices \(e_i\otimes e_j+e_j\otimes e_i\). Partially symmetric border rank counts rank-one summands \(v\otimes v\otimes c\); it is not unrestricted geometric border rank. Use invariants in \(V\otimes V\), i.e. the dual of \(\operatorname{Sym}^2(V^*)\), also in characteristic 2.

**Theorem.** Over the algebraic closure of any coefficient field, its partially symmetric border rank is \(E+N\) if
\[
 D \ \ge\ 4+\tfrac12\sqrt{N+1}+\tfrac{\sqrt 2}{3}\sqrt N .
\]
In particular the symmetric switched affine bracket has partially symmetric border rank exactly \(q^3+q^2\) for every finite index field size \(q\ge141\), including prime powers; the argument also applies to projective-plane incidence at large orders. There is no claim of this exact lower for ordinary (not necessarily symmetric) border rank. A fixed sign on the second mixed leg converts the affine alternating graph tensor of C968–970 to **this symmetric tensor**, but it does not convert an arbitrary decomposition into symmetric summands.

## 1. Upper and the minimum cubic information forced by a limit

Orient all edges from the left. For each left vertex share its square \(e_i^{\otimes2}\), and per edge use \((e_i+t e_j)^{\otimes2}\). Subtract the square and scale by \(1/t\) to produce \(e_i\otimes e_j+e_j\otimes e_i+t e_j^{\otimes2}\), specializing to the target. No factor 2 and no positive-characteristic convention change.

For a putative partially symmetric border \(r\le E+N\), let \(S\) be the span of output slices. There are subspaces \(J_2\subset S^\perp\subset\operatorname{Sym}^2 V^*\), \(J_3\subset\operatorname{Sym}^3 V^*\), both of codimension \(r\), with \(V^*J_2\subset J_3\). To see this, parametrize \(r\) partially symmetric decomposed terms, keeping the degree-two and degree-three homogeneous spaces of polynomials vanishing on their \(r\) projective first factors. On a nonempty open subset those evaluation maps both have rank \(r\): degree-two evaluations on all points span the entire dual polynomial space over the infinite field, so choose \(r\) independent evaluations; degree-three rank \(r\) follows also by multiplying by a common nonvanishing linear form. The rank case is within the available dimensions. The generic parameter subset has dense image in the border-rank variety, and the graph of its two Grassmannian points has proper projection after closure (the Grassmannians are projective). Containment in the tensor annihilator and multiplication inclusion are closed, so hold for a limiting pair. This avoids any assumption that the limiting ideal is saturated or that the projective span of specialized points preserves dimension.

Next use the diagonal torus on \(V^*\), preserving \(S^\perp\), to specialize both \(J_d\) to monomial subspaces without changing their dimensions or the inclusion. Explicitly a one-paramater subgroup can give all monomials distinct weights within either degree, e.g. superincreasing weights of base 4. The projective Grassmannian limits are fixed under this subgroup and thus are coordinate subspaces. No check of a whole multigraded Hilbert scheme is needed here. Under the natural degree-two pairing, \(\langle x_ix_j,e_i\otimes e_j+e_j\otimes e_i\rangle=1\) for \(i\ne j\): this uses a representative \(x_i\otimes x_j\) on the quotient symmetric power, not a simultaneous symmetrization that would introduce a factor 2. Hence all \(E\) edge monomials must be outside \(J_2\).

## 2. Count possible cubic survivors

Let \(\ell\) count allowed squares (loops on selected vertices) and \(s\) allowed additional nonedge monomials, and let \(F\) be the simple graph of these extra pairs. Then \(r=E+\ell+s\). The cubic monomial complement of \(J_3\) has at most as many elements as the cubic monomials all of whose degree-two factors are allowed. Its repeated-index contribution is at most \((D+1)\ell+2s\): each allowed square supplies one cube and at most \(D\) baseline edges multiplied by its label, and each extra edge contributes at most two such repeats. Its all-distinct contribution is the number of triangles of \(G\cup F\).

* Triangles with exactly one edge in \(F\): at most \(s\), since two vertices in \(G\) have at most one common neighbor.
* Triangles with exactly two extra edges: at most \(\sum_v E(G[N_F(v)])\). For any subset of \(d\) vertices of a 4-cycle-free bipartite graph, split it into parts of sizes \(a\le b\). Counting ordered pairs in neighborhoods and Cauchy–Schwarz bounds the edge count by \(a\sqrt b+b\). Also \(a\sqrt b\le d^{3/2}/(2\sqrt2)\), since \((d-b)\sqrt b\) decreases for \(b\ge d/2\). Thus the triangle count here is at most \(\sum_v d_F(v)^{3/2}/(2\sqrt2)+2s\). The exact elementary estimate
\[
 \sum_v d_F(v)^{3/2}
   =\sum_{uv\in F}(\sqrt{d_F(u)}+\sqrt{d_F(v)})
   \le s\sqrt{2(s+1)}
\]
uses \(d_F(u)+d_F(v)\le s+1\) on each edge. So this category costs at most \(s\sqrt{s+1}/2+2s\).
* Triangles with all extra edges: at most \(\sqrt2\,s^{3/2}/3\), from \(\operatorname{tr}(A_F^3)\le(\operatorname{tr}(A_F^2))^{3/2}\) in real adjacency linear algebra (purely a graph count, no condition on the data coefficient field).

There are no baseline triangles. The full cubic count is bounded by
\[
 (D+1)\ell
 +s\left[5+\frac{\sqrt{s+1}}2+\frac{\sqrt2}3\sqrt{s}\right]
 \ \le\ (D+1)(\ell+s)
\]
under the theorem hypothesis and \(s\le N\). But that count is at least \(\operatorname{codim}J_3=r=E+\ell+s\). Hence \(E\le D(\ell+s)\), yielding \(r\ge E+N\). For affine incidence \(N=q^2,D=q\), the displayed condition follows for \(q\ge141\) by using \(\frac12+\frac{\sqrt2}3<34/35\) and \(\sqrt{q^2+1}\le q+1/(2q)\), so \(q/35>4+1/(4q)\). The degree, simplicity, bipartition and common-neighbor condition of the incidence graph are field-independent combinatorics (affine lines \(y=ax+b\) of each fixed slope have unique common incidence for a pair of distinct abscissae, and two distinct lines meet in at most one point).

## 3. Limits, prior checks and replay

Carlini–Ventura, *A note on the simultaneous Waring rank of monomials*, https://arxiv.org/abs/1711.00089 , studies exact simultaneous complex ranks. Its lower-bound criterion for collections with a shared variable does not give the present border result about the affine edge collection, whose edges do not share a single variable. General simultaneous rank and border apolarity are classical; no absolute priority claim is made. The relevant novel step here is the degree-three monomial budget on the near-Moore high-degree bipartite graph. It cannot simply be imported for unrestricted rank-one arrays: oriented coordinate extras at one endpoint may create huge (2,1) prolongations even when their symmetric cubic prolongation is small.

Direct degree-three monomial enumeration vs split repeat/triangle counts in fmm_C971_symmetric_graph_cubic_replay.py, including random loop/extra-pair sets. The proof's threshold is rigorous regardless of finite replay. All files remain local.
