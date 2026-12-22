# F394 — Degree-two binary CW border rank is NP-complete with sparse variable arity

For a simple graph \(G\) on \(m\ge2\) vertices form the literal 0/1 **m-way** tensor with each mode dimension 3: its only tuples of nonzero coefficient are the m single-socle corners and the two-generator tuple of each edge of G, with all other slots zero-symbol. Give the input as its graph (or an explicit sparse list of its nonzero tuples), and the requested rank cap as an integer.

**The decision problem for base-field split Laurent-polynomial border rank over \(\mathbb F_2\) is NP-complete**, even when \(G\) is a circle graph, the graph has no isolated vertices, and a circle representation is supplied. This is the residue-preserving meaning: a product tape has coefficients over \(\mathbb F_2((t))\), not over \(\overline{\mathbb F}_2((t))\). It is not a hardness claim about explicit dense array length \(3^m\), ordinary tensor rank, trilinear tensors or dense matrix multiplication. Sparse encoding specifies \(m+|E(G)|\) nonzero slots without enumerating the others.

### 1. Scalar-width optimization is maximum diagonalized principal nullity

By F383, where each retained generator subspace is either its line or zero, the exact base-field split border is
\[
  \underline R^{\mathrm{split}}_{\mathbb F_2}(T_G)
    = m+2-\max_{\substack{S\subseteq V(G)\\ D\text{ binary diagonal on }S}}
           \operatorname{null}_{\mathbb F_2}(A_G[S]+D).
  \tag{1}
\]
Indeed each deleted generator coordinate costs one, so
\((m-|S|)+\operatorname{rank}(A_G[S]+D)=m-\operatorname{null}(A_G[S]+D)\).
Consequently S and D are a polynomial-size certificate, checked by ordinary binary elimination. The decision problem is in NP even without the circle promise. If G has isolated vertices, keeping each isolated generator with diagonal zero costs zero in this minimization, and removing these modes leaves the rank unchanged whenever the remaining m≥2. The tensor is fully concise at any mode of nonzero degree by its generator edge and its two independent corner slices.

### 2. Interlacement of a 4-regular Euler system gives an exact reduction

Let \(F\) be an arbitrary 4-regular undirected multigraph, allowing loops and repeated edges. Choose one Euler circuit per connected component (an Euler system C) and its simple interlacement graph \(G=\mathcal I(C)\): two vertices are adjacent exactly when their two appearances alternate on one Euler circuit. This construction and the chord representation take polynomial time. At each v a circuit partition of the edges of F chooses exactly one of three pairings of its incident half-edges:
\[
  \phi:\text{ follow C at v};\quad
  \chi:\text{ the other orientation-consistent pairing};\quad
  \psi:\text{ orientation-inconsistent pairing}.
\]
All such independent vertex choices define a circuit partition. By the extended Cohn–Lempel equality ([Traldi 2011](https://doi.org/10.1016/j.ejc.2011.02.004)), the number of circuits of that partition is
\[
           c(F)+\operatorname{null}_{\mathbb F_2}(A_G[S]+D),
\]
where \(c(F)\) counts the connected components, \(S=\{v:\chi\text{ or }\psi\}\), and D has one exactly at the \(\psi\) vertices. Every S,D in (1) arises. Hence for \(\kappa(F)\) the maximum possible number of circuits in a partition,
\[
  \underline R^{\mathrm{split}}_{\mathbb F_2}(T_{\mathcal I(C)})
        = |V(F)|+c(F)+2-\kappa(F).
  \tag{2}
\]
A circuit is a closed trail, but at an optimum it can be split at any repeated vertex to increase the count. Therefore this is exactly the maximum edge-disjoint **cycle** packing number, as any packing of cycles in an even-degree graph extends to a cycle partition of its leftover edges.

### 3. Source hardness and regularization

Use the NP-hard Maximum Eulerian Cycle Decomposition / cycle packing problem restricted to Eulerian graphs of maximum degree 4 ([Caprara 1999](https://doi.org/10.1137/S089548019731994X), with the exact maximum-degree-four restriction explicitly stated by Caprara–Panconesi–Rizzi in [ESA 2001, immediately before Corollary 2, p.522](https://iris.univr.it/handle/11562/435470); see also the [author-hosted journal version](https://romeorizzi.github.io/papers/pdf/cyc_rev.pdf)). Drop isolated vertices and add one loop at each degree-two vertex. The graph is now 4-regular. Optimum increases by exactly the number of added loops: always add them as separate circuits, and in any maximum partition a loop traveling with other edges can be split off as a separate circuit (the remaining circuit stays closed and nonempty). This step keeps the interpretation of edges by half-edges and makes no simplicity claim about F. Its interlace graph is simple regardless.

Transform decision \(\kappa(F)\ge k\) into the affine reversed cap in (2). Remove any isolated sites of the resulting interlace graph for the fully concise promise; when fewer than two sites survive, (1) already gives the answer in polynomial time, so map to fixed nonisolated circle yes/no instances for the rank threshold (one-edge two-mode example suffices with its two different thresholds). Otherwise the isolated-site removal leaves the border rank unchanged and deleting their chords preserves the circle certificate. All transformations are polynomial for the sparse input representation. This is NP-hardness; NP membership was independent of the promise in §1. A fixed char2 extension or algebraic closure would change the allowed diagonal completions, so the proof does not give hardness there (F384 already shows gap for a literal graph).

### 4. Equivalent local-complement form (optional structural check)

In the binary isotropic matroid represented by \(IAS(G)=[I\mid A_G\mid I+A_G]\), select the identity column at every deleted v and the \(A_G\) or \(I+A_G\) column at each surviving v according to D. These are precisely the matroid transversals, and block elimination on the identity columns gives transversal nullity \(\operatorname{null}(A_G[S]+D)\). By [Brijder–Traldi, Corollary 6](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v23i4p1), the maximum is the largest stable set in any locally equivalent graph (loop toggles do not affect that number). Thus (1) is also \(m+2-\alpha_{\mathrm{LC}}(G)\), equivalently using the largest edgeless vertex minor. This is an independent way to view the invariant for all simple binary inputs, not an ordinary independent-set formula at a single graph representative.

The local finite replay enumerates actual half-edge pairings and computes component counts independently from binary ranks, exhaustively on canonical double-occurrence words through five vertices with additional disconnected and loop-padding fixtures. PASS: 1,069 canonical words, 243,597 transition-versus-nullity checks, 16 loop-padding cases. Run python3 f394-replay/verify_circuit_nullity_tensor_compiler.py. The existing circuit-nullity theorem and source hardness are cited primary ingredients; novelty is limited to the exact tensor transfer through F383 and its sparse rank problem.

