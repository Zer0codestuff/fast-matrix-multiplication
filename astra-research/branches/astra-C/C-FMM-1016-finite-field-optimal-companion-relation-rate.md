# C1016. Sharp fixed-finite-field capacity of the companion relation test

Private theorem candidate. This is a sharp limit of the C1011 universal-fiber evaluator architecture, not a lower bound for tensor rank in all algorithms. All coefficients of the spectator itself can be chosen in the stated fixed field. The geometric rank comparisons are still made after scalar extension.

Let \(k=\mathbb F_q\), \(P=q^3+q^2+q+1\), and \(\dim A=4\). For any admissible C1011 spectator evaluator over k with relation dimension d, r displayed terms and \(K=\ker\mathcal E\) containing only surjections outside zero geometrically, one has
\[
             r\ge 3d+\left\lceil\frac{3d}{P-1}\right\rceil .
\]
Conversely, for each fixed q there are unbounded d, with both long relation dimensions d, satisfying all tests of C1011 and exactly
\[
             r=\frac{3P}{P-1}d .
\]
Equality is in the relation capacity, not a statement of tensor-rank optimality against other spectators. The resulting shared-head width-four tensors over \(\mathbb F_q\) have geometric border rank \(13+r\); their width-six analogues have geometric border rank at least \(19+r\), with equality if \(\operatorname{char} k\ge7\). The lower rates do not furnish the small-characteristic width-six upper. At q=2 the sharp coefficient in the displayed bound is \(45/14\); compare \(3d+3\) over rich fields in C1011.

## 1. Lower

Let \(k_0=\dim K\) and \(h=d-k_0\). For a nonzero head \(a\in A(k)\), the map \(z\mapsto z^t a\) from K into its d-dimensional row space \(R\) is injective, because \(z:R^*\to A^*\) is surjective for nonzero z. Every relation coordinate \(\rho_i\) with \([a_i]=[a]\) annihilates this k0-dimensional subspace. Thus rows of \(\mathcal E\) from that projective head span at most h dimensions. There are P heads, so
\[
               3d+h=4d-k_0=\operatorname{rank}\mathcal E\le Ph.
\]
Also \(r\ge4d-k_0\), giving the claim. The proof uses head rays over the defining field, not base-field testing of matrix rank.

## 2. Saturation open with fixed head rays and moving relations

Take h a sufficiently divisible positive multiple of three, and set \(d=(P-1)h/3,\ r=Ph\). Fix h copies of each projective k-head, with one chosen nonzero representative a in every copy. Allow the corresponding relation coordinate vectors \(\rho_i\in R^*\) to vary independently over \(\overline k\) for the moment. The bad projective z have rank \(s=1,2,3\). Stratify them by H, the span of the fixed heads annihilating the transpose map \(z^t:A\to R\), of dimension \(\gamma\le 4-s\). Because every k-head is present, this stratum kills exactly \(P_\gamma=(q^\gamma-1)/(q-1)\) projective heads (zero for \(\gamma=0\)). The dimension of its projective matrix part is at most \(s(d+4-\gamma-s)-1\). Above such z exactly \((P-P_\gamma)h\) independent linear constraints occur on the moving \(\rho_i\), one for each surviving indexed head. We have
\[
 (P-P_\gamma)h \ge s(d+4-\gamma-s).
\]
For \(s=3,\gamma=1\) this is equality \(3d=3d\); for \(s=3,\gamma=0\) it uses \(h\ge3\). For \(s=2\), the difference between \((q^2+q^3)h\) and \(2d\) is \((q^2+q^3-2q)h/3\ge 8h/3\), sufficient even for offset 4. For \(s=1\) compare \(q^3h\) with d; the difference is at least \(10h/3\), sufficient even for offset 3. Thus every incidence stratum has codimension ≥1 on the relation parameter space. Projection from the projective determinantal variety is closed; its complement is a nonempty open. In it the lower calculation above also applies (heads are still the same P rays), and \(r=Ph\) forces \(\dim K=d-h\) and surjectivity of the evaluator onto all r coordinate values.

## 3. Nonempty Euler open on the same relation parameter space

Identify \(A\) with 2×2 matrices and let the normal functional be trace, an invertible 2×2 coefficient matrix, also in characteristic 2. There are independent projective triples of both rank types spanning this hyperplane:

* Rank one: \(E_{12},E_{21},(1,1)^t(1,-1)\).
* Rank two: \(\operatorname{diag}(1,-1),\ \operatorname{diag}(1,-1)+E_{12},\ E_{12}+E_{21}\).

The group \(\mathrm{GL}_2(k)\times\mathrm{GL}_2(k)\) acts transitively on the projective points of each individual rank type and preserves the invertible-normal property. Take the orbit multiset of each displayed triple (or the set of unordered translated triples). Its vertex incidence counts are constant positive integers on its rank type. By repetition with a common multiple as h (also divisible by three), the full labeled list of h copies each ray can be partitioned into \(Ph/3\) independent triples of the stated kind. Discard any h/3 whole triples from this **assignment** (their labels remain controls); \(d=(P-1)h/3\) triples remain, one per coordinate direction of \(R^*\). Assign each of the three relation vectors in a retained triple the same coordinate basis vector; assign unneeded relation vectors arbitrarily. The relation list still spans after removing any single indexed coordinate, since each basis direction appeared in a designated triple.

A tuple of two matrices satisfying both coefficient-evaluation zero and Euler zero now vanishes on each coordinate axis. Its two head output columns, restricted to an axis triple, must both lie in the same one-dimensional normal \(k\lambda\) by evaluation on that triple. Euler contraction on this line is invertible, because \(\lambda\) is full-rank across \(U\mid V\). Therefore both Euler tests are injective. This is an exhibit for the **Euler open** only; it is not asserted that the same grouped choice lies in the saturation open. All opens (including stability after deleting any one coordinate) are simultaneously nonempty over \(\overline k\) by irreducibility. They contain a choice of \(\rho_i\) over a finite extension \(E/k\).

## 4. Descend only the moving relation, not the head geometry

Use \(R_{\rm new}=\operatorname{Res}_{E/k}R\) as a vector space. For each old index i, choose all coordinate functionals \(\ell_j:E\to k\) of an E-as-k basis and replace the old \(\rho_i\) with the indexed family \(\ell_j\circ\rho_i\); keep a_i for every such index. This is restriction of scalars of the whole evaluation map, since a_i is over k. Both d and r scale by \(t=[E:k]\), and its kernel is the underlying k-space of the old E-kernel. After geometric extension, the relation domain decomposes into the t conjugate blocks, while the head space remains the one common A. A nonzero kernel element has a nonzero component in at least one block, and on that block its map to \(A^*\) is surjective; hence the entire map is surjective. No assertion about rank over the algebraic closure follows merely from checking finitely many matrices over k. The Euler contractions descend as well, blockwise; their injectivity is preserved. After deleting one new relation coordinate, the remaining coordinates are still injective on the relation space, since even deletion of every coordinate arising from one old index leaves injectivity by §3's independent open.

Take independent barycentric long legs \(B_s,C_s\), each the quotient of \(k^{rt}\) by this embedded relation space, with b_i,c_i their coordinate images. Each is nonzero by the deletion property. Apply C1011. Repeating the construction by disjoint relation blocks, or extending E further before descent, makes d unbounded at the exact ratio. An originally three-leg disjoint companion with independent head generators may be recovered by replacing each displayed a_i by its own generator and then restricting that leg to the chosen k-head vectors; the corresponding disjoint geometric border ranks follow in the same scopes.

These are existence proofs. One can enumerate extensions and test determinantal emptiness and the linear Euler condition to make a terminating search; no efficient finite-field search bound is asserted.

Independent finite replay 35edc744… checked uniform head-tripling incidence for q=2,3,5,7 and both Euler contractions after a nontrivial \(\mathbb F_4/\mathbb F_2\) relation restriction in a d=4 rich-field seed. That last finite check tests a twisting and descent fixture, not the sharp limiting rate; the exact equality at the sharp rate is the analytic incidence/packing argument above.
