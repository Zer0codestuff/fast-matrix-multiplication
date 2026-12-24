# Sharp graph-format comparison and supporting matching-source circuit construction

**Independently reviewed supporting proof.** The quartic upper below is a supporting intermediate bound, superseded in this package by the stronger 500/351 bound in QUARTIC.md. The all-order graph-format result remains current. For every fixed field, conditional on the named recent unrefereed spectral geometry, exact rectangular MM, integral crossing and universal trilinear rank theorems below, we prove
\[
 \boxed{\gamma_4(\mathbb F)\le\frac65\sqrt{\frac32}=1.469693845\ldots.}
\]
Thus every fixed fourth-order coefficient tensor of side at most \(n\), on all sufficiently large grouped powers, has unrestricted division-free scalar arithmetic circuit exponent at most \(1.47\), up to any fixed positive slack. The previous public upper was the \(1.799\) bound (public 2105c9d, \`results/tetrahedral-quartic-circuits/\`); Zhou Dec7 §6.2/Table bounds via Wang et al. had \(2-23/240000\). The Dec17 Alderliefste [2612.03187v1](https://hexagonmath.org/2612.03187v1), §5 pp17–19, supplies a lower \(\sqrt{3/2}=1.22474\ldots\) through its simplex/three-factor gate certificate and explicit clique-table construction. The new upper closes more than 57% of the interval from 1.799 to 1.22474. It is an upper on general quartic arithmetic circuits, NOT separated rank, a new bound on the unit graph tetrahedron exponent, or a new ordinary square MM exponent.

A separate broader result is the sharp geometric comparison, for every spectral point and every budget vector \(a\),
\[
 F_\phi(a)\le \alpha_k F_\phi^{\mathrm{GT}}(a),\qquad
 \alpha_k=\sqrt{2(k-1)/k}.
\]
This best possible uniform factor (equal-budget Euclidean simplex) yields the circuit comparison for every fixed order
\[
 \boxed{\gamma_k^{\mathrm{GT}}\le\gamma_k\le\alpha_k\gamma_k^{\mathrm{GT}}}
\]
improving Zhou Theorem 6.12's factor \(2(k-1)/k\) to less than \(\sqrt2\). The latter ratio is a proven upper, not an asserted sharp ratio of the two circuit exponents. We also obtain the weighted version with the supremal graph circuit exponent under a given degree budget. Non-submultiplicativity of higher-order circuits is explicitly respected: we evaluate every direct-sum word as an actual graph product, not by multiplying individual circuit exponents.

## 0. Primary gate and dependencies

Work on 24 Dec 2026. Main prior: [Zhou 2611.38525v3](https://arxiv.org/html/2611.38525v3) Theorems 3.15 (spectral geodesic CAT(0) realizations and Euclidean prices), 3.23 (format capacities), Proposition 2.21 (asymptotic restriction monotonicity on concise circuit tensors), Lemmas 2.18/2.19 (ordinary restriction and power law), Theorem 6.12 (general/graph comparison). Rank spectral duality as stated in Zhou Theorem 2.15. [VVW exact rectangular matrix multiplication](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf) Theorem 1 (the upper is due to the earlier polynomial constructions; only upper used). [Zhu–Ren–Liu 2612.31998v1](https://arxiv.org/html/2612.31998v1), Appendix A.2–A.3 / Lemma 2.3, the same integral simultaneous crossing used in public 2105c9d. [Alman–Conner–Michałek–VVW Dec22 Hexagon 2612.05793v1](https://hexagonmath.org/2612.05793v1) Theorem 1.2 (sharp trilinear format). The new geometry proof in §1 uses standard CAT(0) convexity and barycentric variance (these are classical metric-geometric facts), not an additional spectral classification. Stronger high-order **conditional** no-ports bound in Zhou Cor6.34 concerns lower, not this new comparison.

Aggressive primary searches included arXiv/GitHub/Hexagon 2025–26, the Dec17 [clique companion](https://hexagonmath.org/2612.03187v1) and 633-page parent [2612.02958](https://hexagonmath.org/2612.02958), the Dec22 universal tensor-rank [finite test 2612.05887v1](https://hexagonmath.org/2612.05887v1), and the Dec14 [four-party tensor conversion rate (Houlberg, aiXiv:2612.06590)](https://doi.org/10.5281/zenodo.2520598) (the latter involves a different four-point matching-sum inequality, not the median-vs-fractional-degree comparison). No earlier same-scope upper below the prior public 1.799 was found in the primary gates. For the geometric background, Joharinad–Jost [Topology and curvature of metric spaces, theorem 3.1](https://arxiv.org/abs/1904.00222) proves the complete CAT(0) square-root-two hyperconvexity bound for arbitrary ball families. Section 1 gives the finite-number sharp bound by elementary CAT(0) variance; no claim of priority for general metric-geometric facts. This proof accepts the above named primary theorems, not a purported independent proof of all the 2026 results. No practical speed claim.

## 1. A sharp universal finite-ball inflation lemma

Let \(x_1,\ldots,x_k\) lie in a complete CAT(0) metric space, \(k\ge2\), and let \(r_i\ge0\) satisfy \(d(x_i,x_j)\le r_i+r_j\) for all pairs. There is a point \(z\) in the closed convex hull of these centers such that
\[
 d(z,x_i)\le\alpha_k r_i\quad\text{for all }i,\qquad
 \alpha_k^2=2-2/k. \tag{1}
\]
If some \(r_i=0\) choose that center (all zero-radius centers coincide); so assume all radii positive. Work in the closed convex hull, still complete. Put \(f_i(z)=d(z,x_i)^2/r_i^2\), and minimize \(\max_i f_i(z)=t^2\). A minimizer exists: the objective has the CAT(0) midpoint strong convexity inequality with coefficient \(\min_i r_i^{-2}>0\), so any minimizing sequence is Cauchy and completeness plus continuity give a limit. The upward image \(E=\{u\in\mathbb R^k:f_i(y)\le u_i\text{ all }i,\text{ some }y\}\) is convex because the individual \(f_i\) are geodesically convex. It is disjoint from the open box \(u_i<t^2\) for all \(i\). Separate the two convex sets, with the latter open; upward closure and the unbounded-below open box force a nonzero, nonnegative normal \(\lambda\), normalized to sum one. Since \(t^2\mathbf1\in E\) and belongs to the closure of the open box, the separating value is \(t^2\). At the minimizer \(z\), \(\sum\lambda_i f_i(z)=t^2\); active indices with \(\lambda_i>0\) have \(f_i(z)=t^2\). Moreover \(z\) minimizes \(\sum\lambda_i f_i\) on the hull.

Put \(p_i=(\lambda_i/r_i^2)/\sum_j(\lambda_j/r_j^2)\). Then \(z\) is the CAT(0) weighted squared-distance barycenter of the centers with these probability weights, within their hull. The standard variance inequality holds by applying the CAT(0) squared midpoint/segment inequality and letting the segment parameter at \(z\) tend to zero:
\[
 \sum_i p_i d(y,x_i)^2\ge d(y,z)^2+\sum_i p_i d(z,x_i)^2.
\]
Use \(y=x_j\), average over \(p_j\), and note active distances \(d(z,x_i)=t r_i\) when \(p_i>0\). Therefore
\[
 t^2\sum_i p_i r_i^2
 \le \frac12\sum_{i,j}p_i p_j d(x_i,x_j)^2
 \le \sum_i p_i r_i^2+(\sum_i p_i r_i)^2-2\sum_i p_i^2 r_i^2.
\]
The last step uses the off-diagonal bound \(d_{ij}\le r_i+r_j\), omitting the zero diagonal. Write \(Z=\sum_i p_i r_i\) and \(V=\sum_i p_i r_i^2\). Cauchy twice gives \(\sum_i p_i^2 r_i^2\ge Z^2/k\) and \(Z^2\le V\). Since \(1-2/k\ge0\), the right side is at most \((2-2/k)V\). Divide by \(V>0\), proving (1).

Sharpness: \(k\) Euclidean unit vectors of a centered regular simplex have pair distances \(\sqrt{2k/(k-1)}\). Equal radii half that distance satisfy the hypotheses, and the smallest enclosing radius of the centers is 1 (average squared distance from any point is \(1+|z|^2\)). Equality in the inflation factor follows.

## 2. From ball inflation to sharp general/graph capacities and circuits

For each spectral point use its complete CAT(0) hull, normalized or unnormalized consistently. By Zhou Thm3.23 the general format price capacity is
\[
 F_\phi(a)=\min_z\sum_i a_i d(x_i,z),
\]
and its graph counterpart is the fractional degree-constrained matching value
\[
 F_\phi^{\mathrm{GT}}(a)=\max\{\sum_{i<j} w_{ij}d(x_i,x_j): w_{ij}\ge0,\ \sum_{j\ne i}w_{ij}\le a_i\}
 =\min_{r_i\ge0,\ r_i+r_j\ge d_{ij}}\sum_i a_i r_i .
\]
Apply (1) to an optimizing radius vector (attained as in the cited theorem). This proves \(F_\phi(a)\le\alpha_k F_\phi^{GT}(a)\). In the Euclidean centered regular simplex with unit budgets, the median is the origin and \(F_\phi(\mathbf1)=k\) in the unnormalized unit-radius geometry. The graph capacity is \(k/2\) times the common edge length: the degree bounds give total edge weight at most \(k/2\), attained by weight \(1/(k-1)\) on each edge. Their ratio is \(\alpha_k\), so this spectral comparison factor cannot be improved uniformly.

### 2.1 Direct-sum source and uniform graph word evaluation

We give details because asymptotic circuit size is neither submultiplicative nor subadditive under direct sums. Fix rational budgets \(a_i\ge0\), not all zero. The compact polytope of degree-constrained nonnegative weights has finitely many rational vertices \(w^{(1)},\ldots,w^{(J)}\) (bounded rational linear inequalities). Let \(D\) be a common positive denominator. For an integer \(B\ge2\) put \(Q=B^D\), so all tensor graph edge widths \(Q^{w_{ij}^{(j)}}\) are integral. Define the direct sum \(S_Q\) of those \(J\) graph tensors, with independent block labels on all legs. The source is concise (each summand graph is concise, and direct sum preserves that property). Every spectral evaluation satisfies
\[
 p_\phi(S_Q)\ge\log_2 Q\ F_\phi^{GT}(a).
\]
This is just additivity on direct sums before taking logarithms and the finite vertex maximization.

Let \(G(a)\) be the supremum of graph circuit exponents of all nonnegative weights with degree budgets \(a_i\). Use homogeneous weight convention of Zhou Definition 2.30/Proposition 2.31: fixed rational weights correspond exactly to finite graph tensors with power-compatible base and exponent rescaling. If an edge weight vector is enlarged by a uniform factor \(h\) its exponent scales by \(h\). Only a finite type rounding is used to transfer the supremum bound to actual circuit sizes.

The \(N\)-th grouped power of \(S_Q\) is a direct sum over **all** \(J^N\) words, and a word is an actual graph product with edge dimensions \(Q^{N\bar w_{ij}}\), where \(\bar w\) is the convex average of its vertex weights. It still obeys the degree budgets \(a\). To get a finite arithmetic circuit estimate UNIFORM over words as \(N\to\infty\), fix a large integer \(K\). For each active edge use the integer \(q_{ij}=\lceil KD\bar w_{ij}\rceil\); inactive edges with identically zero allowable budget have zero weight. For each word set \(l=\lceil N/K\rceil\). The word graph is obtained by coordinate clipping the graph seed of widths \(B^{q_{ij}}\) raised to power \(l\), since \(q_{ij}l\ge ND\bar w_{ij}\). There are finitely many possible seeds for fixed \(K,D,a,k,B\). Their normalized weights \(q_{ij}/(KD)\) lie in degree budgets at most \((1+\varepsilon_K)a_i\), with \(\varepsilon_K=(k-1)/(KD\min_{a_i>0}a_i)\to0\). Their asymptotic circuit sizes are therefore at most \(B^{KD(1+\varepsilon_K)G(a)}\). By definition of asymptotic circuit limsup, for every fixed slack one eventually obtains circuits of that exponent plus slack for EVERY seed power \(l\), simultaneously since the list is finite. Substituting zero-padding of the actual input variables has at most the source input-size cost, already bounded by the graph circuit exponent as all seed tensors are concise. This proves an upper on every word with exponent \((1+o_K(1))G(a)\) in \(Q^N\), up to arbitrary fixed slack and constants uniform over words. Evaluate separate word blocks and sum with one gate per sum. Taking \(N\)-th roots, then sending \(K\to\infty\), proves
\[
 \widetilde C(S_Q)\le J Q^{G(a)}. \tag{2}
\]
No attempt is made to bound the regularized circuit of a direct sum by summand circuit sizes; the mixed word is handled as its actual graph.

For any tensor \(T\) with \(\dim_i T\le n^{a_i}\), let \(T_0\) denote its concise compression. For each integer \(m\), choose \(B_m\) so \(Q_m=B_m^D\ge n^{m\alpha_k}\) with \(\log Q_m/m\to\alpha_k\log n\). Then for all spectral points
\[
 p_\phi(T_0^{\boxtimes m})\le m\log_2 n\, F_\phi(a)
 \le m\alpha_k\log_2 n\,F_\phi^{GT}(a)\le p_\phi(S_{Q_m}).
\]
Strassen spectral comparison yields \(T_0^{\boxtimes m}\lesssim S_{Q_m}\). Zhou Prop2.21 applies to these concise tensors and yields \(\widetilde C(T_0)^m\le J Q_m^{G(a)}\), where we used the asymptotic circuit power rule Lemma2.19, not submultiplicativity. Send \(m\to\infty\). Reintroducing the fixed original local linear maps costs at most the maximum original local dimension in the asymptotic exponent (Zhou Lemma2.18), so
\[
 \widetilde C(T)\le n^{\max(\max_i a_i,\alpha_k G(a))}.
\]
For \(k\ge2\) and equal unit budgets, \(G(a)=\gamma_k^{GT}\ge1\), hence \(\gamma_k\le\alpha_k\gamma_k^{GT}\). For real positive budgets a rational outward approximation within relative slack, homogeneity and monotonicity of the graph weight supremum give the same displayed bound; zero-budget coordinates may be kept inactive as above, or removed with the corresponding lower-order constant. We do not claim the global circuit ratio is itself sharp.

## 3. Weighted tetrahedra with equal opposite edges: uniform exponent 6/5 of total matching weight

We now prove a special graph bound stronger than the current unit tetrahedron bound **after scaling by its three matching weights**, but not a better unit tetrahedron exponent: for \(K_4\) with opposite edge pair weights \(a,b,c\ge0,\ a+b+c=1\), the circuit exponent is at most \(6/5\). For the unit tetrahedron this gives 3.6, slightly weaker than the already published 3.598; it is the UNIFORM uneven-weight property required in §4. Use rational weights first; type rounding needs only rational ones.

Name the three opposite matchings \(A,B,C\), of weights \(a\ge b\ge c\) (permutation allowed). Cut \(A\) keeps the two edges of matching \(A\) internal; cut \(B\) likewise. If \(a-b\ge c\), then \(a\ge1/2\). Group into the pairs of cut \(A\) without alteration: the local bilinear pair table contracts the internal edge of log width \(a\), retaining both cross-matchings of widths \(b,c\). Its trilinear format has mode logs \((1,1,2(b+c))\) and \(2(b+c)\le1\). The sharp universal trilinear rank theorem gives exponent at most \(2/\sqrt3<6/5\) for each pair table; compute the two and dot, using the fixed-power bilinear compiler described in §3.4. This covers \(c=0\) as well.

Otherwise \(0\le a-b<c\). Apply the integral two-foreign-cut crossing of Zhu–Ren–Liu Appendix A to matching \(C\) alone. For equal opposite widths \(N^c\), the polynomial coefficient pieces have simultaneous factorizations across cuts \(A\) and \(B\), with normalized nonnegative intermediate log dimensions \((z_{e,A},z_{e,B})\) satisfying
\[
 z_{e,A}^2+z_{e,B}^2\le4c^2+o(1).
\]
This follows explicitly from the \(D(i)\), \(D(L_*-i)\) estimates and \(D(H)\) energy relation of their Appendix A; it is strictly more than just the summed-ranks bound in 2105c9d. All local basis changes are exact integral, preserving the two factorization bounds. At a fixed sufficiently large base there are only \(\operatorname{poly}(\log N)\) pieces. Zero pieces may be deleted. In any tensor-power word the averaged exponents remain in the same disk up to arbitrarily small base slack, by convexity. Choose thresholds
\[
 m=a-b,\qquad t=\sqrt{2c^2-m^2},\qquad x_A=t+m,\quad x_B=t-m.
\]
Both nonnegative, with \(x_A^2+x_B^2=4c^2\) and \(2b+x_A=2a+x_B\). Each word has one cut with averaged exponent at most the corresponding threshold plus base slack: otherwise its squared sum would exceed the disk's bound. The unsplit matchings stay literal, so on cut \(A\) the local pair table has the coefficient tensor
\[
 M(a,b,b)\boxtimes F_e
\]
per digit, after index permutations, where \(M\) is rectangular MM tensor with the three pair-wire log widths \(a,b,b\), and \(F_e\) is the local crossing factor of format logs \((c,c,z_{e,A})\). Cut \(B\) reverses \(a,b\). Each table's original input exponents are \(a+b+c=1\), output exponent at most
\[
 d=2b+x_A=2a+x_B=1-c+\sqrt{2c^2-(a-b)^2}
 \le 1+(\sqrt2-1)c\le(2+\sqrt2)/3.
\]
Hence even the format theorem alone yields the uniform \(2/\sqrt{4-((2+\sqrt2)/3)^2}=1.216082\ldots\). We improve this to the stated rational \(6/5\) by using the common spectral price.

### 3.1 Pointwise weighted format prices

For a fixed normalized three-site spectral point \(\phi\), let \(p=d(A_1,A_2)\in[0,1]\) be the input-to-input wire price, \(S=d(A_1,C)+d(A_2,C)\). Then from the exact rectangular upper and the square upper,
\[
 p+S\le9/4,\qquad S\le1+\sqrt{1-p}.
\]
For the latter use \(\omega(x,1,1)\le1+x+1/(4x)\) for \(x\ge1/2\), minimize \(1+x(1-p)+1/(4x)\) in \(x\); if \(p=1\) take the limit. In particular for \(S\ge1\), \(p\le1-(S-1)^2\).

Let \(F(z)=F_\phi(1,1,z)\) be the format capacity at this same spectral point. The median formula makes it concave and nondecreasing. It satisfies \(F(2)=S\) because the triangle inequalities give \(d(A_1,y)+d(A_2,y)+2d(C,y)\ge S\) and \(y=C\) attains it. Fix
\[
 b_0=7/6,\qquad G_0=2/\sqrt{4-b_0^2}=12/\sqrt{95}.
\]
The sharp universal trilinear rank bound implies \(F(b_0)\le G_0\). For \(z\ge b_0\) test the minimizing median at \(b_0\) and use \(d_1+d_2\ge p\) to get
\[
 F(z)\le p+(z/b_0)(G_0-p). \tag{3}
\]
For \(0\le z\le b_0\), concavity tested between \(z\) and 2, using \(F(2)=S\), gives
\[
 F(z)\le G_0-(b_0-z)(S-G_0)/(2-b_0)
 \quad\text{if }S\ge G_0, \tag{4}
\]
and the monotone bound \(F(z)\le G_0\) always. Also \(1.23<G_0<154/125=1.232\), verified by rational squaring.

The word's local joint trilinear price divided by its overall log scale is at most \(a p+b S+c F(x_A/c)\) or \(b p+a S+c F(x_B/c)\), for the chosen cut. Indeed sum the MM log-price contributions and use concavity of \(F\) to average the crossing-factor log exponents; no product of separately optimized numerical ranks is used. Small base slack can be absorbed uniformly by continuity/Lipschitz in the last weight (median inside normalized hull of diameter at most one). We show BOTH threshold bounds at most \(6/5\).

### 3.2 Reduction to one parameter on the boundary of the weight simplex

Put \(r=(a-b)/c\in[0,1]\) and \(z_\pm=\sqrt{2-r^2}\pm r\). Then \(a=(1-c+cr)/2,\ b=(1-c-cr)/2\), and \(b\ge c\) gives \(0<c\le1/(3+r)\). For fixed \(r,p,S,F\) the two price expressions are affine in \(c\); at \(c=0\) both equal \((p+S)/2\le9/8\). At \(c=1/(3+r)\) we have \(b=c=1/(3+r)\). Their numerators over denominator \(3+r\) are
\[
 A(r)=(1+r)p+S+F(z_+),\qquad
 B(r)=p+(1+r)S+F(z_-).
\]
It suffices to upper-bound each numerator by \((6/5)(3+r)\) for every \(r\in[0,1]\).

At \(r=0\) both use \(F(\sqrt2)\). The tilted estimate from (3) gives
\[
 2p+S+(\sqrt2/b_0)(G_0-p)<18/5.
\]
For an entirely rational verification replace \(\sqrt2\) by \(99/70\) (since \(G_0>p\)), then use the rectangular upper with coefficient \(x=2-(99/70)/b_0=193/245\) on \(p\). This gives \(1+x+1/(4x)+(297/245)G_0\), which is strictly below \(18/5\) even replacing \(G_0\) by \(154/125\). Thus the common baseline upper is valid independent of the spectral point.

### 3.3 Derivative bounds on the boundary

For \(A\), \(z_+\ge\sqrt2\), so use (3). The derivative in \(r\) of its upper estimate is
\[
 p+(1-r/\sqrt{2-r^2})(G_0-p)/b_0
 \le p+(G_0-p)/b_0\le (1+6G_0)/7 <6/5.
\]
Integration from zero proves the desired upper.

For \(B\) while \(z_-\ge b_0\), (3) gives upper derivative at most \(S+(p-G_0)/b_0\). By the rectangular bound with coefficient \(1/b_0=6/7\) this is at most \(1+6/7+7/24-(6/7)G_0<6/5\). Let \(r_*\) be the unique first value with \(z_-=b_0\); it exceeds \(1/5\) since \(z_-(1/5)=6/5>b_0\). For \(r\ge r_*\), first consider \(S\ge33/25>G_0\). Use (4); its upper estimate joins the previous one exactly at \(r_*\). Since \(r/\sqrt{2-r^2}\ge1/7\) whenever \(r\ge1/5\), its derivative is at most
\[
 S-(1+1/7)(S-G_0)/(2-b_0)
 =(48G_0-13S)/35
 \le (48(154/125)-13(33/25))/35<6/5.
\]
For the remaining case \(S<33/25\), use \(F(z_-)\le G_0\). If \(1\le S\le33/25\), the function \(1-(S-1)^2+(1+r)S\) is increasing on this interval, so
\[
 B(r)\le 1-(8/25)^2+(1+r)(33/25)+154/125< (6/5)(3+r)
\]
for \(0\le r\le1\) (the difference is affine and positive at both endpoints). If \(S<1\), the even simpler bound \(1+(1+r)+154/125\) suffices. This proves the claimed \(6/5\) uniform bound at every spectral point for both cut choices.

### 3.4 Uniform finite realization of the crossing and rank bounds

Details of the asymptotic-to-finite compiler. For fixed rational normalized weights, realize at a fixed large integer base \(B\) (a suitable power makes all widths integral). The crossing uses finitely many pieces, \(J_B=\operatorname{poly}(\log B)\). At word length \(h\) expand the sum over all \(J_B^h\) words and choose its cut using the averaged disk constraint. For one cut let \(U_{e,J}\) be the fixed direct local pair-table trilinear tensors on that base digit (there is a set for each side). A word table is exactly their grouped tensor product in the digits, of multiplicities \(h_e\). After choosing the cut, the pointwise bound above and finite base slack give \(\log_B\widetilde R(\boxtimes_e U_{e,J}^{\boxtimes h_e})\le (6/5+\epsilon)h\) by Strassen duality. Its individual physical input/output log dimensions have the same bound, since input logs are 1 and output logs bounded by \(d<6/5\).

This alone is not yet a finite uniform rank decomposition for words of growing length. Fix a large finite denominator \(K\) AFTER the base and piece list are fixed. Round each count fraction \(h_e/h\) upward to \(n_e/K\), \(n_e=\lceil Kh_e/h\rceil\), and put \(l=\lceil h/K\rceil\). The word table is an ordinary restriction of \(V_{\mathbf n,J}^{\boxtimes l}\), where \(V_{\mathbf n,J}=\boxtimes_e U_{e,J}^{\boxtimes n_e}\). Removing additional factors requires only choosing a nonzero coefficient in each removed factor, scaling one local leg to compensate and using coordinate embeddings/projections; not an arbitrary growing dense map. Such a coefficient exists for each nonzero pair-table factor. Zero word factors can be skipped.

The list of rounded seeds is finite. The price increase per K-sized block is at most the number of pieces times a finite base-dependent bound on log price of one factor, using multiplicativity and the rank upper on each fixed factor. Choosing \(K\) sufficiently large makes this increase as small as desired relative to \(K\log B\). The same holds for the physical leg dimensions, whose logarithms simply add. For each rounded seed occurring for an admissible word and cut, its asymptotic rank and actual mode sizes are bounded by \(B^{(6/5+2\epsilon)K}\) with the chosen small slack. Pick a fixed sufficiently large power of each such seed with an exact rank decomposition at a further arbitrarily small slack; existence is the definition of asymptotic tensor rank over the fixed field plus the named upper bound. Realize arbitrary powers using its repeated fixed bilinear decomposition on full blocks and bounded leftover blocks. Applying the fixed input and output linear maps by coordinate-wise Kronecker sweeps costs only a polynomial in the number of blocks times the exponential bound from the larger of local dimensions and rank. This returns the entire local table, not a scalar without its output coordinates. Nonconcise seeds cause no problem because the physical sizes were explicitly checked. Constants are uniform over the finite seed list. This gives per-word exact scalar work \(B^{(6/5+O(\epsilon))h}\) up to nonexponential factors, for the two tables and their entrywise sum-of-products. The initial word count contributes \(\log_B J_B\to0\) by taking the finite base large. Let all fixed slack tend to zero. The direct-group case of §3 without crossing is the simpler fixed seed version of the same bilinear compiler. Hence the asymptotic circuit bound of §3 is established. For weighted graphs with total matching weight \(L\) rather than one, homogeneity gives \((6/5)L\), including the scalar-zero-weight case.

## 4. Universal arbitrary quartic upper via three matchings

For \(k=4\), the graph-format fractional matching maximizer at unit budgets is always an integral perfect matching when the edge objective is a metric. The elementary extreme points of the degree-at-most-one fractional matching polytope are vertex-disjoint edges of weight one and odd cycles of weight \(1/2\) (and isolated vertices). Here is a proof sufficient even without quoting the standard half-integrality theorem. A fractional-edge support component at an extreme point cannot include a unit edge; any leaf incident to exactly one fractional edge has slack degree. In a tree component of fractional edges there are at least two such slack vertices, so the number of tight node constraints is less than the number of edges and a nonzero sufficiently small perturbation preserving tight constraints is possible in both directions. In a component with cycles, extremality requires number of edges no more than number of tight vertices. A connected component that has both a cycle and a leaf, or more than one cycle, violates this. The remaining pure cycle must have all vertices tight; even cycles have alternating-sign perturbation, and odd cycles force every edge weight 1/2. Thus for four vertices only the triangle-with-isolated-vertex case differs from integral matchings, and any partial integral matching can be completed since weights from distances are nonnegative. For a triangle on vertices 1,2,3, its fractional price is half its perimeter \(L/2\). The sum of the three perfect matching prices equals \(L+d_{14}+d_{24}+d_{34}\ge(3/2)L\) by triangle inequalities \(L\le2(d_{14}+d_{24}+d_{34})\). Hence some perfect matching has price at least \(L/2\), establishing the claim.

By §1–2, \(F_\phi(\mathbf1)\le\sqrt{3/2}\max_{\text{three matchings}}p_\phi(M)\) in binary-edge units. Specialize the direct-sum source of §2.1 to JUST the three perfect matchings with common edge width \(Q\); its local side is \(3Q\). Every word product is a tetrahedron with equal opposite edge pair dimensions, of total matching exponent \(N\) in base \(Q\). Section 3 and the finite rational-grid rounding of §2.1 (round just three matching counts) give a word circuit cost \(Q^{(6/5+o(1))N}\) uniformly over all word types. Thus \(\widetilde C(S_Q)\le3Q^{6/5}\). Compare \(T_0^{\boxtimes m}\) to \(S_{Q_m}\) with \(Q_m\ge n^{m\sqrt{3/2}}\) and asymptotically equal log; take \(m\)-th roots as §2.1. This gives
\[
 \widetilde C(T)\le n^{(6/5)\sqrt{3/2}}.
\]
Finally \(((6/5)\sqrt{3/2})^2=54/25=2.16<(147/100)^2=2.1609\), proving the advertised rounded 1.47 upper with exact comparison. To repeat: the unit tetrahedron's own exponent has NOT been improved here. The gain comes from using the matching family as a more efficient universal circuit source, then handling ALL its mixed weighted tetrahedra exactly rather than sacrificing locality or multiplying the summand exponents.

## 5. Reproducibility

The standard-library replay checks all rational derivative and baseline margins, exact combinatorial fractional-degree polytope vertices in order four, matrix-factor/graph pair-word identity on integer signed small tests, rational weighted-ball Cauchy margins, and exact quadratic disk threshold inequalities on grids. These tests are hostile controls, not proofs of the named external preprints or substitutes for the analytic inequalities. Independent adversarial review and exact cold replay cover §§1–4. This supporting bound is superseded by QUARTIC.md; the all-order comparison remains. No hardware timing, new ordinary exponent, or independent verification of the cited external preprints is claimed.
