# F379 — Exact border rank of every bipartite graph-CW edge sum; an exponential characteristic gap

For a bipartite matrix \(M\in K^{A\times B}\), let \(T_{M,w}\) be the m-leg \(m=|A|+|B|\ge2\) edge-block sum of F376 with one socle corner per vertex, and edge block \(M_{ab} I_w\) for scalar weight \(M_{ab}\); vertices may be isolated. This is not the graph tensor that is a product of edge tensors. Let
\[
 \kappa(M)=\max_{I\subseteq A,\ J\subseteq B}
       [\operatorname{rk}M[I,J]+\operatorname{rk}M[A\setminus I,B\setminus J]].
\]
Then over **every field** the exact geometric and base-field polynomial border rank are both
\[
                         \boxed{\quad 2+w\,\kappa(M).\quad}
\]
The upper is an explicit base-field polynomial tape of leading order at most 2 at this optimal count. No field extension, matrix-size asymptotic, genericity, or interpolation by visiting field points is assumed. The graph must be bipartite and each edge block a scalar times the same \(I_w\). This is an exact characterization on a matrix-multiplication auxiliary tensor family, not a dense MM product or exponent claim.

For a literal 0/1 example on \(2(2^k-1)\) vertices, \(k\ge4\), take \(A=B=\mathbf F_2^k\setminus\{0\}\) and \(M_{ab}=\langle a,b\rangle_{\mathbf F_2}\) as a 0/1 scalar. Then
\[
 \underline R(T_{M,w})=
 \begin{cases}
 2+2wk,&\operatorname{char}K=2;\\
 2+w(2^k-1),&\operatorname{char}K\ne2.
 \end{cases}
\]
Every **single-vertex** flattening is concise of the same dimension \(w+2\) in both cases. The separation is detected by cuts grouping legs, not an ordinary-rank separation or a claim that all flattenings are equal across fields. It contrasts characteristics for a fixed literal tensor; extending a given characteristic cannot change its cut ranks or this formula.

### 1. Flattening lower and a matroid min–max identity

For a cut of the physical vertices into two sides, the flattening has independent rank-two weight-0/2 blocks (one z-corner aggregate on each side) and a weight-1/1 block of rank \(w\) times the cut adjacency rank, exactly as F377. A cut with left side \(I\cup(B\setminus J)\) has (after permuting rows and columns) cross block diagonal with \(M[I,J]\) and the transpose \(M[A\setminus I,B\setminus J]\). So the largest cut gives lower \(2+w\kappa\), stable under limits and extensions.

**Identity.** Write \(N=[I_A\mid M]\), with column matroid rank function \(r_N\) on \(A\sqcup B\). For \(S=(A\setminus I)\cup J\) the displayed cut sum is \(r_N(S)+r_N(S^c)-|A|\), by eliminating the identity columns. Maximizing over \(S\) gives the maximum size of a union of two disjoint independent sets, minus |A|. The [Edmonds matroid partition theorem](https://eccc.weizmann.ac.il/resources/pdf/edmonds-minimum-partition.pdf) in its union form gives the value \(\min_W(|A|+|B|-|W|+2r_N(W))-|A|\). Equivalently, if \(\Delta=\max_W(|W|-2r_N(W))\), add a third uniform matroid of rank \(\Delta\) and apply partition; the elementary reverse bound matches. Putting \(W=X\cup(B\setminus Y)\) in the formula proves
\[
    \kappa=\min_{X\subseteq A,Y\subseteq B}
        \bigl(|X|+|Y|+2\operatorname{rk} M[A\setminus X,B\setminus Y]\bigr).
\]
The rank here, not the numerical support pattern of M, is authoritative. The identity itself is a direct matroid union specialization; the tensor contribution is implementing its two cost terms with **the same two base products**.

### 2. Split polynomial tape meeting every such deletion bound

Fix any X,Y and let \(U=X\cup Y\), \(r=\operatorname{rank} M[A\setminus X,B\setminus Y]\). Assign each edge meeting U to one endpoint in U (choose one on double incidences). For each \(v\in U\) and generator i use one normalized term \(t^{-1}X_i^{(v)}\) in center v times, in every other mode j, \(0+t M_{vj} X_i^{(j)}\) if the edge was assigned to v, else 0. Its singular first part is the isolated generator at v divided by t, and constant part is exactly the assigned edge contribution. Thus there are \(w|U|\) terms and a known singular sum of isolated center-generator slots.

For **odd characteristic or zero**, write the undeleted scalar \(M'=\sum_{g=1}^r a_g b_g^\top\). For each g and generator i use two products with proportional coefficients \(+\tfrac12 t^{-2},-\tfrac12 t^{-2}\): both use the same \(0+t(a_g)_v X_i\) on A, and on B use respectively \(0+t(b_g)_v X_i\) and \(0-t(b_g)_v X_i\); extend a,b by zeros at deleted sites. Their degree-zero raw terms and the whole right-right quadratic contribution cancel, leaving \(t^{-1}\) times the single-generator right sum and exactly the desired cross pair at constant order. Let \(D_v\) denote the one linear form per site obtained by collecting this right singular sum and the center-generator singular sum of the U terms. Add just the two shared products
\[
 t^{-2}\left[
 \bigotimes_v(0-\tfrac t2 D_v+t^2 Z_v)
     -\bigotimes_v(0+\tfrac t2 D_v)
 \right].
\]
Their first-order term cancels the entire singular sum, pair quadratic from the \(\pm D/2\) cancels, and the degree-two single-socle block is exactly all corners. This also handles \(r=0\).

For **characteristic two** and \(r>0\), use the \(d=2rw\)-dimensional alternating hyperbolic residual moment: the symmetric diagonal completion with offdiagonal blocks \(M',M'^\top\) and zero same-side blocks has rank \(2r\), and its quotient is hyperbolic; tensor with \(I_w\). The affine circuit \(0,e_1,\ldots,e_d,\mathbf1\) has all weights 1 and nonsingular alternating second moment \(I+J\) (d is even), so by congruence realize that hyperbolic form. Use the resulting \(d+2\) polynomial-factor terms of leading power two, with profiles projected into each surviving leg as in F377, and degree-two socle profile with weight moment 1 across all legs. The chosen **zero node** has no residual generator profile in any leg. In this one weighted term of normalized scalar \(t^{-2}\), replace its 0-form in each \(v\in U\) by \(0-t\sum_iX_i^{(v)}\) while retaining any socle part. This cancels the singular center terms and creates only an extra pair block between vertices **both in U**: \((\sum_i X_i^{(v)})(\sum_i X_i^{(j)})\). Cancel it by assigning its negative to one direction of each such pair of centers in the original derivative terms. Each X_i of the chosen center gets the same additional neighbor form \(-\sum_j X_j\); this changes only its finite pair term, not its singular coefficient or the product count. These artificial assigned pair corrections need not be graph edges. For \(r=0\) the residual two-term tape is just \(t^{-2}[\otimes(0+t^2Z)-0^{\otimes m}]\); insert the canceling center forms into its pure-zero baseline atom in the same manner and adjust the center–center pairs. No division at all is required in char two.

So for every X,Y the normalized cap is \(w|U|+2rw+2\), with at most double poles and bias \(O(t)\). Multiply through by \(t^2\) to obtain the genuine polynomial tape. Choosing the matroid minimum gives the lower exactly. This proof neither assumes that an optimal split tensor factors according to a diagonal completion nor simply sums two independent border-rank bounds (which would incorrectly charge four base atoms).

### 3. Literal nonzero-bit parity matrix separation

For the parity matrix \(M\) on all nonzero vectors in \(\mathbf F_2^k\), \(n=2^k-1\), in any characteristic other than two the integer identity
\[
                      MM^\top=2^{k-2}(I+J)
\]
holds: every row has \(2^{k-1}\) ones, any two distinct nonzero rows share \(2^{k-2}\) ones, because their two independent linear equations fix two bits' worth of dimension. The right side is nonsingular (the determinant of \(I+J\) is \(n+1=2^k\)); hence \(\kappa=n\) by the full natural cut and row/column counts. In characteristic two \(M=P P^\top\) with P listing all nonzero k-bit vectors, so its rank is k. Removing fewer than \(2k\) total vertices for \(k\ge4\) leaves each side spanning: a proper hyperplane contains at most \(2^{k-1}-1\) nonzero vectors, and \(2k\le2^{k-1}\). Thus the remaining rectangular block still has rank k over characteristic two. Over deletions of size ≥2k the cost term alone is ≥2k, so \(\kappa=2k\) by the deletion formula (use no deletions for the upper). Every vertex has nonzero incident edge, yielding its \(w+2\) mode flatten rank in both cases. The graph is connected for k≥2, so the separate ordinary lower in F376 applies in both characteristics and should not be confused with these exact border values.

### Verification and source fit

Run python3 f379-replay/verify_bipartite_exact_border_rank_matroid.py: 7,747 finite matrices with exact cut/min identity, 24 combined double-pole tapes and 12,416 exact coefficients (including mixed deletion + nonzero residual across fields), and parity-matrix full ranks through k=7 in characteristics 2,3,5. The proof of the characteristic gap is not inferred from those small ranks. For the primary partition theorem use [Edmonds, Minimum partition of a matroid into independent subsets (1965)](https://doi.org/10.6028/jres.069B.004); the elementary union reformulation is spelled out above. [Brand et al. 2026 Appendix C](https://arxiv.org/html/2602.11975v1#A3) studies the all-pairs multiway auxiliary tensor, not a bipartite edge-block rank classified by this statistic. Bounded prior check only; no upload or absolute priority claim.
