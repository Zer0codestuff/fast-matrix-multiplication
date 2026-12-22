# F349 — Unbounded sharp conditioning exponent with only three slices and 0/1 coefficients

For a fixed \(q\ge2\) and integer \(d\ge1\), let
\[
  \mathcal A=\mathbb K[x_1,\ldots,x_q]/(x_1,\ldots,x_q)^{d+1},
   \quad D=\binom{d+q}{q},\qquad T_{q,d}=(I,M_{x_1},\ldots,M_{x_q})
\]
in its monomial basis of total degree \(\le d\), over the native \(\mathbb K=\mathbb R\) or \(\mathbb C\). A "slice" here is a physical \(D\times D\) matrix; \(M_{x_j}\) is truncated multiplication by \(x_j\), a 0/1 partial shift. The tensor is a literal restriction \((a_0I+\sum_j a_j M_{x_j})v\) of ordinary matrix multiplication. 

**Theorem.** Its native border rank is D. Among all \(\le D\)-product approximating tapes of tensor Frobenius bias \(\le\varepsilon\), its optimal maximum product of factor norms is **\(\Theta(\varepsilon^{-d})\)** over either field. Thus for q=2, only **three slices suffice** for an arbitrarily large sharp complex as well as real pole exponent. At D products its actual isolated native-field RNE minimax error is \(\Theta(u^{1/(d+1)})\) by F327; below D there is a positive bias floor from the identity. This is at fixed dimension then precision increasing, with exact pre/post linear maps, continuum/high-precision inputs and ideal exponent, not an unrestricted dense-MM exponent or fully rounded SLP claim. Any regular two-slice restriction has complex exponent \(<1\) already at D products by F345 (and any singular two-slice restriction has exponent \(\le1\) there). Thus the arbitrarily large complex exponents are invisible to every individual pencil restriction. The one-variable case q=1 has the completely different complex exponent \(d/(d+1)\) (F325); the proof below explicitly requires q≥2.

## 1. A nearby D-term tape yields a reduced cyclic algebra

The approximate first slice is invertible. Right-normalize it to I, changing the other slices by \(O(\varepsilon)\) and preserving the count. At most D terms then means exactly D terms with both physical factor matrices invertible and nonzero identity-slice coefficients. Consequently the normalized approximate multiplications \(A_j\) are simultaneously diagonalizable over the native field with a single basis; each individual eigenline projector \(\Pi_i\) has norm \(O(\Gamma)\) in terms of the original max-atom norms, even if some individual eigenvalues repeat.

Write \(e\) for the original unit monomial vector. The vectors \((A^\beta e)_{|\beta|\le d}\) differ by \(O(\varepsilon)\) from the original monomial basis because the \(A_j\) commute, each is \(O(\varepsilon)\)-close to its target, and all powers are fixed finite lengths. This remains a basis. In a diagonal basis, cyclicity by e implies all D **joint** eigenprofiles \(\mu_i\in\mathbb K^q\) are distinct: a repeated joint profile would make every orbit vector have projection proportional to the same e component within the repeated eigenspace. It also implies the e component in each simple joint line is nonzero. Thus the relevant algebra is literally the coordinate algebra of D reduced nodes, not a tacit scheme-smoothing hypothesis.

For every boundary multi-index \(\alpha\) of degree \(d+1\), \(A^\alpha e=O(\varepsilon)\) since the target kills that monomial. In the nearby basis write
\[
     P_\alpha(x)=x^\alpha-\sum_{|\beta|\le d}c_{\alpha\beta}x^\beta,
                   \qquad c_{\alpha\beta}=O(\varepsilon).
\]
Then \(P_\alpha(A)e=0\) and by cyclicity \(P_\alpha(A)=0\), so each vanishes at all D nodes. Moreover these P generate the entire ideal of the nodes: repeated replacement of any degree \(d+1\) divisor of a higher monomial by the lower terms reduces total degree until \(\le d\). No nonzero polynomial of degree \(\le d\) can vanish at all nodes, by the basis just proved. This proves generation, even for arbitrarily chosen precision-dependent approximate factors.

## 2. First-order syzygies force *all* joint roots to scale as O(ε)

For each elementary move \(\beta=\alpha-e_i+e_j\) with \(\alpha_i\ge1\), \(i\ne j\), start with \(x_jP_\alpha-x_iP_\beta\). Its leading degree \(d+2\) cancels. Its degree \(d+1\) coefficients are all \(O(\varepsilon)\). Remove that degree by subtracting an \(O(\varepsilon)\)-coefficient constant linear combination of the \(P_\gamma\) on the boundary. The remainder has degree \(\le d\) and vanishes at all nodes, hence is 0. This gives a true linear syzygy matrix \(L(x)=L_0(x)+C\) with \(C=O(\varepsilon)\) **constant**, its unperturbed columns \(x_j e_\alpha - x_i e_\beta\), and row identity \(P(x)L(x)=0\). The precise signs of C do not matter.

At any one node \(\mu\), \(P(\mu)=0\). Differentiate the identity in each coordinate: all q gradient rows of P at \(\mu\) lie in the left kernel of \(L(\mu)\). These q rows are independent. Indeed if \(p(x)\) vanishes at all nodes except \(\mu\), with \(p(\mu)=1\) (product of finitely many suitable affine separators), then \((x_j-\mu_j)p(x)\) belongs to the ideal and has gradient \(e_j\). As the P generate the ideal and vanish at \(\mu\), their gradients span every gradient from the ideal. Hence \(L(\mu)\) has **left nullity at least q≥2**.

On the other hand, at any fixed \(\mu\ne0\) the left kernel of \(L_0(\mu)\) has dimension exactly one. Pick \(i\) with \(\mu_i\ne0\). Any left-null coordinate indexed by \(\alpha\) is related through \(\mu_i v_\alpha=\mu_j v_{\alpha-e_j+e_i}\) whenever \(\alpha_j\ge1\). Repeatedly move units to i; then all coordinates are determined by \(v_{(d+1)e_i}\). The row \((\mu^\alpha)_{|\alpha|=d+1}\) already gives a nonzero solution. By compactness on the complex or real unit sphere and homogeneity of \(L_0\), its smallest positive singular value is at least \(c\|\mu\|\), uniformly in direction. To increase left nullity from one to q≥2 by adding \(C=O(\varepsilon)\) requires \(\|\mu\|=O(\varepsilon)\). Equivalently, choose a unit vector in the perturbed left kernel with its \((d+1)e_i\) component zero and move along the same relations; with i maximizing \(|\mu_i|\), the resulting path errors are \(O_d(\varepsilon/|\mu_i|)\), ruling out \(|\mu_i|\gg\varepsilon\). This estimate applies simultaneously to every node, with constants independent of the approximate tape.

Now \(\|A_1^d\|\) is bounded away from zero because the target maps e to \(x_1^d\). But
\[
    A_1^d=\sum_{i=1}^{D}(\mu_{i,1})^d\Pi_i
\]
has norm \(O(\varepsilon^d\Gamma)\) by the root and projector bounds. Thus \(\Gamma=\Omega(\varepsilon^{-d})\). The argument uses commutation through all boundary syzygies; using merely the usual one-matrix roots of the characteristic polynomial would give a much weaker pole bound.

## 3. Exact Newton-grid approximants attain the exponent

Put \(S=\{\beta\in\mathbb N^q:|\beta|\le d\}\). Choose fixed distinct real rational nodes \(a_0,\ldots,a_d\) and let the node indexed by \(\alpha\in S\) have coordinates \((t a_{\alpha_1},\ldots,t a_{\alpha_q})\). Work in the Newton basis indexed by \(\beta\in S\),
\[
 g_\beta(x)=\prod_{j=1}^q \prod_{i<\beta_j}(x_j-t a_i).
\]
Its evaluation matrix W is triangular in any linear extension of coordinatewise order on S: an entry vanishes unless \(\alpha\ge\beta\), and diagonal entries are nonzero. More precisely \(W=W_0\operatorname{diag}(t^{|\beta|})\), with fixed invertible \(W_0\). At the nodes multiplication by \(x_j\) sends \(g_\beta\) to \(g_{\beta+e_j}+t a_{\beta_j}g_\beta\). If the new index leaves S, its Newton polynomial vanishes on the whole grid: any node with all coordinates at least the new index would not belong to S. In the **fixed physical coefficient index set** \(\beta\in S\), which is labeled by the corresponding target monomials, the multiplication slices of this approximate tape are therefore the desired truncated shifts plus diagonal \(O(t)\). They share the diagonalization \(W^{-1}\operatorname{diag}(t a_{\alpha_j})W\). The identity is exact, phase profiles bounded, and each atom has norm at most a fixed multiple of \(\|W\|\|W^{-1}\|=O(t^{-d})\). This is a D-product rational tape at each rational t. With \(t=O(\varepsilon)\) it proves the upper and the actual min border D. For fixed norms any increase of phases outside this stencil is of course allowed in the lower.

## 4. Prior, replay and what is not claimed

Newton interpolation on lower sets and monomial-ideal distractions are classical; the grid existence by itself is not a new border-rank theorem. [de Silva–Lim](https://arxiv.org/abs/math/0607647) studied border degeneracy and subspaces; [Bigatti–Conca–Robbiano, Generic initial ideals and distractions](https://arxiv.org/abs/math/0308004) and [Conca–Valla, Canonical Hilbert–Burch matrices](https://projecteuclid.org/journals/michigan-mathematical-journal/volume-57/issue-none/Canonical-Hilbert-Burch-matrices-for-ideals-of-kxy/10.1307/mmj/1220879402.full) give primary context for distraction and plane syzygies, not the uniform **max-atom** lower above. F326 previously gave tensor-power examples with growing slice count; F345 settles two slices here and shows the contrast is specific to ≥3. The new statement is a sharp intrinsic pole of order d for every approximating tape at the fixed 3-slice width, plus its true isolated-product RNE law, not another heuristic unstable factorization. It does not settle intermediate product counts, the exact tensor rank beyond its strict excess over D, or a full complexity exponent for dense MM.

Run `python3 f349-replay/verify_simplex_grid_and_syzygies.py` for exact rational tensor entries, Laurent amplitude scales, linear syzygies and independent finite-field checks of baseline kernel ranks. No publication.
