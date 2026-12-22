# F350 — Exact real/complex field-separated poles of the variable-stretched simplex with three slices

Fix \(q\ge2,\ d\ge1\) and positive integers \(a_1,\ldots,a_q\). Over the native \(\mathbb K=\mathbb R\) or \(\mathbb C\), consider the finite monomial algebra
\[
 {\cal A}=\mathbb K[x_1,\ldots,x_q]/(x_1^{a_1},\ldots,x_q^{a_q})^{d+1},
 \qquad T=(I,M_{x_1},\ldots,M_{x_q}).
\]
Its dimension is \(D=P\binom{d+q}{q}\) with \(P=\prod_j a_j\). The basis monomials have exponents \(a\beta+r\), \(|\beta|\le d,\ 0\le r_j<a_j\), coordinatewise. This is a fixed 0/1 restriction of matrix multiplication, with three slices if q=2. At the native min border count \(D\), the optimal maximum atom norm at Frobenius bias \(\le\varepsilon\) is \(\Theta(\varepsilon^{-\gamma_\mathbb K})\), where
\[
 \gamma_{\mathbb C}=d+\sum_j(1-1/a_j),\qquad
 \gamma_{\mathbb R}=d\max_j(a_j b_j)+\sum_j(a_j-1)b_j,\quad
          b_j=\max(1/a_j,\tfrac12).
\]
This covers all integral stretches; the original simplex F349 has every \(a_j=1\). With \(q=2\), \(a_1=L\ge2,\ a_2=1\), the exponents are
\[
   \gamma_{\mathbb C}=d+1-1/L,\qquad
   \gamma_{\mathbb R}=((d+1)L-1)/2.
\]
At fixed d and increasing L, the complex pole stays bounded while the real pole diverges. For d=1 this has only \(D=3L\) physical dimension and three literal 0/1 matrix slices. For each fixed L the exact minimax actual isolated-product RNE exponents are \(1/(1+\gamma_{\mathbb K})\) by F327. There is no uniform precision threshold asserted as dimensions grow, no fully rounded-SLP claim, and no global matrix multiplication exponent claim. Below D a positive bias floor follows from the identity.

## 1. Treat the stretched algebra as a simplex with P simultaneous cyclic generators

Normalize the identity slice of any nearby length-D tape to I, as in F349. The exact commuting diagonalizable matrices \(A_j=M_{x_j}+O(\varepsilon)\) share eigenprojectors \(\Pi_i=O(\Gamma)\). The original unit vector e remains cyclic under all \(A_j\), since the D vectors \(A^{a\beta+r}e\) over the displayed basis monomials remain a nearby basis. Hence the original joint profiles \(\mu_i\in\mathbb K^q\) are distinct. Their powered *base* profiles \(\nu_i=(\mu_{i,j}^{a_j})_j\) may coincide, and must not be assumed distinct.

Put \(B_j=A_j^{a_j}\), and use residue generators \(e_r=A^r e\). The map
\[
 \Phi:\quad \mathbb K[z_1,\ldots,z_q]^P\longrightarrow\mathbb K^D,
       \quad (f_r)_r\longmapsto\sum_r f_r(B)e_r
\]
is a surjective module map, with the displayed simplex basis in z exponents. For each boundary \(|\alpha|=d+1\) and residue r, make one column relation
\[
 P_{\alpha,r}(z)=z^\alpha e_{r,\mathrm{free}}
                 -\sum_{|\beta|\le d,\ s}c_{\alpha,r;\beta,s} z^\beta e_{s,\mathrm{free}},
                     \qquad c_{\alpha,r;\beta,s}=O(\varepsilon).
\]
Its actual boundary monomial vanishes on the target, so the O(\(\varepsilon\)) coefficient claim follows from the nearby finite basis. These columns generate all of \(\ker\Phi\): reduce any monomial in one module coordinate by its degree-\((d+1)\) divisor, using this relation to lower total **z** degree even when the residue coordinate changes. No nonzero remainder of degree \(\le d\) can be killed by the nearby basis.

Write \(P(z)\) for the matrix of all columns (also denoting the residue count by P in dimensions). For each boundary elementary move \(\beta=\alpha-e_i+e_j\), use \(z_j P_{\alpha,r}-z_i P_{\beta,r}\); degree d+2 cancels. Its degree d+1 term has only O(\(\varepsilon\)) coefficients, removed by subtracting constant linear combinations of all boundary columns, including other residues. The remaining relation is a degree-\(\le d\) vector in the kernel, hence zero. This yields
\[
 P(z){\cal L}(z)=0,\qquad
 {\cal L}(z)={\cal L}_{\mathrm{simplex},0}(z)\otimes I_P+O(\varepsilon)
\]
(up to ordering); the \(O(\varepsilon)\) term consists of constants. The known baseline from F349 has left nullity 1 at nonzero z, hence this baseline has nullity P and its smallest positive singular value \(\gtrsim\|z\|\) uniformly in direction.

## 2. At every base profile the left nullity strictly exceeds P

Fix a powered profile \(\nu\), and let \(W_\nu\) be its joint eigenspace for the commuting semisimple \(B_j\), of dimension h>0. Let \(\Phi_\nu:\mathbb K^P\to W_\nu\) send each free basis vector to the projection of \(e_r\), a surjection since these generators' B-polynomial orbits span the original space. Then \(\ker\Phi_\nu={\rm im}\,P(\nu)\). One inclusion follows by evaluating each relation at the base profile on the eigenspace. Conversely choose a scalar separator \(g(z)\) with value 1 at \(\nu\) and 0 at all *other* powered profiles. If v is in \(\ker\Phi_\nu\), then \(g(z)v\) is in \(\ker\Phi\), and evaluating its boundary-column expression at \(\nu\) proves the other inclusion. Thus \(P(\nu)\) has rank \(P-h\).

Every row in the row span of \(P(\nu)\) is a left kernel vector of \({\cal L}(\nu)\). For every covector \(t\) in the left kernel of \(P(\nu)\), each row \(t\partial_jP(\nu)\) is also in the left kernel of \({\cal L}(\nu)\), by differentiation. These \(qh\) derivative rows for a basis of t are independent **modulo** the row space of \(P(\nu)\). To check this, suppose \(\sum_j t_j\partial_jP(\nu)+u P(\nu)=0\), \(t_jP(\nu)=0\). For any k and vector v, \(f(z)=(z_k-\nu_k)g(z)v\) belongs to the module kernel, since it vanishes on every powered profile in the semisimple module. Write \(f=P c\). Then \(P(\nu)c(\nu)=0\), and differentiation gives \(t_j\partial_jP(\nu)c(\nu)=\delta_{jk}t_j v\). Multiplying the supposed row relation by \(c(\nu)\) forces \(t_k v=0\) for every v. Thus all t vanish. This proof includes all powered-profile collisions, rather than silently treating P as a scalar boundary ideal.

Therefore the left nullity of \({\cal L}(\nu)\) is at least \(P-h+qh=P+(q-1)h>P\). The baseline singular gap with constant \(O(\varepsilon)\) correction implies \(\|\nu\|=O(\varepsilon)\) for every profile, and hence \(|\mu_{i,j}|\lesssim \varepsilon^{1/a_j}\). Over R also \(\operatorname{tr} A_j^2=O(\varepsilon)\) (fixed target nilpotent), so each real eigenvalue \(|\mu_{i,j}|\lesssim \varepsilon^{1/2}\) with no cancellation. These two inequalities give exactly the exponents \(1/a_j\) or \(b_j\) above.

Let \(w_j=1/a_j\) over C and \(w_j=b_j\) over R. The largest monomial weight \(\sum_j w_j\alpha_j\) in the target basis is \(d\max_j(a_jw_j)+\sum_j(a_j-1)w_j\) (use every maximal remainder and spend all d coarse units on one maximum coordinate). The corresponding \(A^\alpha e\) remains nonzero, bounded away from zero in norm, whereas \(A^\alpha=\sum_i \mu_i^\alpha\Pi_i\) is \(O(\Gamma\varepsilon^{\sum_j w_j\alpha_j})\). This proves the claimed lower over each field, even when individual tape parameters vary with precision.

## 3. Newton polynomials within cells achieve the exact weight

For each coordinate j and coarse cell index \(k=0,\ldots,d\), choose a monic polynomial \(f_{j,k}(x)\) of degree \(a_j\) with all \(a_j\) roots simple in the native field and disjoint between that coordinate's cells. Let the roots be \(t^{w_j}\) times a fixed set of roots for that cell, and all lower coefficients \(O(t)\). Over C take \(f_{j,k}(x)=x^{a_j}-t\,\alpha_k\) for distinct nonzero constants. Over R for \(a_j=1\) take the same linear expression; for \(a_j\ge2\) take any fixed distinct real mean-zero sets, disjoint among cells, scaled by \(t^{1/2}\). Mean zero removes the only possible first-order \(t^{1/2}\) coefficient, so all lower coefficients indeed are \(O(t)\). No complex factor products are used in a real tape.

Take all coarse cells with indices \(|\beta|\le d\), with the full Cartesian product of their individual coordinate roots, for D nodes. Index the Newton polynomials by the original monomials using
\[
   g_{\beta,r}(x)=\prod_j\left(x_j^{r_j}\prod_{k<\beta_j} f_{j,k}(x_j)\right).
\]
Their evaluation matrix splits as fixed \(W_0\) times a diagonal of \(t^{\sum_j w_j(a_j\beta_j+r_j)}\). The fixed matrix is block-triangular on any linear extension of coordinatewise cell order: a cell below any index \(\beta_j\) kills its polynomial. Within a diagonal cell, fixed weights from earlier factors are nonzero and the matrix of internal degree remainders is a product of invertible Vandermonde matrices. Thus \(W_0\) is invertible, and each eigenline projector costs at most \(O(t^{-\gamma_\mathbb K})\).

Multiplication by \(x_j\) is exact index shift for \(r_j<a_j-1\). At the boundary, use \(x_j^{a_j}=f_{j,\beta_j}(x_j)-\sum_{v<a_j}c_v x_j^v\), where \(c_v=O(t)\). The first term shifts to coarse cell \(\beta+e_j\) with remainder 0; if it is outside the simplex it vanishes on every grid node. The correction stays in the same cell and is O(t). Therefore all physical matrices written in the fixed index set differ from the target shifts by O(t), and the identity is exact. The shared diagonalization provides D products with bounded first coefficient and the indicated amplitude. This also proves the minimum border count D. With rational parameter chosen as a suitable power, real fixed mean-zero nodes rational give rational real approximants; no arithmetic height claim is needed for the sharp frontier.

## Reproduction and prior-art limits

Run `python3 f350-replay/verify_stretched_module_and_grid.py`. It checks ordered real and complex-model tensor entries in exact arithmetic, projector scale by fixed Newton diagonal gauges and characteristic root algebra, module syzygies and powered-profile gradient ranks. In the complex fixtures complete degree a=1,2 roots can be taken rational where convenient; higher a may be represented as exact polynomial residue blocks, never as approximate floating roots. [Bigatti–Conca–Robbiano](https://arxiv.org/abs/math/0308004) and [Conca–Valla](https://projecteuclid.org/journals/michigan-mathematical-journal/volume-57/issue-none/Canonical-Hilbert-Burch-matrices-for-ideals-of-kxy/10.1307/mmj/1220879402.full) give primary context for distraction and plane syzygies. Newton interpolation and monomial-ideal smoothings are not claimed as new. The quantitative module-nullity obstruction on **every** near tape and its matching real/complex pole separation are new deltas from F349; no claim regarding intermediate extra-product counts or dense-MM exponents. No publication.
