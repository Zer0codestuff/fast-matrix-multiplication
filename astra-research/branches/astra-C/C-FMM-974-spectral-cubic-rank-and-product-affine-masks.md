# C974 — spectral cubic criterion and exact symmetric border rank of product incidence masks

Local. Extension of the cubic method C971; same partially symmetric geometric border rank, with summands equal in the two input legs. No unconditional unrestricted border equality. For any balanced simple bipartite \(D\)-regular graph on \(N+N\) vertices, put \(E=ND\), \(\lambda=\|A-(D/N){\bf1}{\bf1}^{\mathsf T}\|_{2\to2}\) in real adjacency linear algebra, and let \(\mu\) be the maximum common-neighbor count of two distinct vertices. If
\[
 1+\mu+\lambda+\frac{D(N+1)}{4N}+\frac{\sqrt2}{3}\sqrt N\ \le D,
\]
then the partially symmetric border rank of its symmetric edge tensor is exactly \(E+N\) over every coefficient field geometrically. In particular for **the bipartite \(h\)-fold graph tensor product of affine plane incidence masks**, every prime power index \(q\ge27\), every integer \(h\ge1\),
\[
 \underline R_{\rm psym}(S_{G^{\times h}})=q^{3h}+q^{2h}.
\]
Do not identify \(S_{G^{\times h}}\) with \(S_G^{\otimes h}\): the former is a single paired-side-pattern restriction of the latter, whose output slice for an edge tuple in general contains \(2^{h-1}\) distinct unordered pairs.

## 1. Spectral count

Use C971's elementary degree-two/three monomial specialization. If there are \(\ell\) additional allowed squares and \(s\) additional allowed off-graph edges \(F\), proposed border rank is \(r=E+\ell+s\le E+N\), so \(s\le N\). Repeats contribute at most \((D+1)\ell+2s\). Triangles with one extra edge contribute \(\le\mu s\). Triangles with three extra edges contribute \(\le(\sqrt2/3)s\sqrt s\) by trace of the real adjacency cube. Triangles with exactly two extra edges have one unique common extra-edge center \(v\); bound them by \(E_G(N_F(v))\) summed over \(v\).

Writing the neighbor set size \(d_v=a_v+b_v\) with the two sides distinguished, centered spectral mixing gives
\[
 E_G(N_F(v))\le (D/N)a_vb_v+\lambda\sqrt{a_vb_v}
              \le \frac{D}{4N}d_v^2+\frac{\lambda}{2}d_v.
\]
Also \(\sum_v d_v^2=\sum_{uv\in F}(d_u+d_v)\le s(s+1)\), since stars at the two endpoints share their own edge and together are contained in \(F\). Thus the number of cubic survivors is at most
\[
 (D+1)\ell+s\left[2+\mu+\lambda+\frac{D(s+1)}{4N}+\frac{\sqrt2}3\sqrt{s}\right]
 \ \le (D+1)(\ell+s).
\]
Since it must be at least \(r\), this forces \(E\le D(\ell+s)\), i.e. \(\ell+s\ge N\). The symmetric Laurent upper of C971 matches. This uses real graph spectral norms for **counting** only, not the coefficient field of the tensor.

## 2. Affine graph product parameters, uniformly in the power

For single affine incidence \(G\), \(N=q^2,D=q\). The rows as line labels have inner products \(q\) on the diagonal, zero on distinct parallel lines, and one on nonparallel lines. Thus \(A A^{\mathsf T}=qI+J-\operatorname{diag}(J_q,\ldots,J_q)\). Its constant eigenvalue is \(q^2\), the nonconstant slope-block eigenvalues are 0, and the within-block zero-sum subspaces have eigenvalue \(q\). So \(\lambda=\sqrt q\). Both sides have common-neighbor count ≤1 for distinct vertices (two points with distinct abscissae determine at most one nonvertical affine line; equal abscissae yield none).

For bipartite tensor graph \(G^{\times h}\), the matrix is \(A^{\otimes h}\), so \(N_h=q^{2h}\), \(D_h=q^h\), \(\lambda_h=q^{h-1/2}\). Distinct same-side tuples differ in at least one component, whose common-neighbor count is at most one, so \(\mu_h\le q^{h-1}\), though this graph need not be \(C_4\)-free. The spectral hypothesis divided by \(D_h\) is implied by
\[
 \frac2q+\frac14+\frac{1}{4q^2}+\frac1{\sqrt q}+\frac{\sqrt2}{3}<1 .
\]
This holds for \(q\ge27\), e.g. bound the first, third, fourth and fifth terms respectively by .075, .001, .200 and .472. The leading graph dimension, added cost, and width scopes are all literal; the inequality is not a laser-method multiplicativity statement.

## 3. Robust output quotients (optional corollary)

For arbitrary deletion of \(b\) independent output dimensions rather than \(b\) coordinate edges, move the resulting \(E-b\)-dimensional slice space by a generic diagonal one-parameter subgroup of the vertex torus. All edge weights can be chosen distinct, so the limit selects some coordinate submask with \(E-b\) edges, without increasing the partially symmetric geometric border rank. For that submask reuse the same ambient graph in the triangle estimates: repeated-index term at most \((D+1)\ell+2s\); the added nonedges can include formerly legal edges, but \(t_1,t_2\) remain bounded by ambient common-neighbor and mixing bounds. More explicitly choose \(F\) as all newly allowed off-diagonal monomials outside the surviving mask; its intersection with ambient \(G\) does not spoil using the *surviving* mask for each triangle category and ambient \(G\) only for upper bounds on adjacency/common neighbors. If \(r-(E-b)\ge N\) the desired inequality is immediate; otherwise \(s\le N\) remains valid. The same count gives \(E-b\le D[r-(E-b)]\). Hence
\[
        \underline R_{\rm psym}(S')\ge E-b+\lceil(E-b)/D\rceil .
\]
This is a robustness lower, not an upper for general output quotients. The C970 unrestricted first Koszul injection, in its prime-index scope, is independently inherited by any output-slice subspace (no torus needed): the corresponding smaller first-Koszul domain is a subspace of its original injective domain.
