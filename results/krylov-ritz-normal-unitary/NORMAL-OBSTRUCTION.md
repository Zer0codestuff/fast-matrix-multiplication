# Random Krylov Ritz matrices can be superpolynomially ill-conditioned even for normal inputs

26 December 2026. **Theorem.** There are absolute constants \(c,C>0\) and an infinite family of deterministic diagonal complex normal matrices \(A_n\), \(\|A_n\|_2\le1\), with distinct eigenvalues, such that for a single ordinary standard circular complex Gaussian starting vector \(b\) and an actual exact Krylov orthonormal frame \(Q\) of a specified dimension \(d_n<n\), with probability at least 0.9 its Ritz matrix \(H=Q^*A_nQ\) satisfies
\[
  \inf_{H=V\Lambda V^{-1}}\kappa_2(V)\ \ge\ \exp(c n^{1/C}\sqrt{\log n}),
\]
where the infimum is infinity if \(H\) is defective. More strongly, at a deterministic accuracy \(\varepsilon_n\le\exp(-c n^{1/C}\sqrt{\log n})\), the expected planar area of its \(\varepsilon_n\)-pseudospectrum exceeds \(n^s\varepsilon_n^\beta\) for every fixed \(s\) and every fixed \(\beta>0\), eventually along this family. We obtain a whole disk of radius \(\exp(-O(n^{1/C}))\) in the pseudospectrum with probability at least 0.9. Thus no polynomial-in-\(n\) high-probability eigenbasis-condition guarantee and no positive-power uniform expected-area guarantee can hold even in the normal-input case. Section 5 gives the same result for deterministic **real normal matrices and ordinary standard real Gaussian starts**, and for polynomial-bit dyadic entries. It is not a Hermitian or unitary counterexample; the separate all-unitary theorem gives the opposite conclusion on the circle. No finite floating-point Arnoldi or hardware claim.

This addresses both alternatives in Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3, Problem 3.5, lines 551–568, including the August 20 2026 update which reports Peng's negative result for arbitrary diagonalizable matrices with exponentially ill-conditioned input eigenbasis but explicitly leaves normal inputs unresolved. Our input has eigenbasis condition number exactly one. The full argument changes a weighted radial model into a literal iid Gaussian actual Krylov problem by pairs of almost coincident spectral nodes; no weighted-promise result alone is substituted for the claimed ordinary normal theorem.

## 1. A weighted normal model with almost diagonal moment Gram and exponentially suppressed feedback

Use a large integer \(k\). Put \(M=\lceil C_0 k^{24}\rceil\), \(m=(k+1)M\), and consider the \(m\) distinct complex nodes
\[
   z_{j,a}=2^j \exp(2\pi i a/M),\qquad 0\le j\le k,\quad 0\le a<M.
\]
They need not be norm-normalized yet. Let \(Y_{j,a}\) be independent copies of a fixed strictly positive random variable \(Y\) with positive finite mean \(\mu\) and finite variance. We will use specifically \(Y=X_1X_2/(X_1+X_2)\) for independent Exp(1) variables, so all constants are absolute. Consider the polynomial inner product
\[
  \langle f,g\rangle=\sum_{j,a} w_{j,a}\overline{f(z_{j,a})}g(z_{j,a}),
  \qquad w_{j,a}=2^{-j^2}Y_{j,a}/M .
\]
Let \(p\) be the monic degree-\(k\) orthogonal polynomial and \(H_k\) the projected multiplication-by-\(z\) on polynomials of degree \(<k\) in an orthonormal basis. These Gram spaces are nonsingular since weights positive and nodes distinct. This is only the intermediate weighted model.

Set \(h_i=2^{i^2/2}\) and \(e_i(z)=z^i/h_i\) for \(0\le i\le k\). Here \(h_i\) is a specified scaling, NOT the exact polynomial norm. Let \(G_{il}=\langle e_i,e_l\rangle\). Define
\[
  \widehat Y_j(t)=M^{-1}\sum_{a=0}^{M-1}Y_{j,a}\exp(2\pi i at/M).
\]
For integer \(|t|\le k<M\), the mean is \(\mu\) if \(t=0\) and zero otherwise; independence gives mean squared deviation \(\operatorname{Var}(Y)/M\) (also for the complex Fourier coefficient). Put \(\epsilon=k^{-10}\). Markov on squared deviation and a union bound over \((k+1)(2k+1)\) entries give probability at least 0.99 for large \(k\) (or increasing \(C_0\)) of
\[
 |\widehat Y_j(t)-\mu 1_{t=0}|\le\epsilon\quad\text{for every }j,t. \tag{1}
\]
No independence of these Fourier entries is asserted.

On this event exact completion of squares gives
\[
 G_{il}=2^{-(i-l)^2/4}\sum_{j=0}^k
       2^{-(j-(i+l)/2)^2}\widehat Y_j(l-i).
\]
The integer sum of the Gaussian sequence \(2^{-(j-x)^2}\) is bounded by an absolute constant uniformly in real \(x\). Thus each diagonal lies between \(\mu/2\) and an absolute upper bound (the term \(j=i\) is present), and for \(i\ne l\),
\[
             |G_{il}|\le C_1\epsilon\, 2^{-(i-l)^2/4}.              \tag{2}
\]
The off-diagonal row sums are \(O(\epsilon)\), so this normalized full Gram and each principal block have \(\lambda_{\min}\ge \mu/4,\ \lambda_{\max}\le C_2\). This is a condition of the normalized monomials for these chosen weights, not of the unscaled Vandermonde.

Write \(a=\log 2\) (natural logarithm) and choose
\[
    \theta=\sqrt{a\log(1/\epsilon)/16}=\Theta(\sqrt{\log k}).
\]
Uniformly, completing the square in the series gives
\[
 \sum_{s\in\mathbb Z} e^{\theta|s|} 2^{-s^2/4}
     \le C_3 e^{\theta^2/a}= C_3 \epsilon^{-1/16}.
\]
For the principal \(k\)-by-\(k\) Gram \(G_{<k}\), conjugate by the diagonal weights \(L_{ii}=e^{\theta(k-i)}\). The diagonal is unchanged and the off-diagonal row sums of \(L G_{<k}L^{-1}\) are at most \(C_1 C_3\epsilon^{15/16}\). Since for large \(k\) this is smaller than \(\mu/4\), the inverse has infinity operator norm at most \(4/\mu\), by the ordinary diagonal/Neumann series (diagonal entries bounded below by \(\mu/2\)). The scaled RHS \(g_i=\langle e_i,e_k\rangle\) likewise satisfies \(\|Lg\|_\infty\le C_1C_3\epsilon^{15/16}\).

The monic orthogonal polynomial is
\[
  p(z)=z^k-h_k\sum_{i=0}^{k-1} x_i e_i(z),\qquad
  G_{<k}x=g .
\]
There is no approximation: this is exactly orthogonal projection of \(e_k\) before restoring the monic leading scale. Hence \(\|Lx\|_\infty\le (4C_1C_3/\mu)\epsilon^{15/16}\le1\) eventually. For its coefficients \(p(z)=\sum_{i=0}^k p_i z^i\), including \(p_k=1\),
\[
        |p_i|\le \exp\!\left(\frac a2(k^2-i^2)-\theta(k-i)\right)
            \quad (0\le i\le k).                                \tag{3}
\]
The small factor in (3) is a long-range feedback suppression; it does not assert the ordinary moments are all small. The variance and independence are on the original positive weights of this intermediate model, not on Ritz matrix entries.

## 2. A whole pseudospectral disk, and intrinsically huge eigenbasis condition

For any complex \(z\), define the polynomial \(q_z(\zeta)=(p(\zeta)-p(z))/(\zeta-z)\), with the polynomial divided-difference extension at equality. It is monic degree \(k-1\). Its image under \(H_k-zI\) is the polynomial \(-p(z)\cdot1\), because projection of \(p\) onto the lower space is zero. The normalized Gram lower bound in §1 shows \(\|q_z\|\ge c_4 h_{k-1}\): its coefficient along \(e_{k-1}\) is exactly \(h_{k-1}\). The constant polynomial has norm \(O(1)\). Consequently in actual orthonormal coordinates
\[
       \sigma_{\min}(H_k-zI)\le C_5 |p(z)|/h_{k-1}.               \tag{4}
\]
For \(|z|\le1\), by (3) and \(\max_{i\in\mathbb R}(\theta i-a i^2/2)=\theta^2/(2a)\),
\[
   |p(z)|\le(k+1)\exp(a k^2/2-\theta k+\theta^2/(2a)).
\]
Dividing by \(h_{k-1}=\exp(a(k-1)^2/2)\) shows uniformly on that closed disk
\[
 \sup_{|z|\le1}\sigma_{\min}(H_k-zI)
 \le \exp(-\theta k+a k+O(\theta^2+\log k))
 \le \tfrac14 \exp(-\theta k/2)                                 \tag{5}
\]
eventually. This is independent of actual distinct root gaps and of diagonalizability. The entire unit disk is thus included in an exponentially small pseudospectrum of this weighted model, despite the original diagonal matrix having condition one (but large norm before scaling).

The eigenbasis consequence does not need a simple-root assumption. For a diagonalization \(H=V\Lambda V^{-1}\), the inequality
\[
 \|(H-zI)^{-1}\|\le\kappa_2(V)/\operatorname{dist}(z,\operatorname{spec}H)
\]
implies its epsilon-pseudospectrum is contained in the union of at most dimension-many disks of radius \(\kappa_2(V)\epsilon\). Thus if a disk of radius \(R\) is contained, \(\kappa_2(V)\ge R/(\sqrt{\dim H}\,\epsilon)\). This applies to every diagonalizer, unaffected by arbitrary column scaling or permutation, and is trivial for a defective \(H\) under the stated convention. There is no assumption of independent eigenvalues.

One may also check the projector norm itself on the limiting weighted model at simple spectrum. The companion representation of projected multiplication in the monomial basis shows it is cyclic, so a repeated root is defective. Otherwise choose a root \(\lambda\) of least modulus \(r\). Its actual right eigenpolynomial \(q=p/(z-\lambda)\) is monic of degree \(k-1\), the left eigenfunctional is evaluation at \(\lambda\), and evaluation of \(q\) is \(p'(\lambda)\). Thus the spectral projector has norm
\[
 \|P_\lambda\|=\|q\|\|\operatorname{eval}_\lambda\|/|p'(\lambda)| .
\]
In particular \(\|P_\lambda\|\le\kappa_2(V)\) for any diagonalizer.
Set \(t=\log\max(1,r)\). The coefficient bound on \(p_0\), or \(r=0\) if it vanishes, gives \(t\le ak/2-\theta\) for large \(k\). Define \(F_s(u)=\max_{0\le i\le s,\ i\in\mathbb Z}(ui-ai^2/2)\). Testing the normalized monomials shows \(\|\operatorname{eval}_\lambda\|\ge c e^{F_{k-1}(t)}\) if \(r\ge1\), and the same at \(t=0\) by the constant test if \(r<1\). For \(R_0=e^t\), Jensen's elementary polynomial Mahler formula
\[
 M_{R_0}(p)=\prod_\nu\max(R_0,|\lambda_\nu|)
                  \le\sum_i |p_i|R_0^i
\]
follows by averaging \(\log|p(R_0 e^{i\varphi})|\) (or by continuity on boundary roots). Also \(|p'(\lambda)|\le 2^{k-1}M_{R_0}(p)/R_0\) since \(r\le R_0\). From (3),
\[
 \log M_{R_0}(p)\le \log(k+1)+ak^2/2-\theta k+F_k(t+\theta).
\]
Since \(t+\theta\le ak/2\), a maximizing integer \(i\) for the last \(F\) is at most \(k/2+1\le k-1\) for large \(k\). Testing that same integer in the previous \(F\) gives \(F_k(t+\theta)-F_{k-1}(t)\le\theta(k/2+1)\). Combining with \(\|q\|\ge c h_{k-1}\) yields
\[
    \log\|P_\lambda\|\ge \theta(k/2-1)-2ak-O(\log(k+1))
                       =\Omega(k\sqrt{\log k}).
\]
This checks the actual orthonormal-coordinate projector, not a possibly ill-conditioned monomial companion norm. The transfer below relies only on the stronger uniform disk statement (5), so it does not need any simplicity or gap estimate.

## 3. From weighted model to a literal ordinary iid Gaussian Krylov experiment

Relabel the \(m\) unscaled centers as \(z_s\), with \(j(s)\) its radius index, and put \(P(z)=\prod_{s=1}^m(z-z_s)\). Define positive deterministic separations
\[
    \delta_s=\frac{2^{-j(s)^2/2}}{\sqrt M\, |P'(z_s)|}.
\]
Every denominator is finite nonzero. On a \(2m\)-dimensional space define the diagonal normal matrix before scaling
\[
    D_\tau=\operatorname{diag}\big(z_s,\ z_s+\tau\delta_s:\ 1\le s\le m\big),
    \qquad \tau>0 .
\]
Use one ordinary standard circular complex Gaussian \(b\) of length \(2m\), independent coordinates. Write its entries in each pair \(b_{s,1},b_{s,2}\), their squared magnitudes \(X_{s,1},X_{s,2}\) iid Exp(1). They are nonzero with probability one. All diagonal entries of \(D_\tau\) are distinct whenever \(\tau\max_s\delta_s\) is less than one quarter of the minimum separation of the centers (and \(\tau>0\)). Hence the exact Krylov dimension can reach \(2m\); choose the actual order \(m+k<2m\).

An actual basis of this Krylov subspace is obtained by evaluating the following polynomials on \(D_\tau\) and applying them to \(b\):
\[
    z^\ell\quad (0\le\ell<m),\qquad
    \tau^{-1} P(z) z^l\quad (0\le l<k).
\]
For \(\tau\ne0\) they span exactly all polynomials of degree \(<m+k\) by distinct leading degrees, including the tau-dependent scalings. Denote their column matrix \(W_\tau\). For fixed \(b\), it has a continuous limit \(W_0\) as \(\tau\) decreases to zero. The first \(m\) columns converge to vectors \((b_{s,1},b_{s,2})z_s^\ell\) on each pair. Their span is the full direct sum of the nonzero pair-center lines \(E_s=\operatorname{span}\{(b_{s,1},b_{s,2})\}\), by the invertible \(m\)-node Vandermonde. Call this subspace \(E\). The remaining \(k\) columns converge on pair \(s\) to
\[
        (0,b_{s,2})\,\delta_s P'(z_s) z_s^l
\]
because the first node evaluates to zero, while the difference quotient at the second node is the literal derivative. Project these \(k\) columns orthogonally away from \(E\). The projection of \((0,b_{s,2})\) onto \(E_s^\perp\) has squared norm
\[
       X_{s,2}-X_{s,2}^2/(X_{s,1}+X_{s,2})
            =X_{s,1}X_{s,2}/(X_{s,1}+X_{s,2})=:Y_s>0 .
\]
Thus the second limiting subspace is exactly a polynomial Krylov subspace on \(m\) normal centers, with orthogonal residual pair lines as its ambient eigenbasis and spectral squared weights
\[
   |\delta_s P'(z_s)|^2 Y_s=2^{-j(s)^2}Y_s/M .
\]
These \(Y_s\) are independent between pairs, with the same strictly positive law. Their mean is an absolute positive number (Y at least \(1/2\) when both \(X_i\ge1\), an event of probability \(e^{-2}\)), and variance finite since \(Y\le X_{s,1}\). This is precisely the intermediate model in §1, not assumed as the actual start. Its polynomial directions are linearly independent because \(k<m\) and all residual weights nonzero. They are orthogonal to \(E\). It follows that \(W_0\) has full column rank \(m+k\) for these \(b\).

The continuous orthonormalization \(Q_\tau=W_\tau(W_\tau^*W_\tau)^{-1/2}\) converges to the corresponding orthonormal frame \(Q_0\). Since \(D_0\) is scalar \(z_s\) on each pair, it preserves both \(E\) and the orthogonal sum of all residual pair lines. In the span of \(W_0\) its compressed map is therefore unitarily equivalent to the direct sum of \(\operatorname{diag}(z_s)\) on \(E\) and \(H_k\) of §1 on the \(k\) derivative directions. In particular its minimum singular value at any \(z\) is bounded above by that of the latter block. No cross dependence of \(b\) and the deterministic matrix enters this limit. The finite-tau \(Q_\tau\) is a frame of the actual unweighted iid Gaussian Krylov space.

## 4. Quantitative finite separation and probability, deterministic input and full negative answer

A deterministic sufficiently small \(\tau\) already follows by dominated convergence of the high-probability event (1) and the pointwise convergence of the orthonormal frame on nonzero starts. We give a generous explicit uniform finite bound to remove any concern about per-start selection.

Take the additional event
\[
   m^{-4}\le X_{s,p}\le m^2\qquad(s\in[m],\,p=1,2).
\]
Its failure probability is at most \(2m(m^{-4}+e^{-m^2})=o(1)\). All estimates below are on its intersection with (1). Write \(L=k+\lceil\log_2(M+2)\rceil+\lceil\log_2(m+2)\rceil\). The unscaled centers have pairwise distances at least \(1/M\) (same radius: \(\sin(\pi/M)\ge2/M\); different radii: radial gap at least one), and at most \(2^{k+1}\). Thus
\[
   M^{-(m-1)}\le |P'(z_s)|\le 2^{(k+1)(m-1)},\qquad
   2^{-k^2/2-(k+1)(m-1)}/\sqrt M\le\delta_s\le M^{m-1}.
\]
Each separation scale has binary logarithmic magnitude \(O(m L+k^2)\).

The limiting basis has the following uniform norm envelopes. The \(m\)-node Vandermonde inverse columns are coefficients of the Lagrange polynomials \(P(z)/((z-z_s)P'(z_s))\); their coefficient l1 norm is at most \((1+2^k)^{m-1} M^{m-1}\) by the preceding separation and product bound. On center-line unit coordinates the first \(m\) columns are that Vandermonde multiplied by the positive center norms at least \(m^{-2}\). Its inverse on \(E\) has operator norm \(\le 2^{C_6 mL}\). The second \(k\) columns have norm \(\le2^{C_7(k^2+\log(m+2))}\): each entry magnitude is at most \(|b_{s,2}|\,2^{-j(s)^2/2}2^{j(s)l}/\sqrt M\), where \(k^2/2\) bounds \(-j^2/2+jl\) for \(l<k\). Their projection to \(E^\perp\) has least singular value bounded below by an absolute constant on (1): its normalized Gram on \(e_0,\ldots,e_{k-1}\) is bounded below by \(\mu/4\), and the column scalings \(h_i\ge1\). For a linear combination \((u,v)\) of first and second groups, the \(E^\perp\) component of \(W_0(u,v)\) bounds \(\|v\|\) up to that absolute constant, then its \(E\) component and the bound of the second group in \(E\) bound \(\|u\|\) by \(2^{C_8(mL+k^2)}\|W_0(u,v)\|\). Hence
\[
      \sigma_{\min}(W_0)\ \ge\ 2^{-C_9(mL+k^2)}.                 \tag{6}
\]

For all \(\tau\) with \(\tau\max_s\delta_s\le1/(4M)\), uniform Taylor estimates give
\[
          \|W_\tau-W_0\|\le \tau\,2^{C_{10}(m L+k^2)}.            \tag{7}
\]
The first \(m\) columns use the bound of the derivative of \(z^\ell\) on \(|z|\le2^{k+1}\), times \(\tau\delta_s|b_{s,2}|\). For second columns use the integral Taylor remainder of \(P(z)z^l\), divided by tau. It is bounded by \(C\tau\delta_s^2|b_{s,2}|\) times the sup of its second derivative on the line segment, contained in the same disk. The polynomial is a product of \(m+l\) linear factors (including \(z\) factors), each at most \(2^{k+2}\) there; the second derivative is bounded by \((m+k)^2(2^{k+2})^{m+k}\). Multiplying by the total Frobenius count bound \(2m(m+k)\) and maximum Gaussian magnitude \(m\) proves (7). Also \(\|D_\tau-D_0\|\le\tau M^{m-1}\).

To compare frames explicitly, put \(R=(W_0^*W_0)^{1/2}\) and \(\bar Q_\tau=W_\tau R^{-1}\), so \(\bar Q_0=Q_0\) is isometric. If \(v=\|\bar Q_\tau-Q_0\|\le1/10\), then \(\|\bar Q_\tau^*\bar Q_\tau-I\|\le 2v+v^2\); its inverse square root differs from I by \(O(v)\) by the real spectral theorem on \([1/2,2]\). Thus the actual orthonormal frame \(Q'_\tau=\bar Q_\tau(\bar Q_\tau^*\bar Q_\tau)^{-1/2}\) satisfies \(\|Q'_\tau-Q_0\|\le C v\). Any other actual frame is unitarily equivalent. By (6)–(7) and \(\|D_0\|=2^k\), the unscaled compressed matrices in these literal frames differ by at most \(\tau\,2^{C_{11}(m L+k^2)}\) for small tau. All constants \(C_i\) are absolute and can be chosen from the displayed elementary coefficient/Gram bounds; no eigenvalue gap is used.

Choose deterministically the dyadic
\[
              \tau=2^{-\lceil m^3 L\rceil}
\]
for sufficiently large \(k\). The exponent \(m^3 L\) dominates every absolute-constant exponent \(C_i(m L+k^2)\) above, and \(\theta k\). All finite tau constraints hold, and the compressed perturbation norm is at most \(\tfrac14 e^{-\theta k/2}\) on the common event. This choice is made before seeing \(b\). The minimum separation in \(D_\tau\) is at least the smaller of \(1/(2M)\) and \(\tau\min_s\delta_s\), so its logarithmic inverse is \(O(m^3L)\).

Finally set \(A_n=2^{-k-1} D_\tau\) with \(n=2m\). Its norm is at most one; scaling does not change Krylov subspaces or condition numbers. The singular-value perturbation inequality (change by at most operator norm), combined with direct-sum limit and (5), proves for the actual finite-tau compression \(H\), on the common event,
\[
 \sigma_{\min}(H-zI)<\varepsilon_k:=e^{-\theta k/2}
     \quad\text{for every } |z|\le 2^{-k-1}.
\]
The common event has probability at least 0.9 for all large \(k\). Therefore
\[
 \mathbb E\operatorname{area}\Lambda_{\varepsilon_k}(H)
     \ \ge\ 0.9\,\pi\,2^{-2k-2}.
\]
For every fixed positive \(\beta\) and every fixed \(s\), the ratio of this lower bound to \(n^s\varepsilon_k^\beta\) tends to infinity: \(n=2(k+1)\lceil C_0k^{24}\rceil=\Theta(k^{25})\), \(\log n=O(\log k)\), \(\theta=\Theta(\sqrt{\log k})\). Hence it refutes any positive-power polynomial-\(n\) expected pseudospectral-area estimate, stronger than requiring beta near two.

On the same event every diagonalizer must by §2 have condition at least \(2^{-k-1}/(\sqrt{m+k}\,\varepsilon_k)=\exp(\Omega(k\sqrt{\log k}))\). This lower holds for the actual selected frame, not relying on continuity of a particular eigenspace or conditioning under eigenvalue collision. In terms of dimension it is \(\exp(\Omega(n^{1/25}\sqrt{\log n}))\). The dimension choice \(d_n=m+k\) is predetermined by \(n\) and uses no random/adaptive early stopping.

## 5. Real normal inputs with real Gaussian starts, and explicit fine dyadic grids

Take the same construction with even \(M>2k\), rounding upward by at most one, and preserve conjugate symmetry. Each nonreal center and its conjugate, and their corresponding near copies, are represented in real coordinates by the usual real two-by-two normal block for complex scalar \(z=x+iy\), namely \(\left[\begin{smallmatrix}x&-y\\ y&x\end{smallmatrix}\right]\). The real centers and their near copies are scalar coordinates. The dimension remains \(2m\). The polynomial \(P\) is real (its roots are conjugation-invariant), and \(\delta_{\bar s}=\delta_s\) since they use equal \(j(s)\) and conjugate values of \(P'\); thus the exact finite-tau family has this real normal realization, not an approximation to it.

Use an ordinary standard real Gaussian in its real physical coordinates. In the complex eigenbasis, each conjugate pair has mutually conjugate coefficients, up to the fixed eigenvector phase convention. The squared magnitudes on the two conjugate nodes are equal, each Exp(1), since the two real coordinates give \((g_1^2+g_2^2)/2\). Different conjugate or real eigenvalue groups, and the center group versus near-copy group, draw independent real Gaussian coordinates. The two real directions on each circle have \(\chi^2_1\) squared magnitudes, with mean one and finite second moment. The pair-cluster limit in §3 is unchanged in complexification, with the two residual weights equal on conjugate centers and with the real-direction law \(Y_r=X_1X_2/(X_1+X_2)\) for independent \(\chi^2_1\) variables. All complexification dimensions are as counted before. In particular the original physical start is not anisotropic and we do not condition it on conjugate weights being equal by chance; equality is forced by the fixed real normal representation.

For each radial index \(j\), its Fourier sum now has independent contributions from conjugate pairs and the two real endpoints. The contribution of each nonreal pair equals \(2Y_{j,a}\cos(2\pi at/M)/M\); each real endpoint has coefficient of absolute magnitude \(1/M\). Therefore variance is \(O(1/M)\) uniformly in \(j,t\); independence of distinct groups suffices. The mean differs from \(\mu\,1_{t=0}\) by at most \(2|\mu_r-\mu|/M\), where \(\mu\) is as in the complex proof and \(\mu_r=\mathbb E Y_r\) is finite. Both are strictly positive; the real mean difference is negligible relative to \(\epsilon\), since \(M\) has order \(k^{24}\). Apply the same Markov union bound with, for example, deviation \(\epsilon/2\); increasing the absolute \(C_0\) gives (1) with probability 0.99. Thus §§1–2 apply literally. All real polynomial evaluations span the real Krylov space, and its complexification is the complex polynomial Krylov space just analyzed; a real orthonormal frame is also a complex orthonormal frame for it. The real matrix Ritz compression therefore has the same complex spectral and pseudospectral bounds. The compact-start condition of §4 still has probability \(1-o(1)\): for an endpoint's \(\chi_1^2\), \(\Pr(X<m^{-4})=O(m^{-2})\) by the bounded normal density, and \(\Pr(X>m^2)\le1/m^2\) by Markov. Even a union over all \(2m\) coordinates is \(o(1)\). This proves the real-input, real-start statement with the same deterministic tau, norm and dimension bounds.

An explicit polynomial-bit dyadic variant is possible for either field of input coordinates. Retain the constructed finite \(\tau=2^{-\lceil m^3L\rceil}\), and approximate each unscaled complex node of \(D_\tau\) by real and imaginary dyadic coordinates with absolute node error at most \(2^{-T}\), \(T=\lceil 2m^3L\rceil\), preserving exact conjugation and reality for the real realization. All entries can be so chosen deterministically. Original spacing is at least \(2^{-m^3L-O(mL+k^2)}\), much greater than \(2^{-T}\), so distinctness is preserved. The perturbed diagonal matrix is still normal (the real realization still consists of scalar and normal two-by-two blocks). Its ordinary Gaussian law in the same fixed physical orthonormal basis is unchanged. Use precisely the polynomial basis of §3 with the **original** \(P\) and \(\tau\) to compare Krylov columns at the new nodes. For any nonzero \(\tau\) these polynomials are still a basis of all polynomials of degree \(<m+k\); normality or exact old nodes is not needed for that span. On the compact-start event their first-group differences are bounded as in §4 by node error times the derivative bound. Second-group differences use the first derivative of \(P(z)z^l\) times node error divided by the original \(\tau\); this gives the bound
\[
   \|\widetilde W_\tau-W_\tau\|
       \le 2^{-T}\tau^{-1} 2^{O(mL+k^2)} .
\]
The uniform \(\sigma_{\min}(W_\tau)\ge \sigma_{\min}(W_0)/2\) follows from (6)–(7) at the chosen tau. Apply the same near-isometry/polar frame argument of §4 with \(W_\tau\) as the reference. Thus the unscaled compression perturbation caused by dyadic approximation is at most \(2^{-T}\tau^{-1}2^{O(mL+k^2)}=o(e^{-\theta k/2})\). This is strictly below the margin in (5) and §4. The final dyadic scale \(2^{-k-1}\) keeps norm at most one (unscaled maximum radius at most \(2^k+1\), well within \(2^{k+1}\)). The output matrices now have polynomial binary entry height \(O(m^3L+k)\), and the same theorem follows for literal dyadic diagonal matrices and real dyadic normal block matrices. No fixed IEEE exponent or precision range is implied.

## 6. Scope and current priority

Primary Amsel et al. arXiv:2602.05394v3, https://arxiv.org/html/2602.05394v3, §3.3, Problem 3.5 lines 551–568, explicitly asks random-start Ritz eigenbasis-condition polynomial or small expected epsilon-pseudospectrum; after Richard Peng's 2026 reported negative result with extremely ill-conditioned input eigenbasis, the August 20 update explicitly leaves normal inputs and polynomially conditioned diagonalizable inputs open. Peng's cited direct https://yangpliu.github.io/repo/two-step-ritz-obstruction/paper.pdf is a real-Gaussian k=2 ill-conditioned-input obstruction, not our diagonal or real-normal many-mode construction. The positive all-unitary theorem in the adjacent paper uses a separate exact Christoffel–Darboux and Koebe argument, so there is no contradiction: the radial weights here rely on many radii and center/near-copy scales. Classical moment polynomials, basic Gaussian spectral weights, monic polynomial projection and singular-value variational facts are credited; the construction's new elements are the controlled radial Gram suppressing distant polynomial feedback and the literal ordinary iid pair-cluster simulation of arbitrary positive weights.

This is a negative exact randomized Krylov conditioning theorem, not a new dense matrix multiplication rank/exponent, a positive method for arbitrary nonnormal diagonalization, a backward-instability proof for running finite precision Arnoldi, or evidence against standard Hermitian Lanczos.
