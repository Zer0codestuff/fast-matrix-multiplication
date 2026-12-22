# F335 — Exact leading conditioning constants for the standard Jordan multiplication pencil

For the fixed pencil \(T_d=(I_d,J_d)\) of F325 (the literal restriction \((xI+yJ_d)v\)), \(d\ge2\), measure bias by the **joint tensor Frobenius norm** \(\left(\|M'_0-I\|_F^2+\|M'_1-J_d\|_F^2\right)^{1/2}\). Let \(B_{\mathbb K}(\varepsilon)\) be the infimum of the maximum product of three Euclidean factor norms over length-\(d\) \(\varepsilon\)-approximants. The exact leading constants are
\[
 \lim_{\varepsilon\downarrow0}\varepsilon^{(d-1)/d}B_{\mathbb C}(\varepsilon)=1/d,\qquad
 \lim_{\varepsilon\downarrow0}\varepsilon^{(d-1)/2}B_{\mathbb R}(\varepsilon)=1/\mathcal M_d(S),
 \quad S=2\sqrt{2d-3},
\]
where
\[
 \mathcal M_d(S)=
 \max_{\sum_i\alpha_i=0,\ \sum_i\alpha_i^2\le S}
       \min_i\prod_{j\ne i}|\alpha_i-\alpha_j| .
\]
The real optimum is unique in sorted order, symmetric, and uses the full squared-norm budget. In particular the real constants for \(d=2,3,4,5\) are
\[
  1/2,\quad 1/\sqrt3,\quad 3\sqrt3/(2\sqrt5)^{3/2},\quad 9/14 .
\]
For every \(d\), the explicit degree-independent ratio band
\[
 \frac1d \left(\frac{2(d-1)}{S}\right)^{(d-1)/2}
 \le \frac1{\mathcal M_d(S)}
 \le \frac1d \left(\frac{2d}{S}\right)^{(d-1)/2}
\]
has upper/lower ratio \(<\sqrt e\). In particular the real leading constant is \(\Theta(d^{-5/4}(d/2)^{d/4})\) with absolute constants, while the complex constant decreases as \(1/d\). This comparison takes \(\varepsilon\downarrow0\) at each fixed \(d\); it does not claim uniform precision thresholds in \(d\), a leading constant for actual rounding, or a result for general Jordan bases in the same norm. The infimum constants are unchanged over \(\mathbb Q,\mathbb Q(i)\) by density with arbitrarily small unused bias margin.

## 1. Spectral projector numerator is uniformly asymptotic to one

Write \(K=M'_1(M'_0)^{-1}\). At any sufficiently close rank-\(d\) tape, \(M'_0\) is invertible and \(K\) is diagonalizable as in F325. It is also **cyclic**, since the Krylov matrix from \(e_d\) has nonzero determinant at \(J_d\), and hence nearby. Diagonalizability and cyclicity imply \(d\) distinct eigenvalues \(\mu_i\). The actual first-slice term for label \(i\) is \(E_i=P_iM'_0\) with \(P_i\) the uniquely determined rank-one spectral projector. Its atom amplitude is \(\sqrt{1+|\mu_i|^2}\|E_i\|_F\), invariant under scalar redistribution of the factors. By the spectral product formula,
\[
  \Gamma
  =(1+o(1))\left(\min_i\prod_{j\ne i}|\mu_i-\mu_j|\right)^{-1}
\]
uniformly as the tape bias tends to zero: each numerator \(\big(\prod_{j\ne i}(K-\mu_j I)\big)M'_0\) tends to \(J_d^{\,d-1}\), which has Frobenius norm 1. This uniform relation also handles eigenvalue clusters whose own product gaps tend to zero abnormally fast.

## 2. Complex leading constant

For \(t=\varepsilon^{1/d}\), the coefficients below the leading coefficient of the characteristic polynomial of \(K\) are \(O(\varepsilon)\), so in the characteristic polynomial of \(K/t\) all nonconstant subleading coefficients tend to zero. The constant coefficient has magnitude at most \(1+O(\varepsilon)\): at \(J_d\) the only nonzero determinant cofactor is the bottom-left one, of modulus 1. In \(K-J_d=(M'_1-J_d)-J_d(M'_0-I)+O(\varepsilon^2)\), this entry is just the bottom-left entry of \(M'_1-J_d\) plus \(O(\varepsilon^2)\) because the last row of \(J_d\) vanishes. For any limiting subsequence the scaled roots are all the \(d\)-th roots of one complex number of modulus at most 1 (zero allowed). Their derivative product has common magnitude at most \(d\), so the amplitude identity gives the universal leading lower \(1/d\). Conversely \(M'_0=I,\ M'_1=J_d+\varepsilon E_{d,1}\) takes all \(d\) roots equally spaced at radius \(t\), and attains \(1/d\). Both the lower and upper use the joint slice norm as normalized, not a separately rescaled spectral perturbation metric.

## 3. Real leading coefficient and realizability of the full trace budget

Write \(\mu_i=\sqrt\varepsilon\,\alpha_i\); by the real trace-square estimate in F325 they are uniformly bounded. Trace gives \(\sum_i\alpha_i\to0\). Linear expansion of the second trace gives
\[
 \operatorname{tr}K^2=2\operatorname{tr}\big(J_d(M'_1-J_d)-J_d^2(M'_0-I)\big)+O(\varepsilon^2).
\]
Since all eigenvalues are real, the left side is a nonnegative sum of their squares. The linear functional over the two jointly normed perturbations has Euclidean norm \(2\sqrt{\|J_d\|_F^2+\|J_d^2\|_F^2}=S\). Thus every limit of scaled real roots is feasible in \(\mathcal M_d(S)\); the projector formula proves the leading lower \(1/\mathcal M_d(S)\).

For upper attainability put \(C=\sqrt{2d-3}\) and
\[
 E_0=-(J_d^2)^\top/C,\qquad E_1=J_d^\top/C,\qquad E_K=E_1-J_d E_0.
\]
Their joint \((E_0,E_1)\) Frobenius norm is 1. \(E_K\) is purely first subdiagonal, with \(2/C\) in its first \(d-2\) entries and \(1/C\) in the last. For any distinct real roots \(\alpha\) of sum zero and squared sum \(S\), consider a fixed upper Hessenberg matrix \(L\) with superdiagonal ones, zero top \(d-1\) diagonals, and these first \(d-2\) subdiagonal entries; the last row is initially unspecified, other entries in its top rows vanish. Choose the last row to give characteristic polynomial \(\prod_i(z-\alpha_i)\). This is always possible uniquely: its coefficients depend linearly on the unknown row via the leading principal-minor characteristic polynomials, monic of successive degrees \(0,\ldots,d-1\), by expansion using the unit superdiagonal. Trace fixes its last diagonal to zero. Trace square fixes its last subdiagonal to \(1/C\), since half the target squared sum is \(C\) and the other subdiagonal sum is \(2(d-2)/C\).

With \(S_t=\operatorname{diag}(1,t,\ldots,t^{d-1})\), the matrix \(K_t=t S_t L S_t^{-1}=J_d+t^2 E_K+O(t^3)\) has exactly the desired eigenvalues \(t\alpha_i\). Set \(M'_0=I+t^2E_0,\ M'_1=K_tM'_0\). Their bias is \(t^2(1+O(t))\) with leading coefficient 1; take \(t=\sqrt\varepsilon(1-O(\sqrt\varepsilon))\) with an adequate positive margin so the bias is at most \(\varepsilon\). The spectral projector formula now attains the claimed constant for these nodes. In particular distributing bias across **both** pencil slices is essential to the stated normalization; fixing \(M'_0=I\) would give a different trace budget.

For the node maximization, centered ordered nodes are linear bijective functions of their \(d-1\) positive gaps. The feasible variance set in gaps is convex; coalescence gives objective zero and hence no maximizing boundary. Each log derivative product is strictly concave in the gaps: it is the sum of logs of cumulative intervals to the left and right of a fixed node, and those \(d-1\) interval linear forms have full rank in the gap coordinates. The minimum of finitely many strictly concave functions here is strictly concave (evaluate the active term at the mixture and use its strict inequality). Thus the optimum is unique, symmetry comes by reversal, and homogeneity saturates the budget. The small-d constants follow from symmetric nodes: \(d=4\), \((-a,-b,b,a)\) with \(a^2=5S/12,b^2=S/12\) maximizing \(2b(a^2-b^2)\); \(d=5\), \((-a,-b,0,b,a)\) with \(a^2=S/3,b^2=S/6\) balancing \(a^2b^2\) and \(2b^2(a^2-b^2)\).

## 4. Constant-factor-exact large-d estimate via a Jacobi matrix

Let \(P(z)=\prod_i(z-\alpha_i)\) and \(\kappa=(\sum_i |P'(\alpha_i)|^{-1})^{-1}\). On the nodes put weights \(w_i=\kappa/|P'(\alpha_i)|\). The polynomial of degree ≤\(d-1\) with values \({\rm sign}(P'(\alpha_i))\) at the nodes is the normalized last orthogonal polynomial for this measure: it has norm one, and its weighted product against a degree-≤\(d-2\) polynomial is zero by the leading coefficient formula for Lagrange interpolation. Its leading coefficient is \(1/\kappa\). Hence for the Jacobi matrix of multiplication by z, the product of its \(d-1\) positive consecutive offdiagonals is \(\kappa\) (recurrence leading ratios, starting orthonormal constant polynomial 1). The eigenvalues of that real symmetric matrix are the nodes; therefore its trace square yields \(2\sum a_i^2\le \sum\alpha_i^2\le S\). AM–GM gives \(\kappa\le (S/[2(d-1)])^{(d-1)/2}\). Since \(\min_i|P'(\alpha_i)|\le d\kappa\), this bounds \(\mathcal M_d(S)\) from above. Conversely the Chebyshev roots \(\sqrt{2S/d}\cos((2i-1)\pi/(2d))\) are centered with squared sum S, and their smallest monic derivative is at least \(d(S/(2d))^{(d-1)/2}\) by the explicit derivative. These two bounds differ by factor at most \((d/(d-1))^{(d-1)/2}<\sqrt e\). The proof uses standard elementary orthogonal polynomial recurrence, not a general Chebyshev extremal claim for this different objective.

## Replay and scope

Run `python3 f335-replay/check_jordan_constant_and_jacobi.py`. It independently checks exact Jacobi offdiagonal product and trace identities on rational node sets of sizes 2–9, and exact leading-companion row reconstruction and joint slice-error normalizations for the small optimizing patterns. Decimal roots propose rational proxies only; identities and error bounds are then checked with fractions. F325 cites de Silva–Lim and Stegeman for degeneracy, and classical eigenvalue perturbation for the exponent ingredients. The new content here is the **minimum over every tape** leading coefficient, its real variational formula and constant-factor-exact growth, not priority on Jacobi or Chebyshev tools. No unrestricted MM lower, no fixed-u fully rounded claim, no publication.
