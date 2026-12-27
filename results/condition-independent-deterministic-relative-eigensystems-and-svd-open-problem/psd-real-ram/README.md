# Deterministic, condition-independent multiplicative orthogonal PSD eigendecomposition in near matrix-multiplication arithmetic time

New theorem in the square-root Real RAM (real field arithmetic, square roots and comparisons at unit cost; complex represented by two reals). Given any Hermitian positive semidefinite \(A\) of order \(n\), and \(0<\epsilon<1/2\), deterministically compute an exactly unitary \(Q\) and a real nonnegative diagonal \(D\) with \(D_{ii}=(Q^*AQ)_{ii}\) such that
\[
  (1-\epsilon)A\preceq QDQ^*\preceq(1+\epsilon)A.
\]
Zeros are exact, and the sorted entries of \(D\) approximate *all* positive eigenvalues multiplicatively, with no spectral-gap or condition-number parameter. For every fixed feasible multiplication exponent \(\omega'>2\), the arithmetic complexity is \(O(n^{\omega'}\operatorname{polylog}(n/\epsilon))\). There is also a self-contained classical \(O(n^3\log^2(n/\epsilon))\) implementation using classical polynomial coefficient-free median bracketing and max-entry Jacobi. No new ordinary MM exponent, finite precision, or rational bit-size bound is asserted.

**Direct named prior/open problem.** Diakonikolas, Tzamos and Kane, *A Strongly Polynomial Algorithm for Approximate Forster Transforms and its Application to Halfspace Learning* ([arXiv:2212.03008](https://arxiv.org/abs/2212.03008), STOC 2023), Proposition 4.1 gives randomized strongly polynomial multiplicative PSD eigendecomposition with polynomial dependence on \(1/\epsilon\). Their §8 explicitly asks for a strongly polynomial approximate eigendecomposition with polylogarithmic dependence on \(1/\epsilon\), and for a deterministic algorithm. This result answers both **arithmetic** aspects, in the Real RAM (and strengthens the output to exact orthogonality and literal Rayleigh diagonals). Their rational bit-complexity aspect is not settled by square-root Real RAM operations. For the strongest current additive arithmetic comparator, see Sobczyk, *Deterministic Complexity Analysis of Hermitian Eigenproblems* ([ICALP 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2025.131), [arXiv:2410.21550](https://arxiv.org/abs/2410.21550)). It gives efficient deterministic normwise additive diagonalization; the latter alone does not give relative precision for arbitrarily small eigenvalues. The contemporary mixed-precision Jacobi analysis [arXiv:2606.28069](https://arxiv.org/abs/2606.28069) uses preconditioned scaled condition numbers. Classical high-relative-accuracy Jacobi and rank-revealing decompositions are important prior methods; our arithmetic bound here depends on neither a scaled condition number nor global spectral spread.

## 1. Median scale and bounded additive eigenspaces

Separate the exact nullspace at the start. Select a basis of the range from independent columns, orthonormalize it by Cholesky of its Gram matrix, and similarly complete the orthogonal complement. All exact rank decisions use ordinary field elimination. Only the positive definite block is now processed. Empty and scalar blocks are finished.

At a positive definite block \(H\) of order \(m\ge2\), write its eigenvalues in descending order, put \(k=\lfloor m/2\rfloor\), \(j=k+1\), and let \(e_i\) be their elementary symmetric functions. Use the actual exact characteristic polynomial (Keller-Gehrig branching algorithm, [1985](https://www.wlkl.ch/myPdfs/fastCharacteristicPolynomial.pdf), time \(O(m^{\omega'}\log m)\) for arbitrary matrices). Set
\[
 \mu=e_j/e_{j-1}>0.
\]
Every \((j-1)\)-term is missing at least one of the first \(j\) labels: extend by one such label of value at least \(\lambda_j\). Every resulting \(j\)-term occurs at most \(j\) times. Conversely, every \(j\)-term contains a label from the tail \(j,\ldots,m\); delete one such label. For a fixed \((j-1)\)-term there are at most \(m-j+1\) such extensions, each factor at most \(\lambda_j\). Positivity gives
\[
 \lambda_j/j\le\mu\le(m-j+1)\lambda_j,
 \qquad \mu/m\le\lambda_j\le m\mu.                     \tag{1}
\]
No roots or gap assumptions enter this scale calculation.

A standalone alternative without characteristic polynomials: form \(H=XX^*\) by Cholesky, select \(j\) columns of \(X^*\) by exact maximum residual norm greedy QR, and let \(p>0\) be the last selected residual norm. The selected triangular matrix is \(\operatorname{diag}(p_1,\ldots,p_j)R\), where \(p_i\ge p\), \(R\) is unit triangular and every offdiagonal entry has absolute value at most one (each subsequent residual norm was at most the selected one). Expanding the triangular inverse by increasing paths gives every inverse entry at most \(2^j\), hence its operator norm at most \(j2^j\). The selected original bank has least singular value at least \(p/(j2^j)\). The full residual bank after \(j-1\) columns has column norms at most \(p\); the optimal singular-value minmax characterization and squared singular values of \(X^*\) therefore give
\(p^2/(j^2 4^j)\le\lambda_j\le mp^2\).
Use the continuous strictly decreasing \(f(t)=\operatorname{tr}[H(H+tI)^{-1}]\) and bracket the crossing \(k+1/2\) by \(\mathrm{lo}=p^2/(4j^3 4^j)\), \(\mathrm{hi}=4m^2p^2\). At lo, first \(j\) masses sum at least \(j-1/4>k+1/2\); at hi, first \(k\) masses at most \(k\), tail at most \(mp^2m/\mathrm{hi}\le1/4\). Bisect geometrically until hi/lo at most 2 (square roots allowed; log initial ratio is \(O(m+\log m)\), so \(O(\log m)\) tests). Select \(\mu=\mathrm{hi}\). From \(f(\mu)\le k+1/2\) follows \(\mu>\lambda_j/(4j)\), while \(f(\mathrm{lo})>k+1/2\) gives \(\mathrm{lo}<2\sum_{i>k}\lambda_i\). Hence for either implementation
\[
 \mu/(4m)\le\lambda_j\le4m\mu.                         \tag{2}
\]
The greedy steps and inverse tests cost classical \(O(m^3\log m)\).

Form the actual bounded Hermitian \(F=H(H+\mu I)^{-1}\), with spectrum in \((0,1)\). Obtain an exactly orthonormal \(Z\) such that
\(\|Z^*FZ-\operatorname{diag}(Z^*FZ)\|_F\le\nu\), with \(\nu=2^{-20}\delta/m^3\), where \(\delta=\epsilon/[1000(1+\lceil\log_2 n\rceil)]\). Here and below \(F\) without a subscript on norms means Frobenius norm. One near-MM implementation is the additive Real RAM Hermitian eigensolver of Sobczyk with normalized tolerance \(\alpha\le\nu^2/(10^5m^3)\). It returns \(\widetilde Z,\widetilde D\) with \(\|\widetilde Z-U\|\le\alpha\) for unitary \(U\), \(\|F-\widetilde Z\widetilde D\widetilde Z^*\|\le\alpha\). Exact Cholesky \(R^*R=\widetilde Z^*\widetilde Z\) and \(Z=\widetilde ZR^{-1}\) make \(Z\) unitary. Indeed \(\|R^*R-I\|\le3\alpha\), every squared Cholesky pivot lies in \([1-3\alpha,1+3\alpha]\) by Schur complement minmax, and \(\|R-I\|_F^2=\mathrm{tr}(R^*R)+m-2\mathrm{tr}R\le9m\alpha\). Hence \(\|\widetilde Z-Z\|=\|R-I\|\le3\sqrt{m\alpha}\), \(\|\widetilde D\|\le(1+\alpha)/(1-\alpha)^2\), and \(\|Z^*FZ-\widetilde D\|_F\le\nu\) by the triangle inequality and these margins. Removing the diagonal is a Frobenius contraction. The tolerance only costs polylogarithmic factors. Classical alternative: repeatedly annihilate a maximal offdiagonal entry by an exact two-by-two Hermitian Jacobi rotation (real square roots suffice). The squared offdiagonal Frobenius sum contracts by \(1-2/[m(m-1)]\) (for \(m=2\), one rotation suffices). Use a heap keyed by the squared offdiagonal magnitudes: every rotation changes \(O(m)\) entries and has \(O(m\log m)\) update cost, including accumulating \(Z\). This gives \(O(m^3\log m\log(m/\nu))\).

In the normalized \(F\) spectrum choose a low threshold in \([1/(32m+1),1/(16m+1)]\) and a high threshold in \([16m/(16m+1),32m/(32m+1)]\). For each interval, insert the at most \(m\) diagonal values of \(Z^*FZ\) lying in it, and take the midpoint of the largest remaining gap, including endpoints. Each interval has length at least \(1/(100m)\), so each chosen threshold has distance at least \(1/[200m(m+1)]\) from every diagonal. The associated physical \(H\) cutoffs \(a,b\) lie respectively in \([\mu/(32m),\mu/(16m)]\), \([16m\mu,32m\mu]\). By Weyl there are the same numbers of true and approximate labels below/above each threshold. By (2), there are at most \(\lfloor m/2\rfloor\) labels above \(b\), and at most \(m-j\le\lfloor m/2\rfloor\) below \(a\). Denote the approximate high and low orthonormal banks by \(U_+,U_-\), the corresponding true eigenspaces by \(E_+,E_-\). Empty banks are allowed.

For each selected column \(z_i\) with literal Rayleigh value \(d_i\), the norm of \((F-d_i)z_i\) equals its offdiagonal column norm in \(Z\). Expanding in the true eigenbasis, each wrong-group eigenvalue is separated from \(d_i\) by at least the threshold distance. Summing squares, the total leakage Frobenius norm for either bank is at most \(200m(m+1)\nu<\delta/10\). The projection of each bank to its true space is square invertible, with smallest singular value at least \(\sqrt{1-(\delta/10)^2}\). Consequently each approximate subspace is the graph of some \(T\) over its true space, with \(\|T\|\le\delta\). This is only an *unweighted* angle bound; simply splitting at these spaces would not prove multiplicative accuracy.

## 2. Simultaneous high-power and low-inverse correction: the relative block lemma

The actual corrected subspaces are
\[
 W_+=\operatorname{ran}(HU_+),\qquad W_-=\operatorname{ran}(H^{-1}U_-).
\]
They are exactly perpendicular: \((HU_+)^* (H^{-1}U_-)=U_+^*U_-=0\). Form exact orthonormal bases for these banks and their common perpendicular complement \(W_0\). For each full-rank bank use Gram Cholesky and multiplication; for a complement select independent columns of the exact complement projector, then Gram Cholesky. These operations, including rank profile via standard recursive field elimination and Cholesky, are \(O(m^{\omega'}\operatorname{polylog}m)\). A cubic implementation is also immediate. No assumption on their numerical conditioning is used in exact arithmetic.

Here is the quantitative reason for the corrections. Work in a true eigenbasis with \(H=\operatorname{diag}(L,R)\), where the selected true high block \(L\) dominates the remaining \(R\) spectrally (\(\|R\|\le\lambda_{\min}(L)\)). Before correction the graph is \([I;T]\); afterwards it is \([I;B]\), \(B=RTL^{-1}\), with \(\|B\|\le\|T\|\). Its exact perpendicular is \([-B^*;I]\). In these raw full-rank graph coordinates the off-diagonal \(H\)-form is \(-LB^*+B^*R\), and the diagonal forms are \(L+B^*RB\succeq L\) and \(R+BLB^*\succeq R\). Normalize the cross form on its left by \(L^{-1/2}\) and right by \(R^{-1/2}\). The two terms become \(-L^{-1/2}T^* R^{1/2}\) and \(L^{-3/2}T^* R^{3/2}\), of norms at most \(\|T\|\) each. Thus the cross form evaluated on any actual vectors \(x\) in the corrected high space and \(y\) in its complement satisfies
\[
   |x^*Hy|\le 2\delta (x^*Hx)^{1/2}(y^*Hy)^{1/2}.     \tag{3}
\]
This raw-coordinate statement is invariant under any subsequent changes to orthonormal bases. Furthermore \(BLB^*=RTL^{-1}T^*R\preceq\delta^2 R\); the complement metric is \(I+BB^*\succeq I\), so its largest Rayleigh quotient is at most \((1+\delta^2)\|R\|\le(1+\delta^2)b\).

For a true low block \(L\) below \(R\) (\(\|L\|\le\lambda_{\min}(R)\)), corrected graph \(B=R^{-1}TL\) again has norm at most \(\delta\). The same cross form, normalized by \(L^{-1/2}\) and \(R^{-1/2}\), has terms \(-L^{3/2}T^*R^{-3/2}\) and \(L^{1/2}T^*R^{-1/2}\). Both norms are at most \(\delta\), proving (3) for the corrected low space and its complement. The complement form is at least \(R\) and its metric \(I+BB^*\preceq(1+\delta^2)I\); its smallest Rayleigh quotient is at least \(\lambda_{\min}(R)/(1+\delta^2)\ge a/(1+\delta^2)\). The respective empty-bank case gives each complement bound directly on the entire original space.

In particular the common middle \(W_0\) has all Rayleigh quotients in \([\mu/(64m),64m\mu]\). It is genuinely polynomially conditioned, even when \(H\) is not. All three pairwise cross terms in the actual orthogonal decomposition are controlled by (3). For \(x=x_++x_0+x_-\), put \(s_i=x_i^*Hx_i\ge0\). The total cross error is at most \(4\delta\sum_{i<j}\sqrt{s_i s_j}\le4\delta\sum_i s_i\), by the three scalar square differences. Thus with \(V\) the actual orthonormal split basis,
\[
 (1-8\delta)\,\operatorname{blockdiag}(V^*HV)
 \preceq V^*HV\preceq
 (1+8\delta)\,\operatorname{blockdiag}(V^*HV).           \tag{4}
\]
The relaxed constants allow uniform ledger. No relative error bound was inferred merely from an ordinary eigenvector angle; the simultaneous corrections and actual form (3) are essential.

## 3. Finish the middle and recurse

For the middle block, divide by \(64m\mu\) and use either bounded additive eigensolver plus exact Cholesky orthogonalization or the classical Jacobi described above. Require offdiagonal Frobenius norm in the unscaled block at most \(\delta\mu/(64m)\). Since every literal Rayleigh diagonal is at least \(\mu/(64m)\), the middle's actual rotated block lies between \(1-\delta\) and \(1+\delta\) times its literal diagonal in Loewner order. The normalized tolerance is inverse polynomial in \(m\) times \(\delta\), independent of original condition number. High and low compressed blocks recurse; their dimensions are individually at most \(\lfloor m/2\rfloor\), and their sum at most \(m\).

At each step retain actual compressed subblocks of the original form, not estimated eigenvalues. Rotate only within the blocks, and keep the exact product of orthogonal transformations. Local (4), middle finishing, and orthogonal congruence imply multiplicative global bounds by induction, with at most \(1+\lceil\log_2 n\rceil\) levels. The products \((1\pm8\delta)^{1+\lceil\log_2 n\rceil}\) (or the more conservative \((1\pm8\delta)^{2+2\lceil\log_2 n\rceil}\)) and their reciprocals lie within \(1\pm\epsilon\) with the chosen \(\delta\). A scalar or a null block needs no approximate arithmetic. The constructed diagonal is exactly the diagonal of the full actual transformed matrix because block rotations do not mix the ignored cross blocks. Eigenvalue minmax yields the stated multiplicative eigenvalue guarantees. Each real or complex exact rank, inverse, Gram factor, multiplication and additive eigensolver uses near-MM arithmetic, and each balanced level's total \(m^{\omega'}\) is at most \(n^{\omega'}2^{-(\omega'-1)\ell}\), where \(\ell\) is the high/low recursion depth. Thus the total near-MM arithmetic bound follows. Classical costs likewise sum geometrically.

One immediate consequence is deterministic condition-independent selection of a rank-\(k\) orthogonal projection with simultaneously nearly optimal *all* Schatten residual norms of the positive semidefinite compression. If \(P\) selects the \(k\) largest actual output diagonals and \(P_*\) selects true top eigenvectors of \(A\), the theorem and PSD eigenvalue monotonicity on compressions give for every \(0<p\le\infty\)
\[
 \|(I-P)A(I-P)\|_p
 \le (1-\epsilon)^{-1}\|(I-P)QDQ^*(I-P)\|_p
 \le \frac{1+\epsilon}{1-\epsilon}
       \|(I-P_*)A(I-P_*)\|_p .
\]
This handles tiny nonzero tails with no scale dependence in the arithmetic count (and exact zero tails). It also applies on the feature-coordinate covariance of selected-column PSD-dominated approximations, eliminating a condition-dependent final rank truncation. This does not claim that individual eigenvectors of nearly repeated eigenvalues can be accurately distinguished.

**Scope and reproduction.** The proof is exact-arithmetic, as is the accompanying rational physical fixture. In particular no claim that an arbitrary finite-width numerical representation can maintain the exact graph corrections, or that rational input intermediates have polynomial bit length, follows here. The exact fixtures test the scale and threshold inequalities, corrected actual banks, cross-form and middle metric inequalities, and their physical Loewner block pinching, including extreme spectral scales and complex rational inputs.
