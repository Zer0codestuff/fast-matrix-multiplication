# Gap-free polynomial conditioning of all random Krylov Ritz compressions of arbitrary unitaries

December 26, 2026. **Theorem (all unitary spectra, no eigenvalue separation or numerical spread promise, all dimensions on one start).** Let U be ANY deterministic n-square complex unitary, with s distinct spectral labels and multiplicities m_i. Draw a standard complex Gaussian b and form every exact orthogonal Krylov compression H_k, 1<=k<=s, using its actual rank when the Krylov space saturates. Then with probability one the compressed spectra in the reduced cyclic space are simple. For any T>0, fixed k<s,

    Pr{max_(lambda in spec H_k) c(lambda,H_k)>T}
       <= min(1, C s(k+s) sum_i sqrt(m_i) / T).                 (T1)

Here c(lambda,H) is the Euclidean single eigenvalue condition number, equal to spectral projector norm. For the SAME random start, with probability 1-delta every H_k admits an actual eigenvector diagonalizer V_k with

    cond(V_k) <= C s^4 (sum_i sqrt(m_i))/delta <= C n^5/delta.   (T2)

Thus arbitrary unitary inputs, even with arbitrarily tiny distinct spectral gaps and arbitrary eigenvalue multiplicities, satisfy the polynomial conditioning part of [Simons workshop 2602.05394v3, Problem3.5](https://arxiv.org/pdf/2602.05394v3) on the *entire* unitary class, not just its canonical cyclic shift. Since affine shifts and nonzero scalar multiples leave Krylov subspaces unchanged, this also holds for ANY normal matrix whose spectrum lies on a circle (of arbitrary radius/center); collinear normal spectra are trivially Hermitian after shift/scale and condition one. The proof removes dependence on inverse eigenvalue gaps and needs no geometric cap. No assertion for unrestricted normal spectra off a circle, general nonnormal inputs, unconditional quadratic epsilon-pseudospectral expected-area exponent, numerical runtime, or ordinary MM. This is an exact-arithmetic probability theorem.

**Prior gate:** Workshop 2602.05394v3 pp.22–24 explicitly asks for polynomial eigenbasis conditioning or a near-quadratic expected pseudospectral area, motivating random start with the circulant shift. The Aug2026 [A diagonalizable obstruction for random two-step Ritz compressions, August 3, 2026](https://yangpliu.github.io/repo/two-step-ritz-obstruction/paper.pdf) (workshop attributes it to Richard Peng; the paper identifies Peng as the prompt author) disproves the unrestricted nonnormal statement by exponentially conditioned inputs, not the normal/unitary case. [Chen–Urschel 2411.19165](https://arxiv.org/pdf/2411.19165) shows numerical-range results but explicitly avoids Ritz values of the cyclic illustration. [Shah 2501.01418](https://arxiv.org/abs/2501.01418) studies Haar random subspace compressions. The classical rank-one-defect spectral projector formula is credited to the OPUC/model theory including [ECP2023 10.1214/22-ECP507](https://projecteuclid.org/journals/electronic-communications-in-probability/volume-28/issue-none/Explicit-formulas-concerning-eigenvectors-of-weakly-non-unitary-matrices/10.1214/22-ECP507.pdf). Koebe one-quarter theorem and unbranched covering of a simply connected disk by inverse rational branches are classical complex analysis; no novelty claimed for either. Current Dec26 searches of arXiv/GitHub/2025–26 on random Krylov conditioning, unitary/cyclic, random orthogonal polynomials with fixed atoms, Koebe/rational eigenvalue derivatives did not expose a gap-free all-unitary solution. The new mechanism is an *exact* link between the actual eigenvalue projector norm and summed logarithmic-weight derivatives normalized by the closest input eigenvalue distance, followed by the omitted-value Koebe bound on a one-weight rational inverse branch. It removes the radial-defect barrier that a root-curve LENGTH argument alone leaves.

## 1. Physical spectral projector and exact normalized derivative identity

Expand b along each distinct eigenspace; almost surely the components are nonzero and their squared Euclidean norms x_i are independent Gamma(m_i,1). The reduced cyclic space is unitary diagonal on s distinct labels zeta_i, |zeta_i|=1, and its actual k-space for k<s is degree<k polynomial evaluations in weighted inner product

    <q,p>_x = (1/s) sum_i x_i overline(q(zeta_i)) p(zeta_i).

Its characteristic polynomial p is monic degree k orthogonal to lower degrees; its roots are interior to the disk (boundary equality would give an eigenvector of U supported on one label, impossible for degree<k<s). The size-k Gram is positive for all positive weights, still positive after deleting any one weight since s-1>=k. Simplicity almost surely follows by discriminant: a weight vector supported on exactly k labels has invertible Gram and monic p equal to product of the k distinct linear factors; continuity gives a strictly positive vector with nonzero discriminant. Coefficients rational in weights, so the exceptional set is algebraic measure-zero. One finite union covers all k. For k=s the full reduced U is unitary.

At any simple root lambda, put gamma=1-|lambda|², h=||p||²_x, v(z)=p(z)/(z-lambda) representing the right eigenvector. The left eigenfunctional is evaluation at lambda with norm sqrt(K(lambda,lambda)), where K is degree<k reproducing kernel. Exact Pythagoras of (z-lambda)v=p orthogonal to the degree<k space gives h=gamma ||v||²_x. The Christoffel–Darboux kernel identity from the two complementary bases (p vs its reversal p^* against z-times-lower-degree polynomials) yields K(lambda,lambda)=|p^*(lambda)|²/(gamma h). Therefore

    c_lambda=||v||_x sqrt(K(lambda,lambda))/|p'(lambda)|
            = |p^*(lambda)|/(gamma |p'(lambda)|).

Differentiating the actual finite Gram equations for p with respect to x_i gives partial_i p(z)=-p(zeta_i) K(z,zeta_i)/s. Using implicit differentiation, the CD identity at (lambda,zeta_i), and |p^*(zeta_i)|=|p(zeta_i)|, we obtain the EXACT equality

    |partial_i lambda| = gamma c_lambda |p(zeta_i)|²/(s h |zeta_i-lambda|)
                       = c_lambda |zeta_i-lambda| |v(zeta_i)|²/(s ||v||²_x).

The second expression reveals the crucial *common positive right-eigenvector distribution*. Define pi_i = x_i |v(zeta_i)|²/(s ||v||²_x), a probability vector, and let d(lambda)=min_i|zeta_i-lambda|>0. Then

    sum_i x_i |partial_i lambda|
       = c_lambda sum_i pi_i |zeta_i-lambda|
       >= c_lambda d(lambda).                                (1)

No numerical lower bound on d(lambda), gamma or any spectral separation is needed. The weight derivatives are derivatives of actual simple Ritz eigenvalues; although the physical basis changes with weights, the characteristic-polynomial identities already include the entire change.

## 2. A finite forbidden parameter set for every moving root, simultaneously

Fix i and all weights except x_i=t. In the inner product excluding label i, let p_0 be the monic degree-k orthogonal polynomial and K_0 the reproducing kernel of degrees below k. The omitted-label Gram is positive because s−1>=k. The one-weight Gram update gives q(z)=p_0(zeta_i) K_0(z,zeta_i)/s and alpha=K_0(zeta_i,zeta_i)/s>0. Indeed the correction enforces orthogonality under the new point mass: evaluating the modified polynomial at zeta_i gives p_t(zeta_i)=p_0(zeta_i)/(1+alpha t), and the reproducing property cancels exactly the added point functional. Thus

    p_t(z)=p_0(z)-t q(z)/(1+alpha t),      alpha>0,

with p_0 monic degree k and q of degree <=k-1. All coefficients are fixed conditional on the other weights; no dependence on t is hidden. Remove common polynomial factors of p_0 and q (their zeros are FIXED roots, derivative zero). If q=0 all roots are fixed and define the forbidden set empty. Otherwise every moving root z satisfies the rational map

    t=R(z)=p_0(z)/(q(z)-alpha p_0(z)),                           (2)

after the common-factor cancellation. The map is nonconstant because deg(q)<deg(p_0) before cancellation and q nonzero. Its degree at most k. A moving simple root at positive t is locally a branch of the inverse of R. The rational map on the Riemann sphere has at most 2k-2 critical points counting multiplicity (Riemann–Hurwitz, or the derivative numerator plus pole/infinity multiplicities). Include in the forbidden parameter set B_i every finite critical VALUE of R, every finite R(zeta_j) for j=1,...,s, and R(infinity) if finite. Thus

    |B_i| <= 2k+s+1,

all points depend ONLY on the other weights. We deliberately include images of ALL spectral labels, not just a nearest one selected after observing t. Poles and images at infinity need not be included because the parameter disk is finite. Critical values or images coinciding simply reduce the count. If B_i is empty take distance infinity; no nonconstant finite holomorphic inverse branch defined throughout C could omit the finite support points, hence any actual moving-root case has a finite forbidden point (also clear by degree and at least two distinct labels when k<s). No enumeration/knowledge of these points by an actual numerical algorithm is asserted.

For t not in B_i let Delta_i(t)=dist(t,B_i)>0. Consider the complex open disk of radius Delta_i(t)/2 about t. It avoids every critical value, so rational inverse branches over it are holomorphic single-valued as a proper unbranched covering over a simply connected disk. One can equivalently continue the implicit simple inverse around paths with no branch value, using the elementary monodromy theorem. The branch through any moving simple root lambda is UNIVALENT because R(lambda(u))=u. It takes finite values (disk avoids R(infinity)) and omits EVERY zeta_j (disk avoids its R-image). If a moving root would coincide with a fixed one at another parameter inside the disk, that does not alter this inverse branch: the rational map already removed fixed factors. Generic real t roots are simple; exceptional parameters have density zero as above. This analytic extension need not correspond to positive weights for complex u; it is only a single-valued inverse branch of (2), and we do NOT assume complex-weight compressions remain contractive.

Apply the classical Koebe one-quarter theorem to the normalized map of this parameter disk into the finite plane: its image contains the Euclidean disk centered lambda of radius (Delta_i/2)|lambda'(t)|/4. Since every zeta_j is omitted,

    |partial_i lambda| <= 8 d(lambda)/Delta_i(t).               (3)

For a fixed root in the i-family derivative is zero and satisfies (3) as well. This is a relative omitted-point derivative estimate, not a bound on the whole path length near the unit boundary. It works uniformly even when d(lambda) tends to zero faster than any polynomial. Crucially the same forbidden set controls ALL k roots for this i, without a union over moving root branches or discriminant surfaces in the full high-dimensional weight space.

## 3. Cancellation of the nearest spectral distance, and gap-free tail

On the full-probability simple-root and off-forbidden-parameter event, combine (1),(3) for the actual same root at the actual weight vector; the positive factor d(lambda) cancels:

    max_(lambda in spec H_k) c_lambda <= 8 sum_i x_i / Delta_i(x_i).    (4)

Use any conventions Delta_i=infinity for constant family. This involves no radial gap, geometric cap, eigenvalue separation, monomial coordinate norm, or logarithm of input exponent spread. The dependence among forbidden sets is irrelevant: each B_i is fixed upon conditioning on all OTHER weights.

For t=x_i independently Gamma(m_i,1), log t has density t f_(m_i)(t), bounded by C sqrt(m_i) since its maximum m_i^m_i exp(−m_i)/(m_i−1)! obeys this bound by Stirling's formula. For each fixed finite complex forbidden point w and u>=2, the event t/|t-w|>u implies |t-Re(w)|<t/u. If a=Re(w)<=0 the event is empty; else t lies in

    (a/(1+1/u), a/(1-1/u)).

Its logarithmic length is log((u+1)/(u-1))<=4/u. Thus conditional probability <=C sqrt(m_i)/u, uniformly over w of ANY magnitude or closeness to the real axis. Union over the O(k+s) forbidden points of this fixed set yields

    Pr{x_i/Delta_i(x_i)>u | other weights} <= C (k+s) sqrt(m_i)/u.

This also covers singleton sets, R-images arbitrarily near zero, and near-degenerate labels; no precision or separation enters. Integrate conditioning without changing the RHS. If the left side of (4) exceeds T, some i has x_i/Delta_i>T/(8s). For T>=16s use the bound with u=T/(8s) and union across i. For smaller T the stated RHS enlarged to trivial one holds. This proves (T1) WITHOUT a separate factor k from the number of roots. Root branches are uniformly controlled.

For simultaneous diagonalizer condition, let V_k have unit right eigenvectors as columns; cond(V_k)<=k max c_lambda: the columns have norm one and the rows of V_k^(-1) have norm c_lambda, so the two Frobenius norm bounds give the stated inequality. Union (T1) with T=R/k over k<s gives

    Pr{some k: cond(V_k)>R}
       <= C s (sum_i sqrt(m_i))/R *sum_(k<s) k(k+s)
       <= C s^4 (sum_i sqrt(m_i))/R.

Cauchy gives sum sqrt(m_i)<=sqrt(s n)<=n. At s=1 or full k=s the diagonalizer is unitary. This proves (T2) for the same random b. By ordinary Bauer–Fike resolvent bound, on the good event every epsilon-pseudospectrum has area <=pi k R² epsilon². No unconditional quadratic expected-area result claimed. The affine shift/scale circular extension follows because the first k Krylov spaces coincide under the invertible triangular polynomial change of basis, and H_k eigenvectors do not change under affine scalar transforms.

The exact checker verifies the exact rational inverse of the one-weight characteristic family including common roots, the relative normalized derivative identity on actual polynomial Ritz models, critical-value/pole count degree bounds and finite forbidden relative-interval geometry. Koebe and inverse-branch continuation are classical analytic theorems, not claimed numerically verified.
