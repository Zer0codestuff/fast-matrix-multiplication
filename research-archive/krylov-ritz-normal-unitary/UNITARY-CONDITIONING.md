# Random-start Krylov Ritz matrices of arbitrary unitaries are polynomially conditioned

26 December 2026, local proof, HOLD. Let U be any complex n-by-n unitary, with no spectral spacing or Vandermonde conditioning assumption. In its distinct eigenspaces let the random starting vector have squared projection weights w_j=c_j X_j, where c_j>0 are arbitrary fixed scales and X_j independent gamma(m_j,1) variables of positive integer shape m_j, summing to n. In particular an ordinary standard circular complex Gaussian start has c_j=1 and m_j the eigenvalue multiplicity. For every permitted Krylov dimension k up to the number m of distinct eigenvalues, let H_k=Q_k^* U Q_k with any orthonormal basis of the actual Krylov space. For every 0<eta<1, simultaneously all H_k have simple spectrum and admit unit-column eigenvector matrices with

    kappa_2(V_k) <= C n^5/eta^2

with probability at least 1-eta, for an absolute constant C. They are almost surely diagonalizable. The estimate is uniform over the nodes, including arbitrarily small separations, and over all scales c_j. For k=m the actual restriction is unitary and its condition number one. The same proof covers normal matrices whose spectrum lies on any circle, by affine normalization (and Hermitian matrices on a line are always normal under orthogonal compression). No claim for arbitrary normal spectra in the plane, arbitrary nonnormal A, real-Gaussian conjugate-paired weights, finite-rounded Arnoldi, or MM exponent/hardware.

This strengthens the well-spaced-unitary local candidate, and answers the entire unitary special case of Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3, Problem 3.5 lines551–568, including the explicitly named circulant shift. Their August20 update records Peng's negative result for arbitrary diagonalizable matrices with exponentially large input eigenbasis condition and leaves the normal-matrix case open. We do not assert the entire arbitrary-normal case. Direct primary: https://arxiv.org/html/2602.05394v3 and https://yangpliu.github.io/repo/two-step-ritz-obstruction/paper.pdf. Classical orthogonal-polynomial-on-the-unit-circle Christoffel–Darboux identity and Koebe's one-quarter theorem are credited. Novel core is an exact **eigenprojector norm = sum of weighted scalar root sensitivities divided by node distances** identity and a univariate holomorphic omission bound, not a new random-matrix density theorem.

## 1. Actual Ritz polynomials and exact projector sensitivity

Let the distinct unit-circle nodes be zeta_1,...,zeta_m. On polynomials of degree <m put

    <f,g> = sum_j w_j conj(f(zeta_j)) g(zeta_j).

All weights are strictly positive almost surely. The map f -> f(U)b is an actual isometry to the Krylov coordinates (for the chosen starting vector). Thus H_k represents multiplication by z followed by orthogonal projection onto polynomials of degree <k. For k<m let p(z) be the monic degree-k orthogonal polynomial, orthogonal to every lower degree. Its norm squared h is positive. H_k in the monomial basis is the companion of p, since each column shifts degree except the last, where one subtracts p. A basis-free eigenvalue of H_k is a root lambda of p; then q=p/(z-lambda) has degree k-1 and

    <q,p> = sum_j w_j |q(zeta_j)|^2 (zeta_j-lambda) = 0.
    
Consequently lambda is a convex combination of the unit nodes, with coefficients proportional to w_j |q(zeta_j)|^2. There are at least m-(k-1)>=2 positive coefficients since a degree-(k-1) polynomial cannot vanish on more than k-1 distinct nodes. Hence |lambda|<1. This applies to every positive weight choice, even at a repeated root. In particular p(zeta_j) never vanishes, for any j. Taking the squared modulus moment in that same mean relation gives

    h=(1-|lambda|^2) ||q||^2.                                        (1)

Let p^*(z)=z^k conj(p(1/conj(z))) denote the reversed-conjugate polynomial. With K(z,v) the reproducing kernel for degree <=k-1, the exact unit-circle Christoffel-Darboux identity is

    h (1-z conj(v)) K(z,v)
       = p^*(z) conj(p^*(v)) - p(z) conj(p(v)).                      (2)

For completeness, the degree <=k polynomial space decomposes orthogonally as degree <=k-1 plus the span of p; alternatively as z times degree <=k-1 plus span of p^*. Multiplication by z is isometric on the unit-circle support. Reversal gives <z^j,p^*>=0 for 1<=j<=k and norm sqrt(h). Subtract the two reproducing kernels of these decompositions. This proves (2). Since all roots of p are strictly inside the disk, p^*(lambda)!=0 and p^*(zeta_j) has modulus |p(zeta_j)|.

At any simple root lambda, q is the actual right eigenfunction: H_k q=lambda q because p projects to zero. Evaluation f->f(lambda) is the left eigenfunctional because projected z f differs from z f by a multiple of p. Its Riesz norm is sqrt(K(lambda,lambda)); its evaluation on q is p'(lambda). Therefore the spectral projector P_lambda for this root has Euclidean operator norm

    ||P_lambda|| = ||q|| sqrt(K(lambda,lambda))/|p'(lambda)|
                 = |p^*(lambda)|/((1-|lambda|^2)|p'(lambda)|),      (3)

using (1)–(2). In an orthonormal Krylov frame this is exactly the matrix projector norm, not a monomial-coordinate estimate.

Differentiating the monic orthogonality equations with respect to a single real weight gives (using reproduction, since the derivative polynomial has degree <k)

    partial p(z)/partial w_j = -p(zeta_j) K(z,zeta_j).

Every coefficient is differentiable throughout the strictly positive orthant (Gram determinant nonzero). Implicit differentiation at a simple root and (2) imply

    |partial lambda/partial w_j| / |zeta_j-lambda|
      = |p^*(lambda)| |q(zeta_j)|^2/(h |p'(lambda)|).

Sum over j with weights w_j, and use (1),(3). We obtain the exact key identity

    ||P_lambda|| = sum_j w_j |partial lambda/partial w_j| / |zeta_j-lambda|
                 = sum_j X_j |partial lambda/partial X_j| / |zeta_j-lambda|. (4)

No small separation, minimum weight, or interpolation condition factor occurs. The products in (4) are magnitudes; there is no cancellation in this identity. The second equality uses the fixed positive scales c_j and w_j=c_j X_j.

## 2. One varied weight: simple roots, holomorphic inverse branches, and an omitted node

Fix k<m and a weight index j. Fix all other weights at any positive values. Vary x=X_j; let w_j=c_j x. Every Gram entry and every RHS entry in the monic coefficient linear system is affine in x, with a common rank-one update in its k rows. By Cramer's rule p(z;x)=N(z,x)/D(x), where

    N(z,x)=N_0(z)+x N_1(z),   D(x)=D_0+x D_1,

each N_i has degree <=k in z and D is the Gram determinant up to a fixed normalization. To see affinity of the whole evaluation numerator directly, use the augmented determinant consisting of the k Gram rows with appended moment column (degree k monomial), followed by the fixed evaluation row. The x-update to the first k rows is rank one including the appended column. All coefficients may be complex. For x>0, D(x)>0.

There is **no common finite zero of N_0,N_1**. Otherwise that zero is a root of p for every x>0, and so is strictly inside the unit disk by §1. At such a root the coefficient derivative in x would vanish. But the exact differentiation identity in §1 holds even at a repeated root (only implicit differentiation of the root required simplicity), and (2) yields

    partial p(lambda;x)/partial x
      = -c_j p(zeta_j;x) K(lambda,zeta_j) != 0,

because p(zeta_j), p^*(lambda), p^*(zeta_j) and 1-lambda conj(zeta_j) are all nonzero. Contradiction. Thus the rational function Phi(z)=-N_0(z)/N_1(z) is nonconstant (a constant ratio would make p's roots independent of x) and has degree at most k; N_1 is not identically zero by the same derivative argument. Every finite root at finite x satisfies N_1(z)!=0 and Phi(z)=x. This is an actual algebraic fiber, not a formal independent-coefficient model.

Also, **the branch root never equals zeta_j** at any finite x for which D(x)!=0, including complex x. Fix any positive x0 and use v=c_j(x-x0). The exact rank-one weight update identity is

    p_new(z)=p_old(z)-v p_old(zeta_j) K_old(z,zeta_j)/
                              (1+v K_old(zeta_j,zeta_j)).          (5)

For real x>0 verify this by testing every lower polynomial in the altered inner product: the correction to old orthogonality is exactly reproduced by the kernel. The denominator is nonzero there by positive definiteness and the determinant lemma. The expression is monic and the identity extends rationally to complex x. In fact D(x)=D(x0)(1+v K_old(zeta_j,zeta_j)) by the rank-one determinant lemma. Substituting zeta_j in (5) leaves p_old(zeta_j)/(1+v K_old(zeta_j,zeta_j)), with nonzero numerator. It omits the chosen node without any claim about other nodes at complex x.

Define a finite exceptional set E_{kj}, depending **only** on the fixed other weights: all finite critical values of Phi plus the possible zero of D. The derivative numerator of Phi has degree <=2k-1, and Phi is nonconstant, so there are at most 2k+2 exceptional values (include the possible value at infinity of the domain if finite for safety; poles of Phi have value infinity, not finite). At a positive x outside this set all roots are simple. For any root at x and any open disk |t-x|<delta disjoint from E_{kj}, the monic polynomial p(z;t) has no repeated roots, no coefficient pole and degree k throughout. Each root continues to a holomorphic function lambda(t) on this disk: locally implicit function, proper finite covering on the disk, then simply connected monodromy. Properness on every compact subdisk follows from the monic coefficient bounds there (standard Cauchy root bound). One can equivalently use rational-map inverse branches of Phi. The branch is injective because Phi(lambda(t))=t with N_1(lambda(t))!=0. It omits zeta_j by the literal identity (5).

Apply the classical Koebe one-quarter theorem to the branch restricted to this disk. Its image contains the open disk about lambda(x) of radius delta |lambda'(x)|/4. Since zeta_j is omitted,

    |partial lambda/partial X_j| <= 4 |zeta_j-lambda|/delta.       (6)

No constraint on the complex branch's image inside the unit disk is needed. In particular there is no hidden dependence on radial margin or on the distance between original nodes. The derivative in (6) equals the real weight derivative used in (4) by analytic continuation.

## 3. Uniform probability ledger

The independent X_j have densities bounded by one: Exp(1) has this bound, and gamma of integer shape is a sum of that many independent exponentials, whose density is successive convolution with probability densities and cannot increase the sup norm. Conditioning on all X_i, i!=j, does not alter X_j's law. For every fixed k,j and other positive values, an interval on the positive real line within complex distance delta of one exceptional point has length <=2 delta. Thus

    Pr(dist(X_j,E_{kj}) <= delta | all other X_i) <= 2(2k+2) delta.

Integrate, then sum all m weights and k<m. There are fewer than n^2 pairs, k<=n; the total failure probability is <=8n^3 delta. This is a conditioned scalar estimate, not independence of the bad events or of the Ritz roots. Set delta=eta/(16n^3). The sum of X_j has mean sum m_j=n, so Markov gives sum_j X_j <=2n/eta with probability at least 1-eta/2. On the intersection, simultaneously every non-full Ritz polynomial has simple roots and (4),(6) imply

    ||P_lambda|| <= (4/delta) sum_j X_j <=128 n^4/eta^2.

For fixed k, take a unit right eigenvector per simple root as the columns of V_k. The norm of the corresponding dual row of V_k^{-1} is exactly ||P_lambda||. Frobenius bounds give ||V_k||_2<=sqrt(k), ||V_k^{-1}||_2<=sqrt(k) max_lambda ||P_lambda||, hence kappa_2(V_k)<=128 n^5/eta^2. At k=m the actual span of spectral projections of b is invariant under U and U^*; dimension m and all nodes distinct, so the actual restriction is normal with condition one. If m=1, this is the only admissible dimension. Supplied k beyond the exact Krylov dimension just yields the same invariant span. This proves the theorem. Almost-sure simplicity for all dimensions also follows by taking eta->0. The result is about condition, not a uniform eigenvalue spacing: the input unitary itself may have arbitrarily small distinct eigenvalue gaps.

The fixed scales c_j are entirely unrestricted. In particular replacing b by d(U)^{-1}b for any FIXED polynomial d nonzero at each node gives c_j=|d(zeta_j)|^{-2}. For a rational Krylov subspace spanned by k rational functions with that common denominator and numerators forming a basis of polynomials of degree <k, this is precisely the ordinary polynomial Krylov space of the reweighted start. Thus each such prespecified rational Krylov profile has the same dimension-specific bound; a fixed list with one such denominator per dimension fits the same union estimate. No data-adaptive poles selected after seeing weights are covered.

## 4. Scope and prior

Amsel et al. 2602.05394v3 explicitly distinguish the arbitrary normal or polynomially conditioned-input question from Peng's 2026 ill-conditioned counterexample. This proof handles the entire circle-supported normal class, independently of spectral clustering, and confirms their named circulant case without any Vandermonde hypothesis. Unit circle CD and Koebe are classical; no assertion that either ingredient is new. Random-coefficient or random-Verblunsky orthogonal polynomial ensembles and Haar subspace compression are different experiments. We do not assume independent Ritz matrix entries; all randomness is the shared actual initial spectral projection weights.

The proof is exact arithmetic and probabilistic conditioning, not a uniform finite precision construction of the Krylov frame. It does not assert polynomial Ritz eigenvalue gaps (already impossible at full dimension), a full arbitrary normal-input theorem, a new matrix multiplication exponent or hardware speed. A meaningful next central target is to extend this to arbitrary normal spectra or prove a counterexample; the unit-circle CD is the substantive restriction. Hold for independent adversarial audits and importance review.
