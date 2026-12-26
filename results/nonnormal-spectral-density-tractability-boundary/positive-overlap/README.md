# Near-normal spectral density at the normal query rate: positive overlap measure and nearly linear nonnormality threshold

December 26, 2026. This strengthening supersedes the sufficient perturbation guard in the [moment-algorithm proof](../moment-algorithm/README.md), not the [lower bound](../lower-bound/README.md) or [conditioned-Jordan theorem](../conditioned-jordan/README.md). Let A be diagonalizable, ||A||<=1, eigenbasis condition <=K. The [moment algorithm](../moment-algorithm/README.md), with exactly the same two-sided matvec budget

    O(min{n,(epsilon^-1+1/(n epsilon^3)) log(2/delta)})

and same finite ordinary dyadic option (near-input bit work for fixed parameters without the optional exact-real reconstruction), recovers a genuine probability measure to W1 error epsilon if there exists an UNKNOWN normal N with

    ||A-N|| <= c min(epsilon/log(2/epsilon), epsilon/K).           (P++)

Hence sufficient commutator norm is c' min(epsilon²/log²(2/epsilon),epsilon²/K²). Constants universal, epsilon in (0,1/4), delta in (0,1/10]. K/N are not supplied. In the large-n regime n>=epsilon^-2 the query order is the normal O(epsilon^-1 log(2/delta)). No necessary threshold or arbitrary nonnormal-rate claim. The substantial improvement is a *positive joint overlap law for the actual noncommuting Hermitian pair*, rather than comparing high-degree moments to those of the unseen N. It removes all powers of degree from the spectral comparison. It uses existing classical conditioned spectral matching and operator continuity theorems without claiming their novelty.

**Prior and precise anchors.** [Musco–Musco–Shah–Urschel–West 2605.31430](https://arxiv.org/pdf/2605.31430), Thm1.1 and Algorithm1, normal mixed Chebyshev moments and final question about nearly normal subclasses; [2408.12385](https://arxiv.org/pdf/2408.12385), Thm32, multivariate W1 moment recovery; [Aleksandrov–Peller 1104.3553v1](https://arxiv.org/pdf/1104.3553v1), Cor11.6 or Cor11.7, bounded selfadjoint operator Lipschitz-modulus inequality; [Li CSD-94-855](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1994/Archive/CSD-94-855.pdf), Thm4.2 (Sun–Zhang generalized Hoffman–Wielandt); [Kachkovskiy–Safarov 1403.2021v3](https://arxiv.org/pdf/1403.2021), Thm1.1 and Remark1.3. All primary statements checked directly, December 26. The [conditioned-Jordan proof](../conditioned-jordan/README.md) §4 square-root bound is valid but weaker than classical Sun–Zhang for diagonalizable pairs. No novelty claim for spectral matching, the operator modulus itself, or trace-of-spectral-projector identities. The admitted near-normal algorithmic class, now up to this near-linear threshold, is the scope. Earlier 2016 non-Hermitian KPM papers are cited in the [conditioned-Jordan proof](../conditioned-jordan/README.md); they address a different Hermitization approximation, not this two-sided optimal normal-query regime.

## 1. Positive overlap law, without any commuting assumption

Scale A by 1/2 as in the [moment algorithm](../moment-algorithm/README.md) so H=(A+A*)/4,J=(A-A*)/(4i) are contractions. For any Hermitian contractions H,J independently diagonalize H=U diag(h_i) U*, J=V diag(j_s) V*. Define the positive probability law on the square

    nu(H,J)=(1/n) sum_(i,s) |u_i* v_s|² delta_(h_i,j_s).

Its mass and both marginals are exact by unitarity, also for repeated eigenvalues (projector form is basis independent). In particular all mixed Chebyshev moments are EXACTLY

    moment_(k,l)(nu) = tr[T_k(H) T_l(J)]/n.

These traces are real even though the product need not be Hermitian: expansion in the two spectral bases gives the identity directly. The actual Rademacher estimator of the [moment algorithm](../moment-algorithm/README.md) uses Re((T_k(H)g)* T_l(J)g)/n. It is unbiased for the actual overlap moment; the real part of its symmetric quadratic-form matrix has Frobenius norm <=sqrt n by the product contraction. Consequently the same <=2/(n s_t) normalized variance bound, bandwise sum, dyadic allocation and Markov argument now recover nu(H,J) WITHOUT any moment-comparison bias. Grid fitting, true positive measure recovery, confidence majority center, dyadic recurrence and exact row-sum errors of the [moment algorithm](../moment-algorithm/README.md) §§2-3 are literally applicable to nu: they need only real moment targets of a positive law on the square. No change of arithmetic, probes, or query budget. For a commuting pair the overlap law is precisely their simultaneous empirical law (choose common basis; degeneracy irrelevant). Thus with H_N,J_N the likewise scaled Hermitian parts of N, nu(H_N,J_N) is the eigenvalue measure of N/2 in real/imag coordinates.

## 2. Nearly linear transport stability of the overlap law

For any plane 1-Lipschitz real test f and fixed J the overlap identity gives

    integral f d nu(H,J) = (1/n) sum_s v_s* f(.,j_s)(H) v_s.

Each one-variable slice has Lipschitz seminorm <=1 on [-1,1]. Aleksandrov–Peller Cor11.7 with R=I, interval [-1,1], yields uniformly ||f(.,j_s)(H)-f(.,j_s)(H_N)|| <= C b log(2/b) for b=||A-N||<=1; extend the slices constantly beyond endpoints if needed, retaining their Lipschitz seminorm. Both H_N and J_N are contractions since ||N||<=2. The same bound on the scalar expectation follows after averaging n unit vectors, with no n factor. Next hold H_N fixed, use its eigenbasis and vary J to J_N: the identical argument for f(h_i,.) applies. Taking the Kantorovich–Rubinstein supremum gives

    W1(nu(H,J),mu_(N/2)) <= C b log(2/b).                        (1)

This comparison does not call either of the normal-part oracles or require knowing their eigenvectors. The value at b=0 is the continuous zero limit. Our bound may also be expressed as C b min(log(2/b),1+log n) using Cor11.4, but dimension-free (1) is the only version needed.

## 3. Classical conditioned spectral matching and final guard

For clarity here is a proof of the classical Sun–Zhang estimate (direct prior above). Write A=S Lambda S^-1 and B=T Mu T^-1. Let X=S^-1 T and Q be its unitary polar factor. Introduce the Hermitian dilation D=[[0,X],[X*,0]] and normal diagonal L=diag(Lambda,Mu). The upper-right block of sign(D) is Q, lower-left Q*. In an orthonormal eigenbasis of D, all eigenvalues have magnitude at least sigma_min(X), so the scalar sign divided differences across eigenvalue pairs are at most 1/sigma_min(X). Entrywise commutators and Frobenius invariance give ||[L,sign(D)]||_F <= ||[L,D]||_F/sigma_min(X), despite L not necessarily Hermitian. The top and bottom off-diagonal blocks of each commutator have equal Frobenius norm by equality of the complex differences' moduli after transposition. Therefore

    ||Lambda Q-Q Mu||_F <= ||Lambda X-X Mu||_F/sigma_min(X)
                         <= cond(S) cond(T) ||A-B||_F,

because Lambda X-X Mu=S^-1(A-B)T and sigma_min(X)^-1<=||S||||T^-1||. Since |Q_ij|² is doubly stochastic, the cost of this transport coupling yields W1<=W2<=cond(S)cond(T)||A-B||_F/sqrt(n); Birkhoff also gives a permutation matching. For B=N normal, W1(mu_A,mu_N)<=K b. This includes complex spectra and multiplicities with no gap assumption.

Recover nu to a sufficiently small constant times epsilon as in the [moment algorithm](../moment-algorithm/README.md), rescale by 2, and use (1) plus the classical variation bound. The condition (P++) with a sufficiently small absolute c ensures C b log(2/b)+K b<=epsilon/10 (for all epsilon in the range), so confidence/metric-majority and optional n-query reconstruction are unchanged. Manhattan W1 differs by at most sqrt2. Kachkovskiy–Safarov transfers the displayed sufficient commutator condition. No acquisition of N, and no spectral matching computation, is used. The exact checker verifies the actual noncommuting mixed-moment stochastic quadratic forms, positive measure, both arbitrary-slice identities, commuting degeneration, and the polar transport cost inequality on rational models. Classical analytic modulus is cited, not empirically tested.
