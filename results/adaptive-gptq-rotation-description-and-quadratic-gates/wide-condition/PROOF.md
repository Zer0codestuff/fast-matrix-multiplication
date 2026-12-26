# Arbitrary condition number gives the sharp quadratic adaptive-rotation gate obstruction

26 December 2026. A uniform-condition companion to the [adaptive GPTQ rotation description frontier](../fixed-condition/PROOF.md).

Let n be sufficiently large, kappa>=2 arbitrary (including kappa depending on n) and let 0<eps<=eps_0 for a sufficiently small ABSOLUTE constant eps_0. Use the same codebook/message model and exact high-rate basis gap Delta from the main theorem, now uniformly for all real SPD H in [I/kappa,I]. Then, with absolute constants,

    B*(n,eps;1/kappa) = Theta(n² log kappa + n log(1/eps)).         (T2)

Furthermore any rotation family represented by unrestricted real data-dependent coordinate Householder or Givens gates of total support K, as specified in the main theorem, that succeeds on every H for this fixed small absolute target must have

    K >= c n² log kappa / (log(2n)+log kappa).                    (G2)

In particular for kappa>=n^c0 with any fixed c0>0, the universal continuous gate complexity is EXACTLY Theta_(c0)(n²) up to constants, since a dense geometric mean orthogonal basis has O(n²) planar factors. This removes the logarithmic gap from the fixed-condition gate lower in the important growing-condition regime. No angle precision restriction, fixed learned topology, or decoder bias is assumed. The composition may contain prescribed input-independent fast orthogonal transforms as before. This is a sharp representation/apply lower in that elementary orthogonal-gate model, not an unconditional lower bound on all possible algorithmic runtimes. The information theorem measures rotation-description bits with a public catalogue, not the catalogue storage or the cost of computing the rotation.

The same proof shows a constant number of independent adversarial Hessians with the SAME two-point spectrum cannot share even an arbitrary dense orthogonal rotation whose average basis gap is <=eps_0, uniformly for large kappa, as detailed in Section 4. Separate optimal GMD rotations still exist.

## 0. Scope and prior

This strengthens the fixed-condition theorem above, preserving its proof and exact fixtures. Classical [Jiang-Hager-Li GMD (2005)](https://people.clas.ufl.edu/hager/files/gmd.pdf) and [Keung et al. arXiv:2610.18139v1](https://arxiv.org/abs/2610.18139) already give a zero basis-gap dense rotation. [Li arXiv:2611.01669v1](https://arxiv.org/html/2611.01669v1) concerns typical/worst Haar rate at spectral bounds, not input-dependent rotation description. The direct [Frerix-Bruna ICML2019, Approximating Orthogonal Matrices with Effective Givens Factorization, Theorem 1](https://proceedings.mlr.press/v97/frerix19a/frerix19a.pdf) uses a covering argument to show generic single Haar orthogonal matrices resist approximation in matrix norm by o(n²/log n) Givens. We credit that covering mechanism; here the task is fundamentally different, since the optimizing rotation can be ANY of many equal-pivot bases and need not approximate a supplied Haar basis. For polynomially growing kappa we get an exact quadratic lower on the weaker scalar high-rate objective. Fresh 2025-26 arXiv/GitHub searches for condition-dependent adaptive GPTQ rotation descriptions and lower bounds on learned fast rotations found no equal-scope theorem. This is not a new bound for Haar matrix approximation itself.

## 1. High-condition lower: retained high eigenspace gives a large deviation at every early pivot

Choose Lambda diagonal with r=floor(n/2) entries a=1/kappa and n-r entries 1, and Haar V. The geometric mean gamma=a^(r/n)<=kappa^(-1/3) for sufficiently large n. If Delta(V^T Lambda V)<=eps_0 then

    sum_j pi_j <= n gamma 2^(2eps_0).

Choose eps_0<=1/2 and a fixed C0>=64. At most n/32 pivots can exceed C0 gamma by Markov's deterministic counting inequality. Consequently at least floor(n/8) of the first floor(n/4) pivots must be <=C0 gamma. As in Section 2 of the main proof, condition on any preceding orthonormal columns. The Schur complement S on the remaining m dimensions has at least n/5 EXACT eigenvalues 1 and at least n/5 EXACT eigenvalues a. This statement remains true at arbitrarily small a>0, since it is an exact intersection of eigen-subspaces for the compressed inverse.

For the next uniform sphere vector, its Rayleigh quotient on S is at least the squared mass H0 in the retained unit-eigenvalue space. If that space has dimension h>=n/5 then H0 has Beta(h/2,(m-h)/2) law by independent Gaussian sums of squares. Both parameters are >=n/10 (the other retained eigenspace has dimension at least n/5) and <=n. For z<=1/2 its lower tail obeys

    Pr(H0<=z) = integral_0^z t^(alpha-1)(1-t)^(beta-1)dt / B(alpha,beta)
               <= exp(C n) z^alpha.

Indeed beta>=1 so the numerator <=z^alpha/alpha; the normalizing beta integral is at least exp(-C n) by restricting it to [1/4,1/2], since alpha,beta<=n. This uses no density comparison dependent on a. Put z=C0 gamma. If kappa is above an absolute sufficiently large constant, z<=1/2 and log z<=log C0-(log kappa)/3. Therefore, uniformly in every preceding column basis,

    Pr(next pivot <= C0 gamma | preceding basis)
        <= exp(-c n log kappa).

Take any fixed set of floor(n/8) early indices, multiply these conditional bounds by the tower rule, then union over at most 2^n sets. This proves

    Pr(Delta(V^T Lambda V)<=eps_0) <= exp(-c n² log kappa)         (1)

for all sufficiently large n and kappa above an absolute constant. It holds a fortiori for every eps<=eps_0. Haar invariance and a codebook union, conditional on any public independent seeds, yield B>=c n² log kappa.

For bounded kappa in [2,kappa_0], the hard subset of condition two is available, so the main theorem's collective-gradient Haar concentration gives c n²>=c' n² log kappa with adjusted ABSOLUTE constant. The same hard condition-two subset gives the lower n log(1/eps) term via the main tiny-tolerance argument, independently of growing kappa. Combining the two lower bounds (their sum is at most twice their maximum) proves the lower half of (T2). No uniform convergence of Haar profiles for growing spectra is assumed or needed in this argument.

## 2. The Rayleigh-GM lemma with explicit condition dependence

The main proof's uniformly positive lower probability becomes quantitative uniformly in kappa. Inspect its Section 3: choose the bounded positive tilt weights w_i=lambda_i^(-s) in [1,kappa] to attain geometric mean gamma as weighted average. In fact one may equivalently use w_i=(1-t)+t/lambda_i for some t in [0,1] by AM/HM continuity. This second form gives the same bounds and is not required in the argument. Spherical tilted density ratio is at most kappa^(m/2). The chi-square cancellation conditions on m-2 independent variables in [1/2,2] and one in [1,2], of total probability >= exp(-C m) with absolute C. The last target lies in [0,4m] irrespective of kappa, since both selected extreme coefficients are at least the total positive mass divided by m. Restrict its square to an interval of length min(1,eta m/(2 kappa²)) to enforce relative Rayleigh error eta. This length is >=eta/kappa² for m>=2, eta<=1/4. The chi-square density on [0,4m+1] is bounded below by exp(-C m). Thus the Haar-sphere probability in (6) is at least

    exp(-C m) kappa^(-m/2-2) eta
       >= exp[-C' m log kappa] eta                            (2)

for kappa>=2, with ABSOLUTE constants. If S is scalar the event is certain. All successive Schur complements remain in [1/kappa,1] by inversion-compression, so (2) applies with the SAME original kappa regardless of the previous history.

As in the main proof, target each residual geometric mean and use eta=c sqrt(eps)/log(2n). Success at every stage makes every pivot log-relative to the initial GM at most C eta log(2n), and their log errors sum exactly zero. Hence the target gap <=eps/2 holds with conditional success throughout at least

    p >= exp[-C n² log kappa] eta^(n-1)
      >= exp[-C'(n² log kappa+n log(1/eps))].                   (3)

The constants in the log/error ledger are ABSOLUTE, since eta was relative to gamma_m, not an absolute error in gamma_m. The n log log n overhead is absorbed by n² log kappa.

The true spectral interval is convex. The collective pivot gradient estimate from the main proof gives Lipschitz constant <=C kappa²/sqrt(n) for the basis gap in Frobenius norm (the derivative of log F costs one factor kappa and the gradient of log GM costs at most kappa/sqrt(n)). This is an upper bound uniform in kappa, not an optimum Lipschitz constant. Cover all such input SPD matrices by a Frobenius net at radius c eps sqrt(n)/kappa² with size <=(C kappa²/eps)^(n(n+1)/2). Use independent Haar rotations, M=ceil((log net_size+2)/p) in a public catalogue. By (3) and union over the net some fixed catalogue succeeds for every net point; the Lipschitz bound extends to all matrices in the interval as in the main proof, with margin by starting at eps/4 if rational orthogonal approximations of the finite catalogue are desired. Thus log M is at most C(n² log kappa+n log(1/eps)); the logarithm of the net log-size has lower order uniformly in all parameters. This is the upper half of (T2). Neither this proof nor the main one assumes efficient catalogue search.

## 3. Exact quadratic representation regime

Take fixed small target eps<=eps_0/2; it suffices to realize eps_0/2 no matter how small the requested accuracy. Conjugation of A by R transfers the uniform Frobenius Lipschitz control of Delta with constant C kappa²/sqrt(n) as before. In the gate-net proof of the main theorem, use vector-net radius rho=min(1,c eps_0 sqrt(n)/(K kappa²)) per coordinate Householder. The output product Frobenius discrepancy <=4K rho therefore moves the gap by at most eps_0/2. For K<=n², the entire circuit family has net size

    exp[O(K(log(2n)+log kappa))],

including all possible continuous gate parameters and discrete support sets. Apply (1) at threshold eps_0 to every net element. If K<c n² log kappa/(log(2n)+log kappa), their union has probability tending to zero. This proves (G2) for large kappa. For bounded kappa in [2,kappa_0], use the main fixed-condition hard subset and its original gate-net bound, again adjusting constants. Givens gates are a fixed number of support-two Householders. Arbitrary dense GMD provides O(n²) such elementary gates by decomposing its orthogonal matrix, hence for kappa>=n^c0 the lower and upper have matching EXACT quadratic exponents and constant factors depending only on c0. This is not a statement about linearly represented nonorthogonal operations or other complexity models.

## 4. Constant-number common-rotation obstruction at growing condition

For q independent H_i=V_i^T Lambda V_i of the same high-condition two-point law, if their average high-rate basis gap after some common R is <=eps_0/4, then at least half the q matrices have gap <=eps_0/2, since all gaps are nonnegative. Cover O(n) by a Frobenius net at radius c eps_0 sqrt(n)/kappa² of size <=(C kappa²)^(n²); the same Lipschitz bound moves each gap by at most eps_0/2. Thus some single net element attains gap <=eps_0 on at least floor(q/2) of these matrices. For each fixed net element the events are independent across the Hessians and each probability is at most exp(-c n² log kappa) from (1). Union over choices of at least floor(q/2) successful Hessians (<=2^q) and all catalogue net elements. For a sufficiently large ABSOLUTE constant q the total probability tends to zero as n tends to infinity, uniformly in kappa above the same absolute threshold. Therefore with high probability NO common orthogonal rotation achieves that small average gap, even if it is dense and learned from the whole set. Separate optimal rotations still exist exactly by GMD. The main theorem provides a corresponding fixed-condition obstruction at any specified constant improvement below typical Haar. This is a worst-case mathematical multi-input obstruction, not a claim about actual transformer Hessians.


## 5. The same lower bounds on ordinary finite dyadic inputs

The lower bounds do not need continuously specified Haar matrices. For each kappa>=2 and 0<eps<=eps_0, restrict the adversarial inputs to symmetric ordinary dyadic matrices on a common absolute grid of L=O(log(2n)+log kappa+log(1/eps)) binary digits, with entries bounded by one and the SAME spectral condition cap. This already retains the lower half of (T2) and the representation lower (G2).

For kappa>=16, use a balanced two-point hard law with eigenvalues 2/kappa and 1/2 in the INTERIOR of [1/kappa,1]. After a common rescaling it is the earlier two-point law of condition kappa/4, whose log condition is comparable to log kappa. For 2<=kappa<16, and for the n log(1/eps) term at any kappa>=2, use the fixed interior two-point law {5/8,7/8}; the fixed-condition theorem applies by scaling, with small enough absolute eps_0. Round every distinct entry of each Haar-conjugated symmetric matrix once to the nearest common dyadic grid, retaining symmetry. The entrywise error is at most 2^-L and the total Frobenius error at most n 2^-L. Choose L so this is at most c min(1/kappa,eps/kappa²); the stated bit bound suffices. By the operator-norm bound, the rounded matrix stays inside [1/kappa,1]. The collective gradient estimate gives for EVERY orthogonal R

    |Delta(R^T H_rounded R)-Delta(R^T H R)| <= C kappa² n 2^-L/sqrt(n) <= eps

after choosing c sufficiently small. Thus a codebook/continuous gate representation that succeeds at eps on the rounded law would succeed at 2 eps on the original law, and the same lower proof with a smaller absolute eps_0 applies. The hard distribution may be defined by rounding the continuous ensemble; its support is now entirely finite and ordinary fixed-grid. This is not a reconstruction of any exact eigenvalue multiplicities after rounding: those are used only on the unrounded analytical comparison. The same uniform inequality transfers the constant-target common-rotation obstruction using a constant tolerance reserve and a common grid for all q independent matrices. These lower bounds do not claim a bit-time cost of constructing a rotation.

## 6. Reproduction

The companion checker retains the main proof's algebraic identities and adds actual two-point inverse Schur eigenvalue multiplicity controls at rational conditions up to 2^128, the eta/kappa² two-coordinate Rayleigh cancellation at arbitrary rational condition, and exact logarithmic-budget exponent checks. These are finite exact controls; the conditional beta tail and uniform-probability argument above prove the asymptotic bounds.
