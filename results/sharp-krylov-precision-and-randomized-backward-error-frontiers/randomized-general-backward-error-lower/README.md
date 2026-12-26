# Randomization cannot remove the logarithmic dimension cost of general linear-system backward error

26 December 2026. **Independent exact-real information-complexity theorem resolving a named open question in current numerical linear algebra.** Consider any measurable randomized adaptive algorithm receiving a fixed nonzero b in R^n, and arbitrary queries of the form Av and A^T w to a nonsingular real A. Its output may be any vector, not necessarily a Krylov vector. Grant exact real arithmetic and even the entire unordered list of singular values. For all sufficiently large n and 0<ε≤1/128, any such algorithm guaranteeing success probability at least 2/3 for every A, with normwise backward error

    ||Ax-b|| / (||A||||x||+||b||) ≤ ε,

requires, in worst-case query budget (also worst-case expected query count),

    Ω(min{sqrt(n), ε^(-1) log(2+ε sqrt(n))}).                         (T)

The lower holds for a fixed unit b, ||A||=1, and condition exactly n²/(64ε). In particular when n^(-1/3)≤ε≤1/128, this is Ω(ε^(-1) log n), matching up to constants the O(ε^(-1) log n) randomized two-sided matvec upper of Dereziński–Nakatsukasa–Rebrova (DNR), arXiv:2604.16075v2 Theorem 21 and Corollary 25 in the arXiv HTML (Section 5), and Dereziński–Mahoney–Meyer–Musco (DMM), arXiv:2611.18545v1. That upper uses the stronger matrix-only backward error denominator, so its guarantee also applies to the present denominator. In particular NO randomized universal convergence rate independent of n exists in this matvec model, even at any fixed sufficiently small positive ε and with polynomial condition. This settles negatively the exact information-model interpretation of the named open direction in DNR §7. It is not a lower for full entry access, an actual finite-bit oracle, ordinary arithmetic time, or algorithms with shifted inverse queries. The ε much smaller than n^(-1/2) joint frontier is not closed.

**Fresh primary-art gate (Dec26):** DNR arXiv:2604.16075v2 §7 asks whether the near-universal rate can be independent of n; main upper O(log(n)/ε) matvecs uses randomized perturbation. DMM arXiv:2611.18545v1 Theorem 2.2/4.3 establishes deterministic general Ω(min{n,log(κ)/ε}), while §4.4 and Theorem 9.2 give randomized symmetric and PSD Ω(1/ε), Ω(1/sqrt ε) lower bounds, respectively, and match their respective dimension-free uppers. The general randomized logarithmic factor is not established by either. Credit existing deferred-rotation block-Krylov reductions, including Dereziński–Epperly–Meyer (DEM), arXiv:2602.04842 and COLT26 paper, for two-sided forward-error lower bounds, and Simchowitz–El Alaoui–Recht 2018 for randomized spectral oracle lower techniques. We give self-contained simulation in the different backward-error setting with a specified left-vector constraint. Current arXiv, GitHub OpenProblemsInNLA IE-12 (quadratic exact-real entry-access result, not a dimension-free matvec result), and 2025–26 searches found no equal-scope general randomized backward-error logarithmic lower. Negative searches alone are not proof of absence. The new key is a **one-hidden-small-singular-value construction with deterministic left spectral mass and independent Gaussian right innovations**, plus vector-valued Chebyshev extrapolation: one can neither recover the hidden right direction nor obtain a small finite-norm residual. We directly use strictly positive singular values, not a singular limit or transcript-continuity conjecture.

## 1. Hard distribution and exact adaptive two-sided simulation

Set a=64ε≤1/2 and σ=a/n². For an integer q≥1 which will be selected from (T), let M=q+1, and choose q+1 distinct positive squared nodes

    x_i=(1+a²)/2 + [(1−a²)/2] cos(iπ/q),    i=0,...,q.
    λ_i=sqrt(x_i).

Let diagonal Λ have one singular value σ and M blocks with singular values λ_i, partitioning n−1 into block sizes m_i differing by at most one. For q≤c sqrt(n) with a small absolute c, all m_i≥n/(2M)≥2. Define a unit spectral vector c with c_* =1/sqrt(2) at the small singular value, and exactly ONE designated coordinate of each positive block equal to 1/sqrt(2M), all others zero. (The notation c for this vector is distinct from absolute constants below.) Let b be any fixed unit physical vector, for example e_1. Choose U uniformly among real orthogonal matrices subject to Uc=b, and V independently Haar orthogonal. Set A=U Λ V^T; ||A||=1, κ=1/σ and A invertible. Algorithm may be given Λ and the entire spectral vector c (but not U,V). No conditioning on an event involving the algorithm's output.

Fix algorithm's random seed, for now making it deterministic. We establish its actual transcript and output law through a lazy construction of U,V. On the left keep an exposed spectral subspace S_L and its physical isometry U|S_L, initially span(c) and Uc=b. On the right keep S_R and V|S_R, initially zero. All remaining extensions are independent Haar completions on the respective orthogonal complements. At every adaptive query the physical input is determined by the past. For a right query v to A, decompose v along V S_R and its perpendicular physical residual. The known part pulls back exactly in S_R. If residual nonzero, its unknown unit spectral preimage is uniformly distributed on the sphere of S_R^perp. Draw fresh independent g^R~N(0,I_n), project off S_R and normalize to generate it; enlarge S_R and assign its physical image to the residual direction. Thus the exact spectral input z=V^T v belongs to span(S_R_old,g^R). To give reply U Λ z, use already exposed U on S_L and, if necessary, give the normalized spectral residual of Λ z an independent uniform physical image on (U S_L)^perp, enlarging S_L. This is precisely extending two independent Haar isometries on their unused complements. A zero residual adds no direction; if projected Gaussian zero on a nonzero complement, this is a null event. For A^T w the same procedure with roles reversed and independent left Gaussian g^L. Include the algorithm's final output as one extra right input, with no reply. This last step handles arbitrary outputs. No assumption of continuous algorithm, fixed query span, b having random physical coordinates, or spectral information inferred by small perturbations.

For rigor this sequential construction samples the original law: conditioning on the current two partial isometries and all past auxiliary draws, the two unassigned completions can be sampled independently Haar. The next physical query is measurable in the transcript already fixed. Its new spectral preimage has the uniform law of an inverse Haar image in the corresponding complement; after assigning that image, remaining complement is Haar. The subsequent reply requires the image of a fixed spectral vector on the other side, likewise uniform if fresh. Sample the other completion accordingly. This maintains the invariant by induction; sample any remaining Haar completions at the end. Fresh spectral Gaussian innovations are independent of earlier draws, not merely individually isotropic. Grant q+1 independent standard Gaussian vectors on EACH side, padding with unused independent ones. This only enlarges the following analysis span, and accommodates every adaptive algorithm with ≤q total products, including earlier stops.

At start S_L=span(c), S_R=0. Each preimage step adds at most one original Gaussian vector to its side's existing span; a reply adds Λ times that input to the OTHER side's span. By induction on products, left-start generators can appear in the right span only multiplied by ODD powers of Λ and right-start generators only by EVEN powers. Degrees of these powers at most q; the final innovation adds only degree zero. Enlarging each polynomial degree to q, every possible actual right output spectral vector z=V^T x belongs to

    z = Σ_(j=1..q+1) p_j(Λ²) g^R_j
        + Λ Σ_(j=1..q+1) t_j(Λ²) g^L_j
        + Λ h(Λ²)c,                                                (1)

with all polynomials real of degree at most q. This is an analysis superset; coefficients may depend in any way on all randomness and observations. It is not a claim that the algorithm explicitly calculates those polynomials. By giving both initial Gaussian banks, this argument is independent of which order of forward/transpose queries is chosen and does not lose a factor beyond q in polynomial degree.

## 2. Tall block Gaussian event controlling ALL possible adaptive coefficients

Write K=2(q+1) for total Gaussian columns and G_i for their m_i-by-K block at singular value λ_i, ordered right then left. Denote the designated unit vector of that block by e_i. For any right spectral vector of the form (1) with ||z||=1, we have

    z_i = G_i d_i + λ_i h(x_i) e_i/sqrt(2M),
    d_i = [p(x_i); λ_i t(x_i)] in R^K.

We use the following single event independent of the polynomial coefficients:

    s_min((I−e_i e_i^T) G_i on e_i^perp) ≥ sqrt(m_i)/2,
    ||e_i^T G_i|| ≤ sqrt(m_i)                  for every i,
    ||G_*|| ≤ 10 sqrt(K)                       at singular σ.         (2)

The rectangular matrix in the first line means delete the designated row, not include its zero row as a spurious singular value. We verify its probability uniformly for q≤c0 sqrt(n) with sufficiently small absolute c0, n sufficiently large. For fixed unit d, the squared norm of the deleted-row matrix applied to d is χ²_(m_i−1). Direct exponential moment E exp(tχ²_l)=(1−2t)^(-l/2) gives P[|χ²_l/l−1|>1/4]≤2 exp(−c1 l) for absolute c1>0 (take fixed positive/negative t). Choose a Euclidean 1/4-net of the K-dimensional unit sphere of cardinality ≤9^K by maximal packing. For a real symmetric E, ||E||≤2 max_net |v^T E v|, by two cross errors totaling ≤||E||/2; apply to normalized Gram minus I. Hence with failure probability ≤2·9^K exp(−c1 (m_i−1)), deleted-row Gram lies in [(m_i−1)/2,3(m_i−1)/2] I, proving first inequality. The designated row squared norm is χ²_K; by t=1/4, P[χ²_K>m_i]≤exp(−m_i/4) 2^(K/2). Since m_i≥n/(2M) and K=2M, choosing c0 small gives m_i/K arbitrarily large uniformly when q≤c0 sqrt(n). The sum of both failures over M is o(1) as n→∞, uniformly in q (m_i≥const sqrt n); final singleton row by Markov fails with probability ≤1/100. Thus (2) has probability >0.97 for all sufficiently large n with an absolute c0. This proof uses standard elementary Gaussian moment/packing only, and the event is on independent full latent Gaussian columns, including unused ones. No conditioning on the algorithm's eventual output or query-dependent coefficients.

Project z_i orthogonally to e_i. Since ||z_i||≤1, the first inequality of (2) implies

    ||p(x_i)|| ≤ 2/sqrt(m_i),
    ||t(x_i)|| ≤ 2/(a sqrt(m_i)),
    |h(x_i)| ≤ 3 sqrt(2M)/a.                                      (3)

For the last inequality, take its e_i component and use ||d_i||≤2/sqrt(m_i), ||e_i^T G_i||≤sqrt(m_i); divide by λ_i/sqrt(2M)≥a/sqrt(2M). This bounds separate polynomial banks even if they have arbitrary huge coefficients or the algorithm intentionally cancels many Gaussian directions. Multiplicity and the full Gram event, not pointwise Gaussian concentration, are essential.

## 3. Endpoint Chebyshev extrapolation and small-coordinate suppression

For arbitrary vector-valued polynomial P of degree≤q, with Lagrange cardinal polynomials ℓ_i for the nodes x_i,

    ||P(σ²)|| ≤ (Σ_i |ℓ_i(σ²)|) max_i ||P(x_i)||.

All x_i≥a²>σ². In decreasing node order, signs ℓ_i(σ²) alternate; they agree up to a common sign with T_q at the normalized node z_i=cos(iπ/q), because the numerator sign (−1)^q is common and the denominator sign is (−1)^i. Interpolating T_q, therefore,

    Σ_i |ℓ_i(σ²)|
       = |T_q((2σ²−1−a²)/(1−a²))|
       ≤ |T_q(−(1+a²)/(1−a²))|
       ≤ ((1+a)/(1−a))^q ≤ exp(3 a q),                          (4)

where T_q(cosh t)=cosh(qt), q≥1, and log((1+a)/(1−a))≤3a for 0<a≤1/2. This inequality is for every polynomial including adaptive ones, with vector-valued coefficients, so no union over candidate outputs or polynomials.

Let m=min_i m_i. On (2), any unit z in the full analysis space (1) has

    |z_*| ≤ C exp(3aq) [ sqrt(K/m)(1+σ/a) + (σ/a) sqrt(M) ]
           ≤ C' exp(3aq) (q+1)/sqrt(n).                         (5)

Indeed insert (3),(4) into the singleton coordinate expression, use ||G_*||≤10sqrt K and c_* constant, and σ/a=n^-2. Importantly the deterministic known b bank appears only with a factor σ, since crossing from left to right necessarily multiplies by Λ. A small singular value without left mass would not exclude short approximate solves; a known right-hand-side right singular vector would defeat this proof. Here b has half its energy on the unknown left small singular direction, but no free access to the matching right direction.

Choose q=floor(c2 min{sqrt(n), a^-1 log(2+a sqrt(n))}) with c2 a sufficiently small absolute constant (also ≤c0/2). For n sufficiently large this is ≥1 uniformly in 0<a≤1/2. To show (5) ≤1/4, write r=a sqrt n. If r≤1, q≤c2 sqrt n, exp(3 a q)≤exp(3c2). If r≥1, q/sqrt n≤c2 log(2+r)/r and exp(3aq)≤(2+r)^(3c2). Since sup_(r≥1) log(2+r)(2+r)^(1/4)/r is finite, pick c2≤1/12 and then small enough relative to the absolute C'. The added 1/sqrt n in (5) times exp(3aq) tends uniformly to 0 since r≤sqrt n/2. Thus |z_*|≤1/4 for EVERY unit output in (1). For ε≥n^-1/3 and ≤1/128, r≥64 n^1/6; the second branch is asymptotic and q=Ω(ε^-1 log n). For fixed ε the same. No hidden condition dependence in the upper bound comparator.

## 4. Every output fails, not just approximate null vectors

For any nonzero physical output x, use z=V^T x/||x|| in (5), and ||b||=||A||=1. If ||x||≤4/a then the residual's SMALL LEFT spectral coordinate has magnitude

    |(U^T(Ax-b))_*| = |σ (V^T x)_*−1/sqrt(2)|
                    ≥ 1/sqrt(2) − 4σ/a ≥ 1/2.

So ||Ax-b||/(||x||+1)≥a/10>ε. This also covers x=0 directly. For ||x||≥4/a, the positive singular bank satisfies

    ||Ax||≥a sqrt(1−|z_*|²)||x||≥(3a/4)||x||.

Subtracting ||b||=1 gives residual ≥(a/2)||x||; since a≤1/2 and ||x||≥4/a, joint backward error ≥a/3>ε. These two alternatives hold simultaneously on the event (2), for all possible outputs. No attempt to convert backward error into forward error by κ, no continuity argument from singular systems, and no restriction on x norm (the algorithm could try to deliberately output a huge near-kernel vector).

For every fixed deterministic seed, transcript/output distribution under the hard A above therefore succeeds with probability <0.03. The hard distribution does not depend on seed. Integrate over algorithm seeds: any randomized algorithm with total ≤q queries on all executions succeeds with probability <0.03 averaged over A, contradicting a guarantee ≥2/3 on each nonsingular A in the support. Thus at least q+1 worst-case queries. For a randomized algorithm with only per-input expected query bound Q, truncate at q queries before a further query and return zero on forced stop. If Q≤q/10, Markov bounds truncation probability ≤1/10 on every input, so truncated success ≥2/3−1/10>0.03, same contradiction. This proves both budget forms of (T), with explicit polynomial condition for ε≥n^-1/3. No randomized lower based on deterministic resisting-oracle matrices selected after seeing the seed.

**Scope and exact controls.** Exact-real matvec model only. Hard matrices have generally dense Haar-rotated real entries; even though σ and a can be dyadic, no claim of exact fixed-word input distribution. Primary DNR general upper is near-universal in the same model; this proves the dimension factor is necessary in the stated broad accuracy regime and fixed-tolerance limit. It does not show unrestricted full-entry time impossibility or a new ordinary MM exponent. Exact verifier checks rational cardinal signs and Chebyshev identity on the degrees with rational extremal nodes, rational vector-polynomial extrapolation, literal parity-preserving two-sided spectral recurrence with exact rational orthogonal transformations, exact compressed Gram and singleton leverage (supremum across all coefficients in rational repeated-node controls), and exact squared backward residual inequalities. These finite exact algebra checks supplement the proof; they are not simulations of arbitrary continuous Haar queries or performance benchmarks. Exact fixtures accompany the proof; finite controls do not replace the probabilistic argument.

