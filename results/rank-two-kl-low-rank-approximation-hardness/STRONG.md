# Strong NP-hardness at rank two for generalized KL loss, with polynomially bounded positive integer inputs

28 December 2026. **Stronger theorem.** Conditional only on the named recent primary Minimum Bisection gap theorem below, the companion's generalized KL rank-two approximation problem is strongly NP-hard: already for strictly positive symmetric diagonally dominant positive definite completely positive integer input B, with equal row and column sums and all entries at most n^200, and an integer decision threshold of polynomial magnitude. There is a deterministic polynomial-time many-one promise reduction with additive objective gap greater than one on both sides. The same holds for rank-two NMF and rank-two symmetric NMF (nonnegative factors). For strictly positive symmetric doubly stochastic rational A, or for A normalized to a probability table, the gap is now INVERSE-POLYNOMIAL even without large-magnitude scaling. This rules out a fully polynomial approximation scheme for the global generalized KL optimum unless P=NP, conditional on the cited gap theorem; rank one was already known polynomial. No assertion of fixed relative hardness or hardness of the reverse KL loss. The companion README gives the weaker high-accuracy hardness without the recent gap premise, based solely on classical Simple Max Cut, and is preserved literally.

**New direct primary gate.** Édouard Bonnet, *Constant-Factor Hardness of Treewidth and Related Parameters*, [arXiv:2612.04558v1, December 2 2026, Corollary 2 and its proof §6](https://arxiv.org/html/2612.04558v1), proves that approximating Minimum Bisection within any fixed constant is NP-hard even on simple cubic bipartite graphs. Its proof provides actual yes/no cut thresholds (yes at most Cs, no at least δhs/4 for arbitrarily large fixed gap h), even vertex count, and a deterministic reduction. It builds on the explicitly named [OpenAI Uniform Sparsest Cut hardness, September 24 2026](https://github.com/openai/math/tree/main/preprints/Constant-factor-hardness-of-uniform-sparsest-cut-September-24-2026). Our stronger result uses these new unrefereed theoretical inputs, not SSEH or UGC. We do not present another proof of them. The 2017 KL rank-one result, 2019 ordinary KL hardness question, and October 2026 already solved Frobenius rank-two strong hardness are credited in the base proof. The new ingredient here is stronger control of the physical within-group likelihood debit, so inverse-polynomial perturbations rather than exponentially small perturbations suffice. Direct current prior searches found no equal-scope KL strong-hardness theorem.

## A. Polynomially small perturbation, and a uniform near-optimality ledger

Use an instance G of the cited gap problem with n even, n≥4, unknown optimum bisection c*, and positive integer threshold k (we may assume k≤n²). Choose the gap 4. Set δ=n^(-100), S0=log(1/δ)=100 log n. Use the same literal A as in the main proof §2: A_ij=δ 1_{ij edge}+δ² for i≠j, and fill the diagonal to make each row sum one. It is positive symmetric doubly stochastic and SPD. The true unrestricted minimizing X is positive doubly stochastic by the scaling/existence proof in §1 of README. Write L0,L*,L,C(A) as there.

The candidate (1−τ)P+τ J/n for a balanced block projector P with cut c has exact loss

    L_candidate = L* − n log(1−τ/2)
                    +2(δ c+δ² n²/4) log((2−τ)/τ).          (A1)

Taking τ=δ first gives the same coarse upper bound L_opt≤L*+3δ n²(S0+1), from the base proof. Since L_opt≥(1−2nδ)L0(X), 1−2nδ≥1/2, L*≤n log n=n S0/100, and S0≥1, we obtain

    ε=L0(X)−L*≤20δ n² S0=:ε0.                              (A2)

This no longer needs S0≥n: use the displayed exact logarithmic bound on L*. With δ=n^(-100), n≥4, one has ε0≤2000 n^(-97)≤1/(10^4 n^10) (log n≤n and 4^87>2·10^7). All other hypotheses of the rigidity lemma in README §1 hold. In particular with e=2ε/n, the actual balanced signs of u,v agree, X cross entries are ≤20n ε≤400 δ n³ S0, within-group row entries differ from the actual diagonal d_i by at most 8e sqrt n, and all d_i≥1/n by (1) there. These are simultaneous actual bounds for arbitrary nonsymmetric X.

## B. The stronger lower and upper with inverse-polynomial δ

We must not discard the diagonal terms with a crude O(δ n³) bound as in the base proof: write the exact loss identity instead

    L(X) = L0(X)+sum_(i≠j) A_ij log(d_i/X_ij).                (B1)

For entries within one sign group, log(d_i/X_ij)≥−8 e n^(3/2), using d_i≥1/n and log(1+x)≤x for x≥0 (if X_ij≤d_i the term is already nonnegative). The total off-diagonal mass is at most 2δ n². Thus the whole within-side debit is at most 16δ n^(7/2)e=32δ n^(5/2)ε≤δ, by (A2). This uses the LINEAR endpoint rigidity, not only a square-root closeness estimate.

For opposite signs,

    log(d_i/X_ij) ≥ S0−log(400 n⁴ S0) ≥ (3/4) S0.

The last inequality follows from log(400 n⁴ S0)=log(40000)+4 log n+log log n≤11+5 log n≤16 log n for n≥4, since log n≥1, and S0=100 log n. Each original crossing edge has two directed entries of mass≥δ, other cross terms (even the background) are nonnegative. The actual optimizer sign partition cuts at least c*. Thus

    L_opt ≥ L*+(3/2) δ S0 c*−δ.                            (B2)

For the upper, use the minimum bisection in (A1) and choose τ=δ/n² instead of δ. Since log((2−τ)/τ)≤S0+2log n+log2≤1.03 S0 and −log(1−τ/2)≤τ, we get

    L_opt ≤ L*+(11/5) δ S0 c*+δ.                           (B3)

Indeed the base debit nτ=δ/n, the background term is at most (1.03/2)δ² n² S0 ≤δ/2 for n≥4 (δ n² S0≤1/2). The coefficient 2.06 is less than 11/5. These bounds approximate the actual likelihood EXCESS, not the original unshifted KL optimum by a constant relative factor. On yes instances c*≤k, the excess over L* is ≤2.2δS0 k+δ; on no instances c*>4k it is >6δS0 k−δ. Therefore the threshold C(A)+L*+4δ S0 k separates the two with gaps ≥δ S0 k on each side, since k≥1 and S0≥100.

## C. Integer magnitude, threshold, and the consequences for full precision algorithms

Scale by δ^(-2)=n^200 exactly, obtaining B=δ^(-2)A. Its off-diagonals equal 1 or 1+n^100, its diagonals are positive integers ≤n^200. Strict diagonal dominance as well as complete positivity follow by the actual decomposition of README §3. Since K is positively homogeneous, the gap on either side of the scaled real threshold is at least S0 k/δ. Compute an INTEGER threshold within one unit of this scaled threshold using the rational logarithm interval implementation of README §3; it needs only O(log n) bits of fractional precision before the multiplication, with a large fixed constant (e.g. approximate each log to absolute n^(-210), cf. k≤n² and H replaced by 100 log n). The threshold magnitude is polynomial: |C(A)|≤n log n, L*≤n log n and 4δ S0 k≤4δ S0 n². Thus |threshold|≤n^200 (2n log n+4δ S0 n²)+1. It is positive on the promised instances (also, C(A)+L*=K(A,P_τ)−positive corrections cannot be significantly negative; positivity follows directly from A diagonal near one and off-diagonal total at most 2δn²). In any event the yes/no gap is valid for an integer threshold; replacing a negative threshold by zero cannot be necessary unless the promise instance is already trivially decided by K≥0. The scaled margin exceeds 2 on both sides; a polynomial-time absolute additive-one estimate suffices. Input integers and threshold values are polynomially bounded in n. This establishes strong NP-hardness in the usual sense, conditional on the cited unrefereed gap theorem, unlike the independent exponential-scale base proof.

As before the unrestricted optimum lower applies to ordinary rank, NMF, symmetric NMF and also an added equal-marginal constraint. The actual symmetric factor candidate in README §3 with τ in place of δ realizes (A1), so all yes upper bounds persist. For A itself the gap of (B2)/(B3) remains inverse-polynomial even if normalized to total mass one (divide by n). Since the optimum K(A,X)≤n log n+1 on these inputs, relative accuracy 1/poly(n) with a sufficiently high fixed power would resolve the additive gap: a fully polynomial approximation scheme would imply a polynomial-time verifier of the named NP-hard bisection gap. This does not exclude any fixed positive relative error approximation. The base independent theorem and this stronger conditional arithmetic-scale theorem are separate implications of the same analytic stochastic rigidity. Neither relies on a heuristic optimizer or floating-point threshold decisions.
