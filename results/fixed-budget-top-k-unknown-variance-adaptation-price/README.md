# The unknown-variance price of universality and of spread adaptation in fixed-budget top-k identification

**Candidate theorem, 29 December 2026.** Pure independent scalar Gaussian observations, unknown positive individual variances. We characterize the entire worst-case static-oracle loss as a function of the variance spread, sharply distinguish it from the supplied-variance price, resolve the exact unrestricted price for **every** top-k task (including two arms), and show that not being told even a bound on the spread has an additional, unavoidable iterated-logarithmic adaptation price. The fixed-budget exponents are positive at each fixed instance, with explicit finite-budget guarantees and pathwise sample limits. No variance estimation, latent coupling, actual model, numerical computation, or measured hardware claim. Companion to the independently cleared supplied-variance theorem (source manifest 5fa98886517ed9f9e12fca3e0cda2f2d2407513119dafd2c4ab91d37d8cb5bf9); this is a different statistical model and the complete proofs below stand alone.

## 1. Model and four frontiers

Fix n≥2 and 1≤k<n before sending T→∞. Arm i returns independent N(μ_i,v_i) samples, independently across arms. Means and individual variances v_i=σ_i²>0 are unknown; S(μ) is the unique set of k largest means (positive boundary gap). For a possibly adaptive randomized family A_T using at most T pulls, let E_A(μ,σ)=liminf_{T→∞} (−log Pr(A_T≠S(μ)))/T. Consistency requires error→0 at every admissible fixed instance. Define the same instance-informed static allocation benchmark as for known variances:

    Γ(μ,σ) = max_{u in the probability simplex} min_{i∈S(μ), j∉S(μ)}
                   (μ_i−μ_j)² / [2(v_i/u_i + v_j/u_j)].            (1)

The formula is exactly the largest lower error exponent of static proportions followed by the top empirical means, by the Gaussian pair tail exponent and finite union of cross pairs. All coordinates of an optimum are positive, since a zero coordinate forces a cross-pair exponent zero and uniform allocation gives a positive exponent. We do not change the benchmark to an unknown-variance fixed-confidence KL optimization. For R≥1 let

    P^unk_{n,k}(R) = inf_{consistent A, given R} sup_{μ,σ : ρ(σ)≤R} Γ/E_A,
    ρ(σ)=max_i σ_i/min_i σ_i,
    F_n(r)= r² log(1+n/r²), r≥1.

The algorithm knows n,k and the number R, but neither the variance profile nor its absolute scale. Logarithms in this manuscript are natural. Define P^unk_{n,k}(∞) with all positive unknown variances and no bound given. Finally define the normalized actual-spread adaptation ratio, for a single consistent algorithm not given any bound,

    Q^unk_{n,k} = inf_A sup_{μ,σ} Γ(μ,σ)/[E_A(μ,σ) F_n(ρ(σ))].

Zero exponent gives infinite ratio. The definition of Q normalizes by the optimal known-spread *order* F, not by an unknown exact finite-R constant. All of these definitions can use unrestricted real means or means in [0,1] and additionally σ_i≤1, with no positive lower bound on their absolute scale; the same proofs and conclusions hold in either model. We do not assert this for a fixed positive lower bound on variance combined with bounded means.

**Theorem A (sharp known bound).** For m=max(k,n−k)+1, and all R≥1,

    Σ_{j=2}^m R²/(R+√(j−1))² ≤ P^unk_{n,k}(R) ≤ min(n,16 Z_R),    (2)
    Z_R = 2 a_2 + Σ_{s=3}^n a_s,  a_s=min(1,R²/s).

Hence P^unk_{n,k}(R)=Θ(F_n(R)) uniformly in n,k,R. The upper rate constant 16 improves to 2 when k=1,n−1. This is quadratic in the spread up to the saturating logarithmic factor; in comparison the supplied-variance worst profile price is Θ(min(n,log n+log R)). In particular there is a polynomial separation in appropriate intermediate spread regimes, not only an additive constant.

**Theorem B (exact unrestricted and two arms).** For all n,k,

    sup_{R<∞} P^unk_{n,k}(R) = P^unk_{n,k}(∞) = n.                 (3)

For every R≥1 the exact two-arm price with that bound given is

    P^unk_{2,1}(R) = 2(R²+1)/(R+1)².                              (4)

The exact n in (3) is a supremal worst-instance price (not claimed attained at a finite spread). For two arms, the static supplied-variance optimum is attained by its known Neyman allocation; (4) gives the full global, as opposed to local small-gap, cost of not knowing the variance ratio.

**Theorem C (not told the spread bound).** Uniformly in n,k,

    Q^unk_{n,k} = Θ(log(1+log n)).                                (5)

Thus even allowing arbitrary online variance estimation, no one consistent algorithm on all unknown-variance instances can attain the known-bound order of Theorem A simultaneously at all actual spreads without this further factor. An explicit algorithm needing neither R nor actual variances attains that factor; no estimation is required. Since log(1+log n) is bounded away from zero for n≥2, this notation includes the small-n case.

## 2. First-error certificate and a pathwise count schedule

Let A be the current set of undecided arms, p the number of remaining top labels required. Initially A contains all arms, p=k. At a nonterminal stage 0<p<|A|=s, compute empirical means from a prescribed cumulative number N_s of samples of every remaining arm. Sort them descending. An empirical top arm i receives score x_i−x_(p+1); an empirical bottom arm i receives score x_(p)−x_i. Select one arm of maximum score (ties fixed arbitrarily), accept/decrement p if empirically top, otherwise reject, and remove that arm. If p=0 or p=|A|, finish the rest en bloc. This rule makes no use of variances. For best-one a simpler rule discards the empirical minimum until one remains; reflect signs for worst-one.

For any possible fixed A, let G(A) be the largest local true opposite-boundary gap defined as follows: for each true top arm in A subtract the largest true bottom mean in A; for each true bottom arm subtract its own mean from the smallest true top mean in A. Consider A containing both true classes, with p equal to its number of true top members. Before the first mistake an encountered nonterminal A necessarily has this property. If u* attains the full Γ in (1), every member i of A has a cross-pair counterpart at its local gap, so Γ≤u*_i G(A)²/(2v_i). Summing those constraints gives

    G(A)² ≥ 2 Γ V(A), V(A)=Σ_{i∈A} v_i.                           (6)

For the true variance spread r=ρ(σ), if v_max(A)=max_{i∈A}v_i, then

    V(A) ≥ v_max(A) max(1,s/r²).                                  (7)

If e=max_{i∈A}|x_i−μ_i|, all order statistics have error≤e. The maximum empirical score is ≥G(A)−2e because the maximum true score is the maximum of the two differences from the largest and smallest true means to the opposite true boundary values. A wrongly classified empirical top has x_i−x_(p+1)≤2e, because its true mean is ≤the true (p+1)st mean; a wrongly classified empirical bottom has the same bound. Therefore a first mistaken selection at A implies e≥G(A)/4. No terminal en-bloc classification can be a first mistake.

Let b_s>0, 2≤s≤n, be any nonincreasing sequence as a function of s, and put Z(b)=2b_2+Σ_{s=3}^n b_s. For integer budget T>n, set

    N_s=ceil((T−n)b_s/Z(b)).                                      (8)

As s decreases, these cumulative counts never decrease. On any complete deletion order down through size two, the final unrounded sample targets sum to T−n (one arm's final count for each size n,...,3, plus both final arms at size two). Early en-bloc classification can only reduce that sum: all last-sampled surviving arms have the common cumulative target at that size, and continuing hypothetically would only raise some of them. At most n ceilings add at most n. The **actual** total samples are therefore at most T on every path; extra ignored samples can fill the budget. For T≤n output any k labels. This pathwise statement does not require the statistical model.

For each fixed possible A, define the empirical means as averages of the first N_s samples of each arm in A, whether or not visited. These are ordinary independent Gaussian prefix means with variances v_i/N_s. We use a finite unconditional union over these fixed A, not conditional Gaussianity of a stopping-dependent mean. Equations (6)–(7) and the tail bound imply

    Pr(first mistaken selection at this A)
       ≤ 2s exp(−N_s G(A)²/(32 v_max(A)))
       ≤ 2s exp(−N_s Γ max(1,s/r²)/16).                           (9)

For best-one the error event means that a fixed largest-gap challenger in A beats the true best (the empirical minimum wrongly removed); their independent prefix difference has variance≤2v_max(A)/N_s. The exponent in (9) is then at least N_s Γ max(1,s/r²)/2 with prefactor one. These identities are the only error analysis needed for either schedule. All proofs fix n before T→∞; prefactors summed over 2^n subsets are allowed and no claim of small prefactors is made.

## 3. Upper bound with known spread; unrestricted and two-arm static upper

For a supplied spread bound R take b_s=a_s=min(1,R²/s), Z=Z_R. Since true r≤R, b_s max(1,s/r²)≥b_s max(1,s/R²)=1. Substituting (8) in (9), and summing over fixed A, proves

    p_T ≤ n 2^n exp(−(T−n) Γ/(16 Z_R));                           (10)

with 2 Z_R and prefactor 2^n for best-one or worst-one. Both yield consistency. If R²≥n, Z_R=n; otherwise splitting the sum of b_s at R² and bounding the harmonic tail by its integral gives Z_R≤C R²[1+log(n/R²)]≤C' F_n(R) with absolute constants. Thus the guaranteed ratio is O(F_n(R)). This is an actual exponential rate, not exp(−T/(D log T)).

Uniform static sampling also works without knowing **anything** about variance spread: sample each arm ceil((T−n)/n) times and return empirical top k. For any cross pair and any oracle weights u, the reciprocal variance sum for uniform proportions is n(v_i+v_j)≤n(v_i/u_i+v_j/u_j), so each uniform cross-pair rate is ≥Γ/n. The bound is p_T≤k(n−k) exp(−(T−n)Γ/n). This proves the n upper bounds in (2)–(3) and can replace the cumulative schedule when its analytic constant is smaller.

For n=2 and fixed variance vector, the static oracle equals (μ_1−μ_2)²/[2(σ_1+σ_2)²], by Cauchy with equality at weights proportional to σ. Uniform counts give exact asymptotic ratio 2(σ_1²+σ_2²)/(σ_1+σ_2)². As a function of max σ/min σ≥1 this is monotonically increasing, so the upper in (4) follows.

## 4. General common-reference lower, with variance changes allowed

This elementary relative-entropy lower is independent of the algorithms above. For a consistent family and any admissible fixed reference x=(μ⁰,v⁰), take a subsequence of budgets along which expected sampling proportions at x converge to u in the simplex (append unused ignored samples if required). For any fixed alternative z=(μ¹,v¹) with a different correct top-k answer, adaptive chain rule for histories plus binary data processing on the reference-correct event give

    Σ_i u_i D(N(μ_i⁰,v_i⁰) || N(μ_i¹,v_i¹)) ≥ E_A(z),             (11)
    D(N(a,s)||N(b,t)) = [(a−b)²/t+s/t−1+log(t/s)]/2              (12)

where s,t in (12) denote variances, not standard deviations. Indeed the KL of the full histories equals the sum of expected per-arm counts times their KLs. With p the probability of the reference-correct event at x (p→1), and q its probability at z (q≤error_z), the binary KL is at least p log(1/q)−log 2. Divide by the budget and take the subsequence, using the lower error exponent definition. This argument uses the same u for every fixed z since the subsequence depends only on x; no uniform convergence across alternatives is asserted. For a finite family it gives simultaneous numerical inequalities. If a candidate family is indexed by a later free parameter and reference changes with that parameter, use (11) separately on each fixed family, eliminate u by summing or an inequality uniform over u, then take the later parameter limit. There is no interchange of the T limit with an unbounded-mean or vanishing-variance limit.

Suppose a ratio C is a global finite upper bound for Γ/E_A on the model where R is given. Then (11) implies its left side≥Γ(z)/C. For a normalized bound C on Γ/(E_A F_n(ρ)), it instead implies ≥Γ(z)/(C F_n(ρ(z))). A family changing only arm j then constrains its reference sampling fraction u_j. The proof is valid for algorithms estimating variances in arbitrary ways.

All constructions below with unrestricted numeric means can be mapped to bounded means and variances: for each fixed finite family use one common transformation μ→aμ+b and σ→aσ with a>0, to put every mean in [0,1] and every σ≤1. This preserves the top-k labels, Γ (all squared mean differences and all variances scale equally), the Gaussian KL (12), and the variance spreads. For the uncountable translated-mean family in §6, the same transformation works uniformly over its bounded translation interval for each fixed D. Its reference x is common to the entire transformed family. The algorithms are not assumed equivariant; the lower constraints are simply applied to these admissible transformed instances. Absolute variance scale is not supplied in either unknown-variance model. If the means are unrestricted, the spread-R lower in §5 also works with a fixed supplied interval [1,R²] for unknown variances, but this additional bounded-absolute-variance variant is not required for the theorem.

## 5. Sharp known-spread lower; unknown-R adaptation lower

Use a bank of m=max(k,n−k)+1 arms. When k≤n−k, all other k−1 arms are fixed top dummies; when k>n−k, apply the construction for n−k and reflect means, so the original selected set is the complement of the reflected output. Thus assume top dummies. In the reference all variances equal 1, its bank means are x_1=0, x_i=−M^{2i} for i≥2, M>1, and dummy means M^{2m+3}. For each j=2,...,m, change only that arm to mean d_j=M^{2j+1}, standard deviation r_j≥1 (so variance r_j²); other means and variances remain fixed. Its new top-k set replaces bank winner 1 by j. Its Gaussian KL from the reference is

    D_j = [d_j²(1+1/M)² / r_j² + 1/r_j² − 1 + log(r_j²)]/2.

For fixed r_j and finite n, D_j/d_j²→1/(2r_j²) as M→∞. The new instance has actual spread r_j. All earlier bank competitors have unit variance and gap≥d_j. Allocate (1−ε)r_j/(r_j+√(j−1)) to arm j, and equal allocations totaling (1−ε)√(j−1)/(r_j+√(j−1)) to the earlier j−1 arms. If any later arms or dummies exist, give them a positive share from total ε (otherwise ε=0). This gives reciprocal variance sum exactly (r_j+√(j−1))²/(1−ε) on all earlier competing pairs. All cross pairs involving other arms have gaps/d_j→∞ with fixed positive allocations. Therefore first M→∞ then ε→0 proves

    liminf Γ(z_j)/D_j ≥ r_j²/(r_j+√(j−1))².                      (13)

Formally for any fixed ε the right side is multiplied by 1−ε, and we take that parameter limit on the bounds from each finite family. The Gaussian KL variance change is fully included; it does not contribute to the leading M² power. Dummies need no statistical estimation assumption.

For a given known spread bound R set every r_j=R. Summing u_j≥Γ(z_j)/(C D_j) over j, with Σu_j≤1, then applying (13) proves the lower half of (2). For R²=t≥1 the jth summand is ≥t/[2(t+j−1)]. Hence the sum is ≥(t/2) log(1+(m−1)/(t+1))≥(t/2) log(1+n/(4t))≥F_n(R)/8: use m−1≥n/2, t+1≤2t and concavity of log(1+x). This matches (10) in order for every R,k.

For the lower in Theorem C, do not supply a spread bound. In the same finite reference family choose r_j=√(j−1), so actual spreads vary with the particular changed arm. Applying (11) to the normalized ratio C constrains each u_j≥Γ(z_j)/[C D_j F_n(√(j−1))]. Equation (13) gives the exact limit lower

    C ≥ (1/4) Σ_{a=1}^{m−1} 1/[a log(1+n/a)].                      (14)

This works because the reference variance profile is identical for all alternatives while the unknown decision rule cannot be tailored to the different r_j. In contrast, the known-bound lower used a single R for the whole family. For 1≤a≤n, log(1+n/a)≤1+log(n/a), and f(x)=1/[x(1+log(n/x))] is decreasing on [1,n]. Summing this lower bound and integrating from 1 to m yields

    Σ_{a=1}^{m−1} 1/[a log(1+n/a)]
      ≥ log(1+log n) − log(1+log(n/m)).                           (15)

Here m≥n/2, so the subtracted term is bounded by an absolute constant. For large n this is Ω(log(1+log n)); for the remaining finite small n, the first summand is strictly positive and yields the same absolute-order bound after lowering the constant. This proves Q^unk≥c log(1+log n). The additional price is not merely the usual price of learning unknown means: it is normalized by the already-sharp fixed spread loss F.

## 6. Exact unrestricted price for every k; exact two-arm bound

The one-sided bank of §5 forces only m−1 at extreme spread, so a separate symmetric construction is needed for the exact unrestricted endpoint n. Fix n,k and a small cluster width 0<η<1/2. Choose n distinct deterministic means in [(1−η)/2,(1+η)/2], for example evenly spaced internal points, and let every reference variance be ε⁴ with 0<ε<1. For each of the **n** arms j, independently define an alternative by changing only it: if it is a true top reference arm set its new mean to 0; if true bottom set its new mean to 1. Change its variance to ε². The other means and variances remain as in the reference. The top-k set changes in each case because there is at least one member of each side. Every alternative spread is 1/ε, and all variances and means lie in (0,1] or [0,1].

In the jth alternative allocate weight 1−ε to j, and equal weight ε/(n−1) to the other arms. Every cross pair involving j has mean gap≥(1−η)/2 and reciprocal variance sum ε²/(1−ε)+(n−1)ε³. Every cross pair not involving j has gap at least a positive constant depending on n,η only and denominator 4(n−1)ε³ in (1). Thus all those last exponents grow as ε^{−3}, faster than ε^{−2}. The first exponents yield

    liminf_{ε→0} ε² Γ(z_j) ≥ (1−η)²/8.

The changed arm reference-to-alternative KL is, by (12),

    D_j = [(new mean−old mean)²/ε²+ε²−1−2 log ε]/2,

so limsup_{ε→0} ε² D_j ≤(1+η)²/8. Consequently each Γ(z_j)/D_j has lower limit at least ((1−η)/(1+η))². Apply (11) to all n alternatives at each fixed η,ε. They have a common reference and only one changed arm each. The sum constraint forces the worst-case static-oracle ratio ≥Σ_{j=1}^n Γ(z_j)/D_j. Taking ε→0 first, η→0 second gives n. The argument applies even to the family of algorithms separately optimized for R=1/ε (the finite-family bound no longer depends on the algorithm), so sup_R P^unk(R)≥n as well. Together with uniform static sampling this proves (3). The variance perturbations here occur only between alternative statistical instances, not during a run. It is not a statement that all large but finite R attain n exactly.

For the exact two-arm finite-R result use instead a translated two-arm family. Begin at common reference means (1,0) and variances (1,1). For each of the two alternative variance profiles (R²,1) and (1,R²), and each α∈[0,1], change the means to (−α D,(1−α)D) for large D>0. The best switches to arm 2 and the gap is D. Fix D, let u=(u_1,u_2) be the reference limiting allocation from (11), and suppose C is any finite global difficulty ratio. For a particular alternative profile (v'_1,v'_2), dividing (11)'s left side by its oracle exponent D²/[2(√v'_1+√v'_2)²] gives, uniformly in u and α,

    (R+1)² [u_1 α²/v'_1 + u_2(1−α)²/v'_2] + O_R(1/D).            (16)

The bound holds including u endpoints; the reference mean offsets and variance-KL terms are lower order uniformly on the compact α,u domains. This ratio must be ≥1/C for every such alternative. Minimize over α: the quadratic minimum is (R+1)²/(v'_1/u_1+v'_2/u_2), interpreted as zero if a coordinate u_i is zero. The same u must satisfy both swapped profiles. If u is interior, the average of their reciprocal denominators is

    [(R²/u_1+1/u_2)+(1/u_1+R²/u_2)]/2
        = (R²+1)(1/u_1+1/u_2)/2 ≥ 2(R²+1).

Thus at least one minimized ratio in (16) is ≤(R+1)²/[2(R²+1)], also true at simplex endpoints. It follows 1/C≤(R+1)²/[2(R²+1)]+O_R(1/D). Let D→∞. For a bounded mean domain transform the whole family at each D as in §4; the bound is independent of its reference limiting u and so the same limiting conclusion holds. This lower equals the static uniform upper of §3, proving (4) for all finite R including R=1. It is a global all-means worst-case comparison, not a local small-gap claim at fixed variance vector.

## 7. A single optimal-order algorithm when no bound is supplied

Write H_s=Σ_{j=1}^s1/j. The no-spread-input algorithm uses (8) with the rational-only schedule

    b_s = 1/[s(1+H_n−H_s)], 2≤s≤n,    Z_b=2b_2+Σ_{s=3}^n b_s.     (17)

The denominator D_s=s(1+H_n−H_s) satisfies D_{s+1}−D_s=H_n−H_s≥0, so the schedule meets the monotonicity needed for the exact count proof. Let t_s=H_n−H_s. Then (1+t_{s−1})/(1+t_s)=1+b_s and b_s≤1/2 for s≥2. The elementary inequalities b/(1+b)≤log(1+b)≤b give

    Σ_{s=2}^n b_s ≤ (3/2) log H_n,       Z_b ≤ 3 log H_n.           (18)

For arbitrary actual r≥1 put t=r². The scalar map t→t log(1+n/t) is increasing: its derivative is log(1+x)−x/(1+x)>0 with x=n/t>0. For every s≤n,

    min(1,t/s)/[t log(1+n/t)] ≤ 1/[s log(1+n/s)].                  (19)

For t≤s this follows by monotonicity of log in n/t after canceling t; for t≥s it follows from the preceding increasing map. Also H_n−H_s≤log(n/s), and 1+log(n/s)≤3 log(1+n/s) for n/s≥1 (use log(1+x)≥max(log 2,log x) and 1/log 2<2). Consequently (17)–(19) imply

    b_s max(1,s/r²) ≥ 1/[3 F_n(r)]

pointwise for every actual spread. Combining with (9) and the fixed-prefix count schedule proves the explicit guarantee

    p_T ≤ n 2^n exp(−(T−n) Γ/[48 Z_b F_n(r)]).                    (20)

For best/worst-one the same proof with its pair tail replaces 48 by 6. The algorithm uses no variance-estimation or spread parameter whatsoever. Equations (18), H_n≤1+log n, and (20) show Q^unk≤144 log(1+log n) (or the better endpoint constants). Together with (14)–(15) this proves Theorem C. No such iterated-log factor was hidden in the known-R target F: Theorem A is uniform in R with absolute constants.

## 8. Prior-art gate and interpretation

Primary-source gate, searched 29 December 2026: known and unknown heterogeneous Gaussian fixed-budget best-arm/top-k, static-oracle minimax difficulty ratio, spread/range of variances, universal price of adaptation, two-arm unknown variance, recent arXiv and author GitHub. No equal theorem to (2)–(5) found. The following explicit comparators matter:

- Rémy Degenne, *On the Existence of a Complexity in Fixed Budget Bandit Identification*, COLT 2023, https://proceedings.mlr.press/v195/degenne23a.html and https://arxiv.org/abs/2303.09468. The general difficulty-ratio and common-reference KL method are credited, along with its positivity-task linear price (not Gaussian top-k). The paper's Gaussian best-one quantitative theorem assumes unit variance. We do not claim new generic change of measure. Chao Qin's COLT 2022 optimal fixed-budget question, https://proceedings.mlr.press/v178/open-problem-qin22a.html, and Motti Goldberger's July 2026 impossibility theorem for one-parameter natural exponential families, https://arxiv.org/abs/2607.11635, concern the general static-oracle-complexity obstruction and homoscedastic Gaussian instances; arbitrary unknown individual Gaussian variances are a two-parameter observation family. Neither comparator establishes the spread interpolation and no-bound adaptation hierarchy proved here.
- Pahan Dewasurendra, *The Universal Price of Best-Arm Identification*, 2026 author manuscript https://github.com/andotheror/universal-best-arm-identification/blob/main/main.tex, DOI https://doi.org/10.5281/zenodo.21698597, obtains the sharp leading logarithmic price for **unit-variance best-one** and a linear law at rare-event Bernoulli/Poisson boundaries. Credit the hierarchical lower design and static benchmark. Our equal-variance specialization has coarser constants than his; the new laws come from heterogeneous Gaussian variance changes, full top-k, and not knowing even a spread bound.
- Lalitha–Kalantari–Ma–Deoras–Kveton, *Fixed-Budget Best-Arm Identification with Heterogeneous Reward Variances*, UAI 2023, https://proceedings.mlr.press/v216/lalitha23a.html and https://arxiv.org/html/2306.07549, SHAdaVar Thm5 treats unknown heterogeneous Gaussian variances with variance estimates, its displayed guarantee uses minimum gap, maximum variance and n log n. It does not characterize a static-oracle minimax loss in terms of actual spread or a lower bound against all algorithms. This paper is an algorithmic comparator, not a claim that its realized performance is inferior. The present algorithms do not estimate variance and we claim no superiority on reported experimental data.
- Balagopalan et al., *Fixed Budget is No Harder Than Fixed Confidence in Best-Arm Identification up to Logarithmic Factors*, ICML 2026, https://proceedings.mlr.press/v306/balagopalan26a.html and https://arxiv.org/html/2602.03972v2, §5.1 known heterogeneous noise and §5.2 unknown heterogeneous **bounded reward distributions**, Corollaries 5.2–5.3. Their displayed FC2FB bounds have the form exp(−T/(4+4 A log T)); that guarantee by itself does not imply a positive fixed-instance exponential rate. Their model and sample-complexity goals are broader and different; no claim about their actual exponent or measured performance versus our algorithm.
- Masahiro Kato et al., *Locally Optimal Fixed-Budget Best Arm Identification in Two-Armed Gaussian Bandits with Unknown Variances*, https://arxiv.org/abs/2312.12741, proves a local small-mean-gap limit under unknown variance. Its first-order local benchmark differs from the worst-mean static-oracle ratio over the entire Gaussian model with variance ratios considered here; our two-arm global result does not contradict local optimality. Kato's *Worst-Case Optimal Multi-Armed Gaussian Best Arm Identification with a Fixed Budget*, https://arxiv.org/abs/2310.19788, assumes known variances for its allocation and studies local equal-small-gap asymptotics. Jourdan–Degenne–Kaufmann, *Dealing with Unknown Variances in Best-Arm Identification*, ALT 2023, https://proceedings.mlr.press/v201/jourdan23a.html, develops fixed-confidence unknown-variance transportation costs; we deliberately do not replace the static Gaussian fixed-budget benchmark with that unknown-variance fixed-confidence quantity.
- Fixed-budget best-m elimination/gap methods are classical: Gabillon–Ghavamzadeh–Lazaric, NeurIPS 2012, https://proceedings.neurips.cc/paper/2012/hash/8b0d268963dd0cfb808aac48a549829f-Abstract.html; the top-k allocation geometry is studied in *Optimality Conditions and Algorithms for Top-K Arm Identification*, https://arxiv.org/abs/2205.12086. No claim that selecting a gap-extreme is new on its own. The contributions are the sharp variance-bound interpolation, the exact unrestricted/global two-arm endpoints, and the sharp extra variance-bound adaptation price against unrestricted adaptive algorithms, with complete pathwise schedules.

The theorem applies to ordinary independent scalar statistical experiments. It is not an algorithm for actual LLM outputs or numerical kernels; no application-level wall-clock or finite-confidence superiority is measured. The exact controls accompanying this proof are rational combinatorial and information-geometric fixtures, not probability simulations. See reproduce.sh for byte-identical replay.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 165,371 exact controls/counters; these finite checks supplement the proof. The known-spread and no-spread results use a static-oracle exponent benchmark with fixed n then budget T→∞. They do not claim variance estimation, fixed-confidence optimality, or a positive absolute variance lower bound under a bounded mean range.
