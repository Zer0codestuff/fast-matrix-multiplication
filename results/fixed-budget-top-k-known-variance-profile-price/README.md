# The variance-profile frontier for universal fixed-budget top-k identification

**Candidate theorem, 29 December 2026.** Pure independent Gaussian-arm statistics with known positive variances. We characterize the minimax loss relative to the instance-informed static error exponent, simultaneously for every fixed variance profile and every rank k. The complete profile parameter is a sorted, variance-weighted harmonic sum. Its law changes from logarithmic (homogeneous variances) to linear (widely separated variances), even though all variances are known before sampling. The supremum over unrestricted positive variance profiles is **exactly n−1 for best-one or worst-one selection**, not merely of linear order. This is a fixed-budget exponential-rate theorem, not an expected fixed-confidence sample bound, practical experiment, or measured hardware claim. No unknown-variance, dependent-reward, actual model, or latent coupling claim.

## 1. Model and results

For fixed n≥2 and 1≤k<n, arm i returns independent N(μ_i,v_i) samples, independently across arms. Write v_i=σ_i²>0, supplied to the algorithm, and let S(μ) be the unique set of the k largest means (a strictly positive boundary gap is required; ties within a side are allowed). An algorithm family A_T has at most T pulls and returns k labels. Its error is p_T(μ)=Pr_μ(A_T≠S(μ)), and its lower error exponent is E_A(μ)=liminf_{T→∞} (−log p_T(μ))/T. Consistency means p_T(μ)→0 on every admissible μ. Fix n, k, and the variance profile before taking this limit. For static sampling proportions u in the probability simplex, the exponent of the k largest empirical means is

    γ(μ,u) = min_{i∈S(μ), j∉S(μ)} (μ_i−μ_j)² / [2(v_i/u_i + v_j/u_j)],
    Γ(μ) = max_u γ(μ,u).

The formula follows by the Gaussian pair tail exponent, upper and lower bounds from the finite union of cross pairs, and continuity at the simplex boundary. Γ is strictly positive on admissible μ. We benchmark only this static oracle, not the mean-informed decision rule that could output the answer before sampling. Define

    P_{n,k}(σ) = inf_{consistent A} sup_μ Γ(μ)/E_A(μ).

An exponent zero gives ratio infinity. The infimum permits the algorithm to depend arbitrarily on the known whole σ profile, but not on μ. Supremum may be over all real μ or over [0,1]^n; the results below hold in both domains.

Sort v_1≤...≤v_n (ties arbitrary), and set V_j=Σ_{i≤j}v_i and

    Λ(σ)=Σ_{j=1}^n v_j/V_j.

For m=max(k,n−k)+1, and any m-element subset B, let b_1,...,b_m sort B by variance. Set

    L(B)=Σ_{j=2}^m v_{b_j}/(σ_{b_j}+sqrt(Σ_{i<j}v_{b_i}))².

**Theorem.** For every n,k and σ,

    max_{|B|=m} L(B) ≤ P_{n,k}(σ) ≤ min{ n−1, 16 Λ(σ) },             (1)
    Λ(σ)/12 ≤ P_{n,k}(σ),                                         (2)

and the upper constant 16 improves to 2 for k=1,n−1. For R≥1, let P_{n,k}(R) be the supremum of P_{n,k}(σ) over profiles with max σ_i/min σ_i≤R. Uniformly in n,k,R,

    P_{n,k}(R)=Θ(min{n, log n + log R}).                            (3)

For unrestricted known positive variances, writing P^het_{n,k}=sup_σ P_{n,k}(σ),

    max{k,n−k} ≤ P^het_{n,k} ≤ n−1,
    P^het_{n,1}=P^het_{n,n−1}=n−1.                                 (4)

All constants absolute. Equation (4) is an exact supremum over variance profiles, not an optimal ratio for each individual profile. No exact interior-k endpoint is asserted. For the upper bounds we give algorithms and explicit finite-budget exponential guarantees.

## 2. A pathwise cumulative precision schedule

For a nonempty active set A put V(A)=Σ_{i∈A}v_i. Let T>n (smaller budgets can output any k labels). At each stage sample each remaining i up to a total of

    N_i(A)=ceil((T−n) v_i / (Λ V(A))).                              (5)

Use these actual cumulative prefix means. Active sets only shrink and the targets never decrease. One arm is classified/removed at each nonterminal stage; a remaining bank may be classified en bloc once only one sign is required. The exact count bound is as follows. In any complete deletion order let a be the next weight removed from a remaining total W. Its fractional charge is a/W. Swapping adjacent a≥b changes the sum from b/W+a/(W−b) to a/W+b/(W−a) by

    ab(a−b) / [W(W−a)(W−b)] ≥ 0.

Both denominators are positive when two items remain. Repeated adjacent swaps show that the maximum over orders is the descending-weight order, in which the sum is exactly Λ. For an en-bloc final bank, charge all its weights at their common last remaining total; completing that bank by an arbitrary sequential order can only increase the sum of charges. If the last sampled stage includes the last single removal plus the final unexamined bank, charge that entire last sampled set in one such block. Consequently each actual arm's final pull count is bounded by the ceiling in (5) at its last sampled set, and the sum of the unrounded counts is at most T−n. At most n ceilings add at most n, so the actual count never exceeds T, on every data path. Extra pulls, if desired, can be ignored to use exactly T. This is not an expected or high-probability resource bound.

For any fixed possible active set A, define the random variable X_i(A) as the mean of the first N_i(A) independent samples of arm i, whether the actual algorithm visits A or not. Every such Gaussian mean has variance v_i/N_i(A)≤Λ V(A)/(T−n). This fixed-prefix construction is used only to justify a finite unconditional union over sets. Conditioning on the adaptive active set would in general change the distribution and is not used.

Let u* attain Γ on the true full instance. Before the first incorrect classification, there are p remaining true top labels, with 0<p<|A| at every nonterminal step. For each member i of A define its local gap Δ_i to the opposite boundary in A: for a true top i subtract the largest remaining bottom mean from μ_i, and for a true bottom i subtract μ_i from the smallest remaining true top mean. Put G(A)=max_{i∈A}Δ_i. Each member has an actual opposite-class counterpart in A. The pair constraint for that counterpart in γ(μ,u*) implies

    Γ ≤ u*_i Δ_i²/(2v_i) ≤ u*_i G(A)²/(2v_i).

Summing these inequalities in the form u*_i≥2Γ v_i/G(A)² proves the exact bound

    G(A)² ≥ 2 Γ V(A).                                             (6)

No approximate or local oracle computation is required in the algorithm.

For general k, maintain the remaining number p of top labels required (initially k). Sort the cumulative means descending. With x_{(p)},x_{(p+1)} the corresponding empirical boundary values, give each empirical top i the score x_i−x_{(p+1)}, and each empirical bottom i the score x_{(p)}−x_i. Choose any maximum-score arm; accept it and decrement p if empirically top, otherwise reject it. Remove that one arm. If p=0 or p=|A|, classify the full remaining bank at once. Ties in empirical comparisons may use a fixed label ordering.

If e=max_{i∈A}|X_i(A)−μ_i|, all order statistics differ by at most e (coordinatewise monotonicity of order statistics). The largest empirical score is therefore at least G(A)−2e, since the maximum true score is the maximum of the two opposite-boundary differences involving the largest and smallest true means. A misclassified empirical top has true μ_i≤μ_{(p+1)}, hence score≤2e; similarly a misclassified empirical bottom has score≤2e. Thus every maximizer is correct if e<G(A)/4. On a first mistake at a fixed A, e≥G(A)/4. By the two-sided Gaussian tail and (6), the probability of this deviation event for the fixed set is at most

    2 |A| exp(−(T−n) G(A)²/[32 Λ V(A)])
       ≤ 2 |A| exp(−(T−n) Γ/[16 Λ]).

If previous classifications were all correct then an en-bloc final classification cannot be a first mistake. Taking the unconditional union over all possible fixed active subsets (their true p is determined on any first-mistake event) gives

    p_T ≤ n 2^n exp(−(T−n) Γ/(16 Λ)).                              (7)

The prefactor can be truncated at one. This proves consistency and the positive lower exponential-rate guarantee with no log T loss. It fixes n before T→∞ and does not pretend that the prefactor is good for all finite budgets.

For best-one use (5) with elimination of the smallest empirical arm at every stage until one arm remains. On the first mistaken elimination, the true best b has been removed. At a fixed such A, any chosen largest true-gap challenger i∈A must beat b empirically. Their true gap is G(A), since for k=1 the maximum opposite-boundary gap is the best-minus-worst gap. The independent fixed-prefix mean difference has variance at most 2Λ V(A)/(T−n); the one-sided Gaussian tail and (6) give probability at most exp(−(T−n) Γ/(2Λ)). Union over fixed A gives p_T≤2^n exp(−(T−n) Γ/(2Λ)). Reflect signs for worst-one. Together these establish the Λ upper bounds in (1). Gaussian tails are ordinary independent one-dimensional sample-mean tails; no comparison of coupled reward processes is involved.

## 3. Exact unrestricted-spread endpoint: static upper bound

There is a different, nonadaptive allocation depending on σ only. Set a_i=σ_i^{-1}/Σ_j σ_j^{-1}, and choose

    w_i=(1−a_i)/(n−1).

These are strictly positive and sum to one. For each pair i≠j,

    v_i a_i/(1−a_i)=σ_i/(Σ_{h≠i}1/σ_h) ≤ σ_i σ_j.

Apply the same inequality with i,j reversed, and add v_i+v_j. It follows that

    v_i/w_i+v_j/w_j ≤ (n−1)(σ_i+σ_j)².

For every oracle allocation u the Cauchy inequality gives v_i/u_i+v_j/u_j≥(σ_i+σ_j)²/(u_i+u_j)≥(σ_i+σ_j)². Hence **each** cross-pair exponent under w is at least Γ/(n−1). With T>n use counts ceil((T−n)w_i), total≤T, then return the empirical top k. Ordinary Gaussian tails yield p_T≤k(n−k) exp(−(T−n)Γ/(n−1)). This proves the other upper bound in (1), including k=1,n−1. This reciprocal-share choice is not the standard uniform or equal-precision allocation.

## 4. Lower bound against every adaptive algorithm

### Common-reference change of measure

Fix a positive σ profile. Suppose the worst-case ratio of a consistent A is C<∞ on the specified mean domain. Let x be an admissible reference mean vector. The expected sampling proportions under x along an infinite sequence of budgets have a subsequence converging to some u in the simplex. Fix any other admissible λ with S(λ)≠S(x). At mean x the event that the output equals S(x) has probability tending to one; under λ it has probability at most the error probability. Adaptivity and arbitrary internal randomization are allowed: by the relative-entropy chain rule, the KL divergence of full observation and decision histories is Σ_i E_x[N_i] (x_i−λ_i)²/(2v_i). (If fewer than T samples are used, add arbitrary unused observations; this preserves the output and makes the full proportions sum to one.) Binary data processing yields a lower bound p_x log(1/p_λ)−log 2 on that divergence, where p_x is the reference-correct probability and p_λ the error probability under λ. Divide by T and take the convergent subsequence. By consistency at x and the lower exponent definition, this implies

    Σ_i u_i (x_i−λ_i)²/(2v_i) ≥ E_A(λ) ≥ Γ(λ)/C.                 (8)

A single reference x and a finite family of λ use the same u. No uniformity of convergence over λ is required. If C is infinite the lower bound is automatic.

### Hierarchical hard bank (all k)

Choose any m=max(k,n−k)+1 arms B with increasing σ within B. If k≤n−k, give the remaining k−1 arms a fixed extremely high mean: the top-k output consists of those labels plus the best arm in B. For k>n−k, use sign reflection of the construction with n−k−1 extremely high dummy arms, so the complement of the top-k set is a top-(n−k) answer. It suffices to prove the former case, including B of size n when k=1.

Index B locally by 1,...,m. For an integer M>1 choose the reference x_1=0, x_i=−M^{2i} for each i≥2, and dummy means M^{2m+3}; all are finite and fixed across the alternatives for this M. For each j=2,...,m, define λ^j by changing only x_j to d_j=M^{2j+1}. The top-k set changes only the bank winner from 1 to j; the dummies remain selected. The changed arm's KL from the reference is

    D_j = (d_j + M^{2j})²/(2v_j)=d_j²(1+M^{-1})²/(2v_j).

To lower-bound Γ(λ^j), write h=√(Σ_{i<j}v_i). Fix an arbitrary 0<ε<1 if later arms or dummies exist, or ε=0 if none. Give arm j allocation (1−ε)σ_j/(σ_j+h), and each earlier arm i<j allocation (1−ε)v_i/[h(σ_j+h)]. Their total is 1−ε. All remaining arms split ε positively. Every bank cross-pair between j and an earlier arm i<j has gap at least d_j and reciprocal variance sum exactly (σ_j+h)²/(1−ε), giving exponent ≥(1−ε)d_j²/[2(σ_j+h)²]. Each cross pair involving any later bank arm or a dummy has gap/d_j→∞ as M→∞, with fixed positive weights and fixed variances: later bank arms have x_i≤−M^{2j+2}, and dummies have mean M^{2m+3} (their top cross-pairs all meet losing bank arms). There are finitely many such pairs. Hence, for fixed ε and σ, all such pair exponents eventually exceed the same lower bound. We conclude

    liminf_{M→∞} Γ(λ^j)/D_j ≥ (1−ε) v_j/(σ_j+h)².

This works also for a bounded mean domain [0,1]: for each M use one affine change with positive scale, chosen for the entire finite reference/alternative family, mapping every mean into [0,1]. It preserves the top-k sets and multiplies both Γ and each mean KL by the same squared scale, with σ fixed. Reflection in the complement case can equivalently be done before this affine change. Uniform scaling of every σ similarly preserves the ratio.

For each finite M, (8) gives u_{b_j}≥Γ(λ^j)/(C D_j), so summing over j≥2 and using Σ_i u_i≤1 shows C≥Σ_j Γ(λ^j)/D_j. Let M→∞, then ε→0. This proves C≥L(B), without exchanging the T and M limits: (8) was applied separately to each fixed finite family; the resulting bound no longer contains u. It applies to all algorithms, and then to their infimum. This single-arm alternative geometry generalizes the hierarchical worst-case examples of equal-variance best-one (cited below); the lower bound is on the known full variance profile and also all values of k, not an unknown variance lower bound.

## 5. Profile, spread and unrestricted conclusions

Let c_i=v_i/V_i on the ascending full variance list. Choose B of size m consisting of the m largest c_i (ties arbitrary). Within B each variance prefix sum is no larger than the corresponding original prefix sum. Consequently Λ(B)≥Σ_{i∈B}c_i≥(m/n)Λ≥Λ/2. For every j≥2 in B, (σ_{b_j}+√(Σ_{i<j}v_{b_i}))²≤2Σ_{i≤j}v_{b_i}; therefore L(B)≥(Λ(B)−1)/2. As m≥2 and the second variance is at least the first, Λ(B)≥3/2, so (Λ(B)−1)/2≥Λ(B)/6≥Λ/12. This proves (2). In best-one B is the full set.

Since each term of Λ is at most one, Λ≤n. For j≥2, v_j/V_j≤log(V_j/V_{j−1}), and hence Λ≤1+log(V_n/V_1)≤1+log n+2log R. This proves the upper order in (3). For equal variances, Λ=Σ_{j=1}^n 1/j≥log n. For the other lower, take m'=min(n,1+floor(log_2 R)), set σ_i=2^{i−1} for i≤m', and set the remaining σ_i to σ_{m'}. This has spread ≤R, and for i≤m', v_i/V_i≥3/4. Thus its Λ≥3m'/4. By (2) the larger of these two separate profiles gives the lower order in (3), because max(log n,min(n,1+log R)) is within an absolute factor of min(n,log n+log R). All quantities are finite profiles; no asymptotic constants depend on k.

Finally for fixed n,k use a bank of size m with σ_{b_j}=c^{j−1}; any other dummy variances can be fixed positive. For j≥2, Σ_{i<j}v_{b_i}/v_{b_j}≤1/(c²−1). Therefore every summand of L(B) tends to one as c→∞. Together with the static upper n−1 this proves (4), with exact equality when m=n. The supremum can be approached even with max σ≤1 by rescaling the profile, and with bounded means as in §4. In particular known heterogeneous Gaussian variances can force a linear static-oracle loss, in contrast to the logarithmic homogeneous price: no universal logarithmic rate relative to Γ survives arbitrary known variance heterogeneity. The transition depends on the entire sorted profile, not solely the range; two profiles with the same range can have substantially different Λ.

## 6. Current primary-art comparison and claim boundaries

Primary-source gate (checked 29 December 2026):

- Pahan Dewasurendra, *The Universal Price of Best-Arm Identification*, 2026 preprint, DOI https://doi.org/10.5281/zenodo.21698597 and author manuscript https://github.com/andotheror/universal-best-arm-identification/blob/main/main.tex (current source). Proves a near-sharp log n+O(1) price of universality for **common unit-variance best-one** (Theorems on translated hard family, exact batched-elimination optimum, price sandwich), along with linear price for full-interior Bernoulli and Poisson families. Credit the static-oracle benchmark and equal-variance hierarchy. The equal-variance analysis does not treat arbitrary known Gaussian variance profiles or top-k. Our homogeneous bounds are coarser; we claim no improvement over its homogeneous constants. The present qualitative transition, arbitrary profile characterization and reciprocal-share exact worst-spread endpoint are different claims.
- Motti Goldberger, *Fundamental Limitations of Fixed-Budget Best-Arm Identification*, https://arxiv.org/abs/2607.11635 (July 2026): best-one static-oracle lower with logarithmic price for natural exponential families, homoscedastic Gaussian hard family. Credit this prior hierarchy/qualitative impossibility. Rémy Degenne, *On the Existence of a Complexity in Fixed Budget Bandit Identification*, COLT 2023, https://remydegenne.github.io/papers_html/no_complexity_fb/fixed_budget/sect0001.html, introduced the difficulty-ratio framework and change-of-measure obstruction; Chao Qin's COLT 2022 open problem, https://proceedings.mlr.press/v178/open-problem-qin22a.html, is for the fixed-budget optimum. No claim of solving their general fixed-budget complexity question for other distribution families.
- Lalitha–Kalantari–Ma–Deoras–Kveton, *Fixed-Budget Best-Arm Identification with Heterogeneous Reward Variances*, UAI 2023, https://proceedings.mlr.press/v216/lalitha23a.html and https://arxiv.org/html/2306.07549 , SHVar Theorem 3 and Lemma 1. Credit equal-precision variance-aware sampling. Their one-stage-fresh sequential-halving error bound is governed by minimum gap and total variance: 2 log_2 n times exp(−T Δ_min²/(4 log_2 n Σ_i v_i)). Our actual cumulative schedule differs (worst deletion-order variance charge) and its theorem bounds the true loss against the full instance static oracle, not the minimum-gap expression.
- Balagopalan–Li–Zhao–Nguyen–Daitche–Nassif–Jun, *Fixed Budget is No Harder Than Fixed Confidence in Best-Arm Identification up to Logarithmic Factors*, ICML 2026, https://proceedings.mlr.press/v306/balagopalan26a.html and https://arxiv.org/html/2602.03972v2, §5.1 Corollary 5.2. Their known-heterogeneous-noise guarantee is 3 exp(−T/(4+4 A log T)) with instance-dependent A of order (v_best/Δ_min²+Σ_{i≠best}v_i/Δ_i²) log n. This guarantee alone does not give a positive exponential rate at fixed instance as T→∞. We make an actual exponential-rate statement (7), not a claim that their method has zero actual exponent or weaker finite-budget performance across every instance. Their broader setting includes other problems not treated here.
- The 2022 *Optimality Conditions and Algorithms for Top-K Arm Identification* literature studies the oracle geometry for exponential families and asymptotic sampling rules; the present minimax ratio over all mean vectors is a different benchmark from convergence of empirical proportions to the oracle. Gabillon et al., *Best Arm Identification: A Unified Approach to Fixed Budget and Fixed Confidence* (NeurIPS 2012) introduced gap-based best-m identification including fixed budget and variance information. We do not claim new top-k as a task or new gap-based elimination as a technique.

Searches combined the exact terms fixed-budget, top-k, heteroscedastic/heterogeneous known Gaussian variances, static oracle, universality price, worst-case ratio, variance profile and spread; no equal result for (1)–(4) found in current primary 2025–26 literature or author GitHub. All prior results cited are independently published/preprint primary sources; our proof is self-contained except elementary Gaussian tails and probability relative-entropy chain rule. No reliance on a new paper's validity for the theorem. Fixed n precedes the T limit: the exact rate comparisons are not claims of improved observed wall time, sample cost at every confidence, LLM performance, or GPU speed. The arbitrary-known-variance obstruction is a statistical limitation for the specified model; it does not extend to unknown variance, dependent samples, Bayesian priors, or an algorithm changing the known profile.

## 7. Exact reproduction

The accompanying Python standard-library fixture checks rational count ledgers, finite actual sample-prefix simulations, deterministic first-error certificates, reciprocal-share allocations, and explicit finite hard families with rational certificates for the static-oracle lower bound. It is not a simulation of Gaussian probabilities, a statistical test, or a replacement for the proof. Reproduction instructions and the exact output are in the separate files.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 217,051 exact controls/counters; these finite checks supplement the proof. This is the fixed-dimension, large-budget exponent benchmark with supplied individual variances, distinct from fixed-confidence identification. Further related direct sources: https://arxiv.org/abs/2205.12086 and https://proceedings.neurips.cc/paper/2012/hash/8b0d268963dd0cfb808aac48a549829f-Abstract.html.
