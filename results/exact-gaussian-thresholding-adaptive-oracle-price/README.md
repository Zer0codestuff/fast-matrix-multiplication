# Exact adaptive oracle and exact universal price for Gaussian fixed-budget sign identification

**Candidate theorem, 29 December 2026.** The independent unit-variance Gaussian thresholding bandit, with all signs required correct and a strict fixed sample budget, does not admit a pointwise asymptotic complexity for any number n≥2 of arms. We explicitly determine the optimal pointwise adaptive error exponent, the **exact** minimax multiplicative loss versus that pointwise oracle for every n, and give a simple parameter-free adaptive algorithm attaining it. Even in the subproblem where the learner is told all gaps equal a fixed known value, we determine the exact worst-sign exponential rate. These results settle the open thresholding complexity question in Degenne (COLT 2023, §6) for the full independent Gaussian setting. In addition, the same parameter-free algorithm **matches the static oracle uniformly** for n≤17: thus the static-oracle universal ratio can equal one while the actual adaptive pointwise complexity does not exist. We do not assert the exact static-oracle minimax ratio for larger n. Pure scalar statistical experiments, no unknown-variance, real model, coupling, numerical kernel, or hardware claim.

## 1. Definitions and main results

There are n≥2 arms, each giving independent observations N(μ_i,1), independently across arms. Every μ_i≠0; the known threshold is zero (translate other fixed thresholds). The answer is the full vector sign(μ), not whether some sign is negative, not only one sign, and not a regret objective. An algorithm family A_T with at most T pulls returns n signs. Write

    E_A(μ)=liminf_{T→∞} (−log Pr_μ(A_T≠sign(μ)))/T.

Fix n and the individual true mean vector before taking this limit. A family is consistent if its error tends to zero at every admissible fixed instance, exponentially consistent if E_A(μ)>0 everywhere. The static-proportions empirical-sign oracle has exponent

    Γ_sp(μ)=1/[2 H(μ)],       H(μ)=Σ_i |μ_i|^{−2}.                (1)

Indeed with proportions u, the error is the finite union of individual sign errors of exponents u_i μ_i²/2; the optimum equalizes these. Define the actual pointwise adaptive oracle J(μ) to be the supremum of E_A(μ) among all consistent families, each required to be consistent on the entire admissible model. Define the universal relative loss P_J=inf_A sup_μ J(μ)/E_A(μ), and likewise P_sp with Γ_sp in place of J. Zero exponent gives infinite ratio.

**Theorem A (exact pointwise adaptive oracle).** For every n≥2 and admissible μ,

    J(μ)=min_i μ_i²/2.                                           (2)

The supremum is unchanged if restricted to exponentially consistent families or, more restrictively, families with some finite uniform multiplicative bound on Γ_sp/E_A. In general J is strictly larger than Γ_sp. The oracle in (2) is not a class of algorithms given the correct answer: each target-pattern algorithm in its attaining/approximating family is required to be correct asymptotically on *every* possible sign vector.

**Theorem B (exact universal price and equal-gap minimax exponent).** The optimal multiplicative loss relative to the actual pointwise oracle is

    P_J = (n+1)²/(4n).                                           (3)

The lower bound holds for every possible randomized adaptive algorithm, even if it is told that all magnitudes equal a particular a>0, and the upper bound is attained by a single parameter-free algorithm (defined below) on the whole model. More precisely, for each fixed a>0 and n, the largest achievable worst-sign exponent on the family {−a,+a}^n is

    2 a² n/(n+1)².                                               (4)

The parameter-free algorithm achieves (4) simultaneously at every a and every sign vector of that magnitude. Since (3)>1 for every n≥2, no single consistent (or exponentially consistent, or uniformly Γ_sp-competitive) algorithm attains its class's pointwise oracle on every instance. This is the negative answer to the complexity question, in the precise sense of Degenne's definition, proved directly against the actual pointwise adaptive oracle (2), not inferred from a bound on a different oracle.

**Theorem C (static ratio separation).** For 2≤n≤17,

    P_sp = 1.                                                    (5)

The same algorithm giving (3) attains (5). For n>17 we make no exact static-minimax claim. Accordingly (3) and (5) distinguish uniform competition with a static oracle from existence of a single adaptive complexity; they are not contradictory. The main exact all-n theorem is (2)–(4).

## 2. Exact pointwise oracle: both directions

Fix μ and a consistent algorithm family. Choose a minimum-gap coordinate j and a fixed alternative ν equal to μ except ν_j has the opposite sign and arbitrarily small nonzero magnitude. Under ν, the event that the output equals sign(ν) has probability tending to one. Under μ that event is an error. For any T the KL from the history law at ν to the history law at μ is, by the relative-entropy chain rule and the identical conditional policy kernels, E_ν[N_j] (ν_j−μ_j)²/2≤T(ν_j−μ_j)²/2. Binary data processing lower-bounds the same KL by p log(1/error_μ)−log 2, where p is the ν-correct probability. Divide by T, use p→1, and then let ν_j approach zero from the opposite side. We obtain E_A(μ)≤μ_j²/2. This also upper-bounds the limsup error exponent. Appending ignored samples, if necessary, does not affect the argument.

For the converse, choose a fixed target sign pattern d (it will be the signs of the instance at which we compare the pointwise oracle). For fixed ε∈(0,1), draw floor(εT/n) independent pilot samples from each arm. Form the pilot sign vector b. If b=d, output d; otherwise choose a deterministic coordinate j where b_j≠d_j, and use all remaining budget for a **fresh** independent sample mean of arm j. If that mean confirms b_j output b, and otherwise output d. (Any remaining budget when b=d is ignored.)

On an arbitrary fixed μ, if the full pilot is correct and sign(μ)=d, the answer is correct. If the full pilot is correct and sign(μ)≠d, the selected j has actual sign b_j, and the fresh confirmation is correct except with its Gaussian sign tail. Thus the family is exponentially consistent, with E_A(μ)≥min(ε/n,1−ε) min_i μ_i²/2. This rate bound is uniformly a positive factor of Γ_sp(μ), since J(μ)≥Γ_sp(μ). In particular all these families belong to the stated more restrictive class.

At any μ with sign pattern d, an erroneous answer requires a chosen mismatch and its fresh confirmation to be wrong. Condition on the pilot and selected label; the remaining independent samples have their ordinary distribution. The conditional probability of false confirmation is at most exp(−(1−ε)T min_i μ_i²/2). No union over signs or assumption about the pilot's likelihood is needed. Hence E_A(μ)≥(1−ε)min_i μ_i²/2. As ε↓0 this proves equality of the pointwise suprema for all three classes in (2). For the consistency-only class one can also take ε=ε_T→0 with ε_T T→∞ to attain the pointwise rate exactly, while remaining consistent everywhere. We make no assertion that a single ε_T→0 family is exponentially consistent at every other instance; the supremum for the exponentially consistent class needs only fixed positive ε approaching zero across families.

This simple target-pattern verification shows why a pointwise adaptive oracle can be genuinely better in the exponent than its static counterpart. It does not construct an algorithm knowing the answer at its unknown actual instance.

## 3. A parameter-free absolute-record allocation and its deterministic energy bound

For each arm keep its cumulative sum S_i(m) after m observations and historical absolute record

    B_i(m)=max_{0≤r≤m}|S_i(r)|, S_i(0)=0.

Initialize by taking one observation from each arm (for T<n use any decision). Thereafter always sample an arm with the smallest current B_i; ties use a fixed label ordering. At the budget output the sign of each **current full cumulative sum**, not the sign when its absolute record was attained. This distinction is essential. The algorithm is anytime, does not use a, true gaps, any target patterns, or any complexity prior. It returns all signs and uses exactly the supplied budget if stopped at T.

### 3.1. Deterministic path certificate at the scale of T

Reflect the sign of each true μ_i in the analysis, so each actual drift is positive; the sampling decisions are unchanged because the records are absolute. Write the positive drift after this reflection as μ_i>0. A wrong empirical sign then means the reflected terminal sum is nonpositive. Pre-generate independent length-T observation sequences for all n arms. Let b_T=T^{2/3}. The event that any of these nT observations has absolute value >b_T has probability superexponentially small in T (n and μ fixed) by the ordinary Gaussian tail and finite union. On its complement, every actual observation magnitude is ≤b_T.

For any good data path at T, let N_i be final counts, let B=min_i B_i(N_i) be the smallest final absolute record, and β_T=B/T. All records are nondecreasing. At the time each arm was last sampled after initialization its previous record was the overall minimum then, hence no greater than B. For an arm sampled only in initialization the previous record was zero, with the same bound. Therefore

    |S_i(N_i)| ≤ B + b_T for every i.

Every arm has a prefix r_i≤N_i with |S_i(r_i)|≥B; choose one (any deterministic choice is valid), and if B=0 choose any nonempty prefix. On a wrong-answer path choose a wrong label j. Its reflected terminal sum is ≤0, and it has reached an absolute value at least B along its own prefix.

For every such fixed tuple of counts and prefix lengths define the data energy

    C_T = (1/(2T)) Σ_i [ (S_i(r_i)−μ_i r_i)²/r_i
                     + (S_i(N_i)−S_i(r_i)−μ_i(N_i−r_i))²/(N_i−r_i) ].

The second term is zero when N_i=r_i (then the increment is zero). The lower bound below is a deterministic statement about any good wrong-answer data paths, not a conditional distribution result. On any sequence of such paths with C_T bounded, pass to a subsequence so β_T→β≥0, final fractions t_i=N_i/T converge (Σt_i=1), and hitting fractions r_i/T and normalized hitting and terminal sums converge. These variables are bounded: an increment of length m has deviation magnitude at most sqrt(2T C_T m), and the fixed mean is bounded; use the hitting |S_i(r_i)|≥B to bound β_T. When a limiting interval has length zero its normalized increment is zero by this same energy bound. The quadratic-energy terms are lower semicontinuous in interval lengths/values with the zero-length convention (only positive intervals contribute); the argument below applies to the liminf of C_T.

If β=0, all terminal sums/T tend to zero. Combining prefix and suffix quadratic energies gives the terminal quadratic energy by Cauchy. Summing over positive t_i shows liminf C_T≥(1/2)Σ μ_i² t_i≥J(μ). No lower bound is needed for arms of limiting zero sample fraction.

If β>0, every limiting hitting and final fraction is positive (hitting magnitude≥β with bounded energy cannot occur at a vanishing fraction). Each terminal normalized sum has absolute value≤β. Every nonwrong arm i obeys the lower bound

    E_i ≥ (μ_i t_i−β)²/(2t_i).                                    (6)

For μ_i t_i≥β, use terminal sum≤β and the Cauchy terminal energy bound. If μ_i t_i<β, use its hitting prefix of absolute magnitude≥β at fraction r≤t_i. The least possible energy of that prefix is (β−μ_i r)²/(2r), which is decreasing in r up to β/μ_i and so at least the right side of (6). A negative hitting value only increases that lower bound. This proof includes nonwrong arms whose empirical terminal means could be near zero.

For the wrong arm j, denote its terminal normalized value by −w with w≥0, its limiting total fraction t, and its drift by μ>0. The path has an intermediate prefix value of absolute magnitude at least β. The absolute total variation over the two prefix/suffix increments is at least β+|β−w|: for a negative excursion of magnitude c≥β it is c+|c−w|≥β+|β−w|, and for a positive excursion at least 2β+w. Cauchy gives the sum of squared normalized increments divided by their fractions at least (β+|β−w|)²/t. Expanding the quadratic energies around the drift, the telescoping cross term is −2μ times the terminal value (=+2μw). Therefore the wrong-arm energy is bounded below by

    E_j ≥ [μ² t + 2 μ w + (β+|β−w|)²/t]/2.                     (7)

This uses the actual chronological excursion and return to a wrong terminal sign; keeping only maximal prefix deviation or terminal empirical mean alone loses the result. Zero-length suffix at a terminal excursion is included directly by the same Cauchy inequality.

Put y_i=μ_i t_i/β>0, so Σ y_i/μ_i=1/β. Minimizing (7) over w≥0, with w/β=u, gives

    f_-(y)=min_{u≥0} [y+2u+(1+|1−u|)²/y]
          = y+2+1/y          if 0<y≤1,
            4                if 1≤y≤2,
            y+4/y            if y≥2.                            (8)

For u≥1 the minimum is at 1; for u∈[0,1] the stationary point is u=2−y clipped to that interval. Let f_+(y)=y−2+1/y for y>0. Equations (6)–(8) imply the deterministic limiting bound

    liminf C_T ≥ (β/2) [ μ_j f_-(y_j)+Σ_{i≠j} μ_i f_+(y_i) ].    (9)

All f values are nonnegative. The minimum over limiting paths was not assumed attained; the compactness/subsequence argument gives the same lower bound for every sequence of bounded-energy good wrong-answer paths. Unbounded-energy sequences satisfy all subsequent finite lower bounds automatically.

### 3.2. Exact universal upper guarantee

For any 0≤λ<1, elementary one-variable minimization gives

    min_{y>0} [f_+(y)−λ y] = 2√(1−λ)−2,
    min_{y>0} [f_-(y)−λ y] = 4√(1−λ).                           (10)

The latter minimum is on y≥2 at y=2/√(1−λ); the smaller-y pieces give values ≥4−2λ or ≥4−λ, no smaller by the concavity inequality √(1−λ)≤1−λ/2. The former follows from (1−λ)y+1/y≥2√(1−λ). Let

    λ_n = 4n/(n+1)².

Then 2(n+1)√(1−λ_n)−2(n−1)=0. Thus the sum of one f_- and n−1 f_+ values is at least λ_n Σ_i y_i, for all positive y_i, exactly. In (9) bound each nonnegative term's μ_i below by μ_min; also Σ_i y_i ≥ μ_min Σ_i y_i/μ_i=μ_min/β. It follows

    liminf C_T ≥ λ_n μ_min²/2 = λ_n J(μ).                        (11)

The β=0 case already gave the stronger J bound.

### 3.3. From deterministic certificate to a Gaussian exponential bound

For every fixed integer tuple (N_i,r_i) with 1≤r_i≤N_i≤T and Σ N_i=T, the independent pre-generated prefix and suffix centered increments divided by the square roots of their positive lengths are independent standard normals. Thus 2T C_T for that tuple is chi-square of at most 2n degrees of freedom. This fact is applied **unconditionally to each fixed tuple**. It is not asserted that the adaptively picked tuple has a conditional Gaussian distribution.

The deterministic subsequence argument proves: for every fixed η>0 and μ, sufficiently large T, every good wrong-answer path has a tuple with C_T≥λ_n J(μ)−η. (Otherwise select a violating sequence of such paths of bounded energy and apply the preceding compactness/limit argument, then obtain a contradiction.) For a fixed tuple, Markov's inequality and the elementary Gaussian moment generating function for squared normals, with parameter (1−1/T)/2 for the chi-square, give tail at most T^n exp(−(T−1)(λ_n J−η)). There are at most (T+1)^{2n} tuples. Union bound, add the superexponentially small increment event, let T→∞ then η↓0, and conclude rigorously

    E_record(μ) ≥ λ_n J(μ) = 2n μ_min²/(n+1)².                  (12)

This gives exponential consistency and the universal upper bound (3), including arbitrary heterogeneous mean magnitudes. Also E_record≥λ_n Γ_sp so the family is uniformly Γ_sp-competitive. We do not claim a finite threshold T_0 uniform over μ or a dimension-free finite-budget prefactor from this asymptotic compactness proof.

## 4. Matching chronological lower against all adaptive algorithms

Fix a>0. Give each sign pattern e∈{−1,+1}^n probability 2^{−n}; the actual models are independent scalar Gaussians of means e_i a, variance one. Even a policy told a in advance is allowed. Append any unused observations and ignore them for the output, so the history contains exactly T samples. Let P_0 be the auxiliary zero-mean history law (it need not be an admissible sign instance). For any such adaptive randomized policy, its conditional action kernels (including internal randomness and final output) are unchanged across models, so the likelihood ratio of the e model to P_0 is

    exp(a Σ_i e_i S_i − a² T/2),

where S_i is the full cumulative sum including any ignored samples. For any observed sums and any output sign vector, removing that one vector from the sum of likelihood terms leaves a term of at least the **second-largest** score. Among the 2^n scores Σ_i e_i S_i, that second-largest score is

    V(S)=Σ_i |S_i| − 2 min_i |S_i|.

This holds also in case of ties. Thus the prior-average error probability satisfies the exact finite-budget lower bound

    p_av ≥ 2^{−n} exp(−a²T/2) E_0 exp(a V(S)).                    (13)

The main step is to bound this exponential moment from below **for every adaptive policy**. Construct a second auxiliary history law Q, keeping the very same policy kernels, and changing only scalar conditional Gaussian means as follows. Fix h>0 and τ=floor(nT/(n+1)). Every observation in the first τ steps has conditional mean +h and variance one. At that time choose j with the smallest actual sampling count m among the n arms (ties fixed, m≤τ/n). During the remaining steps give every non-j observation conditional mean +h; for the first m subsequent observations of j give conditional mean −h, and for any further observations of j mean zero. These scalar conditional means depend only on earlier choices/counts; this is a mathematical auxiliary law in the entropy proof, not an actual nonstationary input family or a coupled comparison of actual input reward streams. Its chain-rule relative entropy to P_0 is at most T h²/2 (each differing conditional scalar normal has KL≤h²/2).

Let D_i be the sum of these specified drifts for the actual counts along a Q history; all D_i are nonnegative. Let M'=T−τ and q be the number of late pulls of j. If q≤m, then D_j=h(m−q), Σ_i D_i=h(T−2q); hence

    V(D)=Σ D−2 min D ≥ Σ D−2D_j=h(T−2m) ≥ hT(n−1)/(n+1).

If q>m, then D_j=0 and Σ D≥h(τ−m), so

    V(D)≥hτ(n−1)/n ≥ hT(n−1)/(n+1)−h.

This is a deterministic count identity for **every** trajectory of the policy, no concentration or allocation assumptions. The residual S_i−D_i is the sum of martingale differences with unit conditional variance on the predictable pulls of arm i; its second moment is E_Q N_i. Thus E_Q Σ_i |S_i−D_i|≤Σ√(E_Q N_i)≤√(nT). The function V changes by at most 3Σ |S_i−D_i| (absolute sum and minimum are individually Lipschitz). Put c_n=(n−1)/(n+1). We have

    E_Q V(S) ≥ h c_n T − h − 3√(nT).

All conditional Gaussian laws have positive densities and the same policy kernels. Jensen's change-of-measure inequality (relative entropy variational bound) now gives

    log E_0 exp(a V) ≥ a E_Q V − D(Q||P_0)
                      ≥ (a h c_n−h²/2)T−a h−3a√(nT).

Choose h=a c_n to optimize the right side. Substitution into (13) yields, uniformly over every adaptive policy, including all randomization and T-dependent decisions,

    p_av ≥ 2^{−n} exp(−[a²/2 (1−c_n²)]T−a² c_n−3a√(nT)).        (14)

Here 1−c_n²=4n/(n+1)²=λ_n. The prior has a fixed finite set of signs, independent of T. At each budget some sign model has error≥average, and at least one sign recurs along infinitely many budgets. Its lower error exponent is therefore at most λ_n a²/2=2a²n/(n+1)². This establishes the lower bound equal to (12) in the worst case, and the exact fixed-magnitude minimax exponent (4), without requiring even consistency of the competing algorithms.

Our upper algorithm is sign-reflection symmetric: under reflection of any subset of arms, absolute records and label tie decisions are identical and output signs reflect accordingly. Thus at equal magnitudes its error probabilities are identical for all sign vectors. Combined with (12) and (14), its lower exponent on each equal-magnitude instance is exactly the value in (4), not merely a guarantee on some of them. The lower even permits the competing learner to know a; the upper does not use it.

## 5. Consequences: no complexity, exact static price in a nontrivial range

By §2 the actual oracle of consistent and exponentially consistent classes is J; by §§3–4 its smallest attainable maximal difficulty ratio is exactly 1/λ_n=(n+1)²/(4n), and the parameter-free algorithm attains it. It is strictly greater than 1 for every n≥2, including n=2 (9/8). Hence a single pointwise-optimal consistent algorithm cannot exist, and the same is true for the exponentially consistent class and the uniformly static-competitive class (all target-pattern verifiers at constant positive ε and the record algorithm lie in them). This resolves the Gaussian thresholding case of the pointwise-complexity question directly. No assumption that the static oracle is an adaptive pointwise lower bound is used; in fact (2) disproves that equality of oracle difficulties.

For comparison we can derive a sharp static-oracle guarantee for a nontrivial range of n from the stronger path formula (9). Let p_i=1/(H μ_i²)>0, Σp_i=1. It suffices to show

    Σ_i [f_i(y_i)−p_i y_i]/√p_i ≥ 0,

where f_j=f_- and all others f_+, since multiplying by β/(2√H) gives (9)'s lower bound minus 1/(2H) using Σ y_i/μ_i=1/β. By (10), the minimum is bounded below by

    4√((1−p_j)/p_j) − Σ_{i≠j} 2√p_i/(1+√(1−p_i)).             (15)

Each i≠j obeys 1−p_i≥p_j. Cauchy gives

    Σ_{i≠j} 2√p_i/(1+√(1−p_i))
       ≤ 2√((n−1)(1−p_j))/(1+√p_j).

This is no larger than the first term of (15) whenever √(n−1)≤2(1+√p_j)/√p_j. The right side is ≥4 for 0<p_j<1, hence the condition holds uniformly for n≤17. For β=0 we already have J≥Γ_sp. The same compactness and Gaussian union proof of §3.3 therefore yields E_record(μ)≥Γ_sp(μ) for every μ if n≤17.

For the reverse minimax static lower 1 (all n), an elementary common-reference example suffices. For each d>0 small, let the reference means be x_1=d², all other means 1, and let the alternative change only arm 1 to −d. By the same chain-rule/data-processing proof as §2, consistency at this reference imposes E_A(alternative)≤(d²+d)²/2. Its static oracle exponent is d²/[2(1+(n−1)d²)]. Thus the ratio Γ_sp/E_A at that alternative is at least 1/[(1+d)²(1+(n−1)d²)]→1 as d→0. This separate finite-family/instance application of KL does not exchange the T and d limits. Hence any consistent algorithm has supremal ratio≥1. This proves (5). For unrestricted families without consistency the lower is also immediate if they fail consistency somewhere (exponent zero).

This finite-n static comparison is optional to the all-n main theorem; it illustrates concretely why the actual adaptive pointwise oracle matters. Neither an exact static price for all n nor an exact individual exponent on arbitrary heterogeneous mean magnitudes is asserted. The two exact quantities (2) and (3), and the known-equal-gap minimax rate (4), are the full all-n results.

## 6. Current primary-art gate and boundaries

Checked 29 December 2026: Gaussian thresholding fixed-budget complexity, exact adaptive pointwise oracle, exact worst-sign rate even for known equal magnitudes, cumulative-sum balancing and historical record allocation, adaptive large-deviation lower, 2025–26 arXiv and author GitHub. No equal theorem found in the direct primary literature. Relevant comparators:

- Rémy Degenne, *On the Existence of a Complexity in Fixed Budget Bandit Identification*, COLT 2023, https://proceedings.mlr.press/v195/degenne23a.html and https://arxiv.org/html/2303.09468v2, §1.2 defines pointwise oracle difficulty and complexity, §4.2 Thm7 gives the global static-oracle lower 1 for piecewise-linear Gaussian tasks, §5.2 handles Gaussian best-arm with two arms (a different answer function), and **§6 explicitly states the thresholding complexity question remains open**. It notes only an absolute-constant static-oracle guarantee of APT. We solve the actual pointwise oracle and directly prove an exact universal loss >1 against it, rather than relying on any inference from only a global static ratio. The positivity task in that paper asks whether all arms are above a threshold (a different, binary answer), for which it proves price n.
- Andrea Locatelli, Maurilio Gutzeit, Alexandra Carpentier, *An optimal algorithm for the Thresholding Bandit Problem*, ICML 2016, https://proceedings.mlr.press/v48/locatelli16.html and https://proceedings.mlr.press/v48/locatelli16.pdf , Theorems 1–2: thresholding fixed-budget guarantees optimal in order on bounded inverse-gap-squared complexity, with lower exponents involving 3T/H even for disclosed gap magnitudes, and the APT rule minimizing number of pulls times squared empirical gap. No exact optimal equal-gap exponent or exact adaptive pointwise oracle there. Our algorithm instead balances the **historical maximum absolute raw cumulative sum**, and outputs the *current* sign; the path excursion cost, not the APT squared-gap analysis, is essential.
- Reda Ouhamma, Rémy Degenne, Pierre Gaillard, Vianney Perchet, *Online Sign Identification: Minimization of the Number of Errors in Thresholding Bandits*, NeurIPS 2021, https://arxiv.org/abs/2110.09133 and https://proceedings.neurips.cc/paper_files/paper/2021/hash/bb3ea2b28c563b1fd6bc89a32ff4d14b-Abstract.html . Their broad index-based family includes APT and LSA/FWT with refined constant-factor guarantees against static allocations, and impressive empirical adaptive gains. Their finite-sample separable weighted error loss differs in formulation (for fixed n, expected number vs probability of any error have the same normalized asymptotic exponent). They explicitly discuss that the exact exponent gap remains. We do not claim empirical superiority; our proof gives the exact adaptive pointwise benchmark, exact minimax exponent on known-equal-gap instances, and exact universal price relative to the pointwise adaptive benchmark for every n. No claim that all-n static ratio is resolved by our result.
- Pahan Dewasurendra, *The Universal Price of Best-Arm Identification*, 2026, https://github.com/andotheror/universal-best-arm-identification/blob/main/main.tex , and Motti Goldberger, *Fundamental Limitations of Fixed-Budget Best-Arm Identification*, July 2026, https://arxiv.org/abs/2607.11635 , quantify static-oracle loss or strict impossibility for best-one selection (one answer, relative ordering), not the all-sign threshold question. Jie Bian and Vincent Tan, *Asymptotically Optimal Linear Best Feasible Arm Identification with Fixed Budget*, 2025, https://proceedings.mlr.press/v286/bian25a.html , and the 2026 posterior-success problem https://arxiv.org/abs/2610.20997 are different feasible-arm/posterior decision problems.
- Fixed-confidence threshold testing and multi-arm sign estimation do not impose the fixed T budget here. No claim is made for those formulations or non-Gaussian observation families.

All mathematical comparisons fix n before T→∞. The lower-bound auxiliary law Q uses only the ordinary scalar conditional Gaussian density and chain-rule relative entropy; no actual nonstationary reward model is assumed, no external Gaussian coupling or variance-estimation method is used, and no policy access beyond observation histories is required. The exact fixture is rational structural verification, not simulation of probability or hardware performance. See reproduce.sh for literal replay.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 940,263 exact controls/counters; these finite checks supplement the proof. The all-sign pointwise-oracle exponent and exact universal loss relative to it hold for every n≥2; the static harmonic ratio-one assertion is restricted to n≤17. The lower uses a mathematical auxiliary history law, not altered physical input samples.
