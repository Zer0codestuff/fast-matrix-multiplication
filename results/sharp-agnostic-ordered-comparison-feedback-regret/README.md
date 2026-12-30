# The agnostic price of ordinal comparison feedback: a fourth-root alphabet exponent and a two-thirds horizon transition

## 1. Main result and scope

Consider adversarial online multiclass classification against a nonempty class H⊂[K]^X, K≥2, X nonempty. The learner sees x_t, predicts one ordered label a_t, incurs 1[a_t≠y_t] and receives exactly sign(y_t−a_t), including equality. Its regret is its mistakes minus the minimum mistakes of one fixed comparator h∈H on the entire sequence. The input sequence is fixed obliviously, before the learner randomizes. No access to the actual y_t on a miss. Write d=Ldim(H) for ordinary multiclass Littlestone dimension, and R(d,K,T) for the supremum of minimax expected regret over classes of rank d (allow any X).

For 1≤d≤T and finite K≥2, let B=d log(e K T/d). With universal constants c,C>0, we prove

    c min{T, K^{1/4} sqrt(d T), d^{1/3} T^{2/3}}
      ≤ R(d,K,T)
      ≤ C min{T, K^{1/4} sqrt(T B), T^{2/3} B^{1/3}}.       (1)

Thus the minimax power law, up to logarithmic factors, has a **fourth-root**, not square-root, label dependence until K≈(T/d)^{2/3}, and a **two-thirds** horizon exponent thereafter. In addition a realizable input gives lower bound c min(T,d log K), relevant if the alphabet itself is exponential. Rank zero admits zero regret; d≥T has worst-case Θ(T). The upper is per class, not only a worst-class bound. The lower uses only rank-one star classes and products of independent such classes, with explicitly specified *i.i.d.* input distributions within blocks, so applies to the oblivious adversary. This is additive regret, not a constant-factor bound on total mistakes or on comparator error count.

**Prior and separation.** The ordered ternary feedback model is directly proposed by Filmus–Hanneke–Mehalel–Moran, [Bandit-Feedback Online Multiclass Classification, NeurIPS 2024, arXiv:2402.07453v1 §9.2](https://arxiv.org/html/2402.07453v1#S9.SS2). The distinct correctness-only bandit model was sharply characterized for finite classes by [Erez–Cohen–Koren–Mansour–Moran, COLT 2024, arXiv:2405.10027v1](https://arxiv.org/html/2405.10027v1#S4); their paper's §4 and Appendix B introduce a sparse star lower bound, which we explicitly credit. The star mechanism here is different in its quantitative local mass construction: a strong default label plus a *localized redistribution* within a consecutive interval of the ordered alphabet. It conceals CDF jumps outside that interval, producing a different exploration rate and exponent. Full-information comparison is [Ashkezari–Ben-David, arXiv:2610.32339](https://arxiv.org/abs/2610.32339), optimal multiclass regret, without partial comparison feedback. [Meister–Nietert, ALT 2021](https://proceedings.mlr.press/v132/meister21a.html) estimates statistics from threshold queries, not regret against varying concept labels. [Erez et al., COLT 2026](https://proceedings.mlr.press/v336/erez26a.html) is stochastic PAC with correctness-only rewards. Current direct searches through Dec 30 2026 for comparison/ordinal feedback, online multiclass regret, modes, partial monitoring, and GitHub did not find an equal-scope theorem. This is an abstract finite-alphabet learning result, not a practical model-optimization, preference, or hardware benchmark. We do not claim adaptive-adversary regret, computational efficiency, or removal of the logarithmic terms.

## 2. Information of one ordered comparison

We use natural logarithms for information. Let J,Y have any joint law on [K]. J is a comparator's current prediction, not observed by the learner. Write p_j=Pr(J=j), q_j=Pr(Y=j), μ_j=Pr(Y=j|J=j) (ignore p_j=0), M=max_a q_a, α=Pr(Y=J), δ=α−M. For a queried action a let I_a=I(J; sign(Y−a)). KL convexity or data processing for the equality indicator and the elementary Bernoulli bound

    KL(Bern(u)||Bern(v)) ≥ (u−v)^2/(2u),  u≥v,

give, for μ_j≥q_j,

    I_j ≥ p_j (μ_j−q_j)^2/(2 μ_j).                          (2)

The elementary bound follows by integrating the second derivative 1/[s(1−s)]≥1/u from s=v to u, and extends by limits. Terms with zero numerator can be taken as zero.

**CDF spreading lemma.** For s_j=(μ_j−q_j)_+, we have

    Σ_a q_a I_a ≥ (1/32) Σ_j p_j s_j^3.                    (3)

Proof: fix j and condition on J=j; let F be the marginal CDF of Y and G the conditional CDF. The discrepancy right after j minus the discrepancy just before j equals s_j if positive. Hence either G(j)−F(j)≥s_j/2 or G(j−1)−F(j−1)≤−s_j/2. In the first case, the q mass strictly to the right of j is at least s_j/2. Scan right until including q mass at least s_j/4; for every label a included, before including its atom the accumulated q mass is <s_j/4. Thus G(a−1)−F(a−1)≥s_j/4. This conclusion includes the last possibly large atom. In the second case scan left symmetrically, now using G(a)−F(a)≤−s_j/4. The comparison signal at a reveals both events Y<a and Y≤a, so data processing and binary Pinsker bound the conditional signal KL below by 2(s_j/4)^2 on a set of q weight ≥s_j/4. Sum over j with weights p_j to obtain (3). The proof does not assume q has small atoms or positive density. It is the ordered structure crucially absent from generic bandit feedback.

## 3. Fourth-root information frontier

For δ≤0, predicting a mode of q has nonpositive expected regret against J. Suppose δ>0. We construct a distribution of queried actions A independent of (J,Y), conditional on the available history, such that

    E[1[Y=J]−1[Y=A]] ≤ 2δ,
    I(J;sign(Y−A)|A) ≥ c₀ max{δ³, δ²/sqrt(K)}.            (4)

All distributions below are fully specified by the current joint law. A mixture with a mode of q has additional expected regret above δ equal to the expected gap M−q_A. We use (2), (3) and only elementary splittings.

Write a_j=(μ_j−M)_+, g_j=M−q_j≥0. Then Σ p_j a_j≥δ, and on a_j>0 the positive difference s_j equals a_j+g_j.

**Case δ≥M.** Either sample A according to q or uniformly on [K]; both add regret at most M, so total ≤2δ. The first gives information ≥cδ³ by (3) and Jensen (Σp_j s_j≥δ). For the second, indices with a_j≥M/2 contribute at least δ/2 to Σp_j a_j. On those with a_j>0, s_j≥a_j and μ_j=M+a_j≤3a_j; (2) gives I_uniform≥cδ/K. The stronger choice has information ≥c max(δ³,δ²/sqrt K): if δ≥1/sqrt K use the first, else δ/K≥δ²/sqrt K. Both also meet δ³ through taking the maximum.

**Case 0<δ<M, low-label surplus.** Suppose Σ_{j:q_j<M/2} p_j a_j≥δ/2. For these positive-surplus indices g_j≥M/2, so s_j³≥(M/2)^2 a_j. By (3), sampling q yields information ≥c M²δ. Also s_j=μ_j−q_j≥μ_j/2, so s_j²/μ_j≥a_j/4; uniform sampling gives I_uniform≥cδ/K. Mix either exploration distribution with probability γ=δ/M and the mode otherwise. Additional regret≤δ. Their information lower bounds are respectively cδ² M and cδ²/(KM). The maximum dominates cδ³ (M≥δ) and cδ²/sqrt K by the geometric-mean inequality.

**Case 0<δ<M, heavy-label surplus.** The complementary case has Σ_{q_j≥M/2}p_j a_j≥δ/2. Discard a_j<δ/4, retaining surplus ≥δ/4. For each action j set exploration mass q_j γ_j with γ_j=min(1,δ/g_j) (γ_j=1 when g_j=0), and place all remaining mass on the mode. These masses sum to at most one, additional regret≤Σ q_j γ_j g_j≤δ, and the signal information is at least Σ q_j γ_j I_j. On retained indices, q_j≥M/2, a_j≥δ/4. The quantity

    M γ_j (g_j+a_j)^2/(M+a_j)

is at least δ a_j/8. To see it when a_j≤M, replace the denominator by 2M, then if g_j≤δ use a_j²≥δ a_j/4, and if g_j>δ use (g_j+a_j)^2≥4g_j a_j. With a_j≥M, replace denominator by 2a_j; γ_j M≥δ, since g_j≤M. Thus the quantity is ≥δ a_j/8 in all cases. With (2), summing gives ≥cδ², which dominates both requirements of (4).

If several constructions apply, choose the one with greatest actual conditional information; all have the necessary regret bound. Constants can uniformly be replaced by c₀=2^{-16}. This proves (4). In particular there is no generic assumption that conditional gains or losses are dense, and no importance weight of an unobserved one-hot label is estimated.

## 4. General concept class upper bound by causal comparator coding

First fix any finite-support prior on complete length-T input sequences, independent of learner randomness. For each sequence choose one comparator h* maximizing the number of hits. Even an infinite H has an attained maximum because there are only finitely many distinct label vectors on that sequence. Fix a choice on every prior support point.

At each round condition on the past contexts, actions and feedback, and current context. Use the resulting joint law of (J=h*(x_t),Y=y_t), and act by §3. Draw the proposed action independently given that history. Let I_t denote the conditional I(J;sign(Y−A)|A) of the action distribution. Negative δ rounds can only help regret. On positive δ rounds, (4) gives expected regret ≤2δ≤C min(K^{1/4} I_t^{1/2}, I_t^{1/3}). (On other rounds use zero instead of the nonpositive regret upper.)

A standard fixed comparator entropy would depend on log|H|, even infinite. We instead use a finite causal code E for the comparator's prediction sequence. Simulate deterministic ordinary multiclass SOA on the realized context sequence with the true *comparator* labels, not actual y_t. It makes at most d errors, since its version always contains h*. Record the set of its mistake times and the actual comparator labels at those times. Given this code and past/current contexts, recursively simulate SOA from scratch, revealing the comparator label at a recorded error and using the SOA prediction otherwise. Hence J_t is a deterministic function of E and x_1,…,x_t. The code alphabet cardinality is at most Σ_{i≤d} binom(T,i)K^i. For 1≤d≤T, its entropy is at most B=d log(eKT/d), by the binomial generating-function estimate used in sequential counting.

By data processing, for every realized conditioning history, the signal mutual information about J_t is at most that about E. Adding contexts and actions to the public history can only increase the total information gained about E, so successive feedback terms telescope in entropy:

    Σ_t E I_t ≤ Σ_t I(E; feedback_t | past, x_t,A_t) ≤ H(E) ≤ B.

Here on the left I_t is the conditional information averaging over A_t; on the right mutual informations are unconditional functions of the listed random variables. The code does not have to be exposed to the learner. Oblivious sequence sampling fixes E before the learner acts; the entropy argument is valid regardless of correlations between its different code positions and disclosures of contexts. By Hölder/Jensen,

    E regret ≤ C min(K^{1/4} sqrt(T B), T^{2/3} B^{1/3}).

This holds for every finite-support prior, with the Bayesian strategy allowed to depend on that prior. For arbitrary instance space X and finite K convert to a single minimax learner as follows. Its behavioral strategy space is the product of compact K-simplexes over all possible public histories and current contexts up to T, with product topology. For one fixed input sequence, the expected loss is a continuous function of finitely many strategy coordinates (at most the finite action tree for that sequence). For any finite subset of sequences, finite zero-sum minimax gives a learner satisfying all their expected regret inequalities, since we proved the Bayesian bound for every distribution on that finite subset. One can equivalently use distributions over deterministic finite action policies and their behavioral realizations by conditioning on past actions; there is perfect recall. All constraint sets are closed and have the finite intersection property. Compactness yields a strategy satisfying them for *all* oblivious sequences. The trivial T bound is always available. This proves the claimed upper for arbitrary H, even infinite X. It asserts no oracle efficiency and no adaptive-adversary regret.

## 5. Matching lower: localized spike in a star class

Here we give the full power-law lower including the alphabet transition. Let k=K−1, labels 0,1,…,k. For sufficiently large k (a fixed absolute threshold; small k handled below) choose a real number M with 4/k≤M≤1/128. Set v=(1−M)/k, so v≤M/4. Baseline labels: probability M at default label 0, probability v at each nonzero label. All contexts x are iid uniform in [C], for an integer C to be chosen. The star class includes h₀ identically zero and h_{x,j} for every context x and j in the central interval of integer labels J=[ceil(k/4),floor(k/2)]; each is identically zero except value j at x. This class has multiclass Ldim=1, because at any context every nonzero-label version is a singleton, while at least two labels occur.

For alternative hidden pair (x,j), change only the conditional label distribution at context x: add 2M at j and remove 2M/L from each of j+1,…,j+L, with L=ceil(4M/v). All probabilities are positive, each removed atom remains ≥v/2, and the modified interval lies well inside [k/4,3k/4] for sufficiently large k. Its total mass is unchanged, and label 0 still has probability M. The best comparator for expected hit count is h_{x,j}; at x its hit probability is v+2M≥2M and all other labels have hit probability≤M. Outside x, h₀'s labeling is optimal. We lower bound actual expected hindsight regret by regret to this fixed h_{x,j} (under baseline use h₀).

**Physical reverse KL.** At any nondefault prediction a and fixed context x, consider the ternary signal distribution under baseline and hidden-label alternative j. The distributions coincide unless a∈[j,j+L]. For affected a, both strict-side probabilities under the alternative are ≥1/8: the interval is interior, baseline sides have constant mass, and total moved mass≤2M. Their absolute changes are at most 2M. Each strict-side χ² term (difference squared divided by alternative probability) is then ≤32 M². Equality term at a=j is (2M)^2/(v+2M)≤2M; at j<a≤j+L, it is (2M/L)^2/(v−2M/L)≤8M²/(L²v). For a fixed a, at most one j=a and at most L other j can affect it. Since |J|≥k/5 for large k, L≥4M/v and (L+1)/k≤6M for sufficiently large k and M≥4/k, averaging the elementary KL≤χ² over uniform j gives

    avg_j KL(P₀(signal|a)||P_j(signal|a)) ≤ C₁ (M³+M/k) = κ.

One may take C₁=4096. At action 0 the comparison distribution is identical in every alternative, exactly, since 0 is an extreme label. At all nonhidden contexts it is likewise identical. This is the important extra property not supplied by an arbitrary sparse-bandit star.

For any (possibly randomized) learner, let Q be its baseline expected number of nondefault actions. Chain rule for transcript KL under baseline, including the independent contexts and learner random tape or action kernels, implies

    avg_{x,j} KL(P₀^T||P_{x,j}^T) ≤ κ Q/C.                (5)

Indeed baseline history law and action distribution do not depend on hidden pair; for each observed context it matches a 1/C fraction of pairs, and average conditional signal KL over j is at most κ for a nondefault action. The learner's action kernel is identical under the two environments when history is fixed. Contexts are iid in both environments.

Under baseline the expected regret is at least (M−v)Q≥M Q/2. If Q≥ C/(128κ), this is at least M C/(256κ). Otherwise by (5), average total-variation distance of the past histories in the alternatives from the baseline is ≤1/16 (Pinsker and Jensen), uniformly for each time by data processing. Condition on the next context equaling the hidden x; since this fresh context is independent of all past histories under both models, the average probability of predicting the hidden j under its alternative is at most

    avg_{x,j} P₀(a_t=j | x_t=x) + 1/16 ≤ 1/|J|+1/16 ≤ 1/4.

Thus average alternative expected regret is ≥(3/4) M T/C, as seen by comparing to h_{x,j} and noting nonhidden contexts never contribute negative conditional expected regret. In either case some fixed input distribution (baseline or alternative) forces

    Ω( M min{ C/κ, T/C } ).                               (6)

Every such distribution chooses whole sequences independently of learner actions, so at least one actual fixed sequence in its finite support incurs this expected regret against the learner.

Take ϕ=M³+M/k, C=max(1,floor sqrt(Tϕ)), with κ=C₁ϕ. Formula (6) yields Ω(M min{T,sqrt(T/ϕ)}). Choose

    M = (1/1024) max(k^{-1/2}, T^{-1/3}).

For all k and T exceeding sufficiently large absolute constants this satisfies 4/k≤M≤1/128. If k≤T^{2/3}, then M=(1/1024) k^{-1/2}, and M min{T,sqrt(T/ϕ)} ≥ c k^{1/4} sqrt T (use T≥k^{3/2}, including the rounding regime Tϕ<1). If k>T^{2/3}, M=(1/1024) T^{-1/3}, Tϕ≤1, and the expression is (1/1024) T^{2/3}. For k below the fixed absolute threshold, binary one-context fair independent labels and the two constant predictors give regret Ω(sqrt T), within an absolute factor of the desired K^{1/4} sqrt T upper branch. This extends to all T including bounded T by the same binary argument. The binary lower is elementary: the hindsight better constant hits T/2+|Σ ε_t|/2 while any strategy has expected T/2 hits; the symmetric random walk has E|Σ ε_t|≥c√T by its second/fourth moments (Paley–Zygmund).

## 6. Product classes, all parameters and realized-label boundary

For 1≤d≤T let n=floor(T/d). Use d disjoint blocks of n rounds, with a separate rank-one star class or binary constant class on each block's distinct context domain. Product H of independently chosen factors has ordinary multiclass Littlestone rank exactly d: d independent binary splits shatter depth d, and a deterministic learner using per-factor standard optimal algorithms makes at most one realizable error per factor, giving rank≤d. Independently sample each hidden scenario, or for each factor choose a hard prior via finite minimax: the rank-one preceding proof says for every randomized strategy there exists a baseline/alternative distribution with lower bound; since its finite number of distributions is fixed by n,K, finite minimax gives one mixture of them hard for every strategy. Other blocks' observations and learner randomness do not reveal its independent hidden pair. Sum the expected regrets to the product comparator, which is an allowed H-member. Padding any remaining (<d) rounds with context labels the comparator always predicts correctly is possible by adding a fixed constant context to H; doing so creates no negative regret. Since n≥T/(2d), this proves (1).

If d≥T allow d independent binary contexts and query T of them, independent fair labels. Comparator can be correct everywhere, expected learner misses≥T/2. For rank zero any two distinct label functions would shatter one level, so predicting the sole concept gives regret zero.

Finally the realizable boundary for large K follows already from K unknown constant labels on each of d contexts. Against a uniform hidden constant, for any fixed random tape there are at most 2^t−1 possible labels on which the comparison learner has guessed correctly at least once by time t: before the first hit only the two strict signs can occur, so there are at most 2^s possible histories of s misses, each first-hit prediction names one label. Before t≈log₂ K, a constant fraction of hidden labels remain unhit. With n repeats this gives Ω(min(n,log K)), and independence across contexts gives Ω(min(T,d log K)). Add to the previous lower up to constant by taking their maximum. This confirms the theorem does not predict sublinear regret for arbitrarily large exponential label alphabets.

## 7. Exact reproduction

The attached deterministic standard-library verifier checks physical rational ternary distributions, localized χ² and information inequalities, actual exploration mixtures, and causal finite-class code reconstruction. The finite checks support but do not replace the proofs. Run `bash replay.sh`.
