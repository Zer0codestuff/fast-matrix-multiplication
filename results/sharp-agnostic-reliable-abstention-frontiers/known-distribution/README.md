# The sharp tiny-abstention frontier for agnostic online binary learning with a known clean distribution

**Theorem A (sharp minimax).** Let T be a horizon, d≥1, and 0<A≤1. For arbitrary binary concept classes of VC dimension at most d, known clean marginal D, arbitrary adaptive injections and arbitrary binary labels, the worst-case expected agnostic excess misclassification error achievable subject to at most A expected charged clean abstentions is

    Θ(min{T, sqrt(d T log(2T/A))}).

This holds for both full label feedback and feedback censored on abstentions, with the respective benchmark (all rounds or only actual nonabstention rounds). All constants are absolute and the bounds hold uniformly in d,A for sufficiently large universal T. At A=0 the rate is Θ(T) even for d=1. The lower bound is an explicit family of ordinary threshold classes of VC dimension d, with finite known marginal and a randomized outcome process fixed in advance, not reacting to predictions. The upper gives a first-order tradeoff for every positive abstention budget, without any bounded-bracketing or reduction-dimension assumption. It covers arbitrary binary-action bounded losses if the loss function on both actions is observed upon prediction. Lower is binary 0–1 loss only.

No claim for unknown D, actual model attacks, practical classifiers, hardware, or computationally efficient realization of the integral learner. Mathematics of a conventional abstract prediction game.

## 1. Protocol and prior

At each time, using past interaction, nature decides either to draw a fresh clean x∼D independently of the past, or to choose an arbitrary instance; the flag is hidden from the learner. After x is fixed, nature also selects the outcome (before the learner's fresh private random action). The learner sees x, not the outcome, and chooses 0,1, or abstention. An abstention incurs zero misclassification loss, but is charged one in the separate abstention count if the instance was clean. In full feedback, both actions' losses are revealed on every round, including abstentions. In censored feedback they are revealed only on actual nonabstentions. With full feedback let L* be the minimum accumulated loss over H; with censored feedback let L* be the minimum over H restricted to the actual nonabstention rounds. For binary 0–1 loss these are the two benchmarks of Montasser's (4)/(6). The expected excess is E[learner loss−L*]. An admissible learner meets the expected clean abstention budget on every legal adversary for its H,D.

As usual, for infinite instance spaces/classes assume the trace-max functions and readout probabilities below are measurable, or restrict to the finite discrete setting. No computational assumption; in particular this is not a finite-time approximation to the exact integral rule. A finite H is not needed: accumulated losses on any fixed finite sequence and binary H take finitely many distinct values, so the trace maxima below are attained.

Goel–Hanneke–Moran–Shetty, [arXiv:2306.13119v1](https://arxiv.org/html/2306.13119v1), known-D realizable upper O(d² log T), explicitly conjectures linear dimension dependence and asks about agnostic labels. **That realizable conjecture is already resolved** by Blanchard–Edelman–Goel–Narayanan–Yu, [arXiv:2611.28579v1, Nov21](https://arxiv.org/html/2611.28579v1), §3 Thm3.1 weighted shattering potential: O(d log(1+β)) mistakes, 2T/β expected abstentions. Their unknown-D oblivious realizable frontier and adaptive finite-reduction-dimension improvements are likewise prior, not claims here. Their method counts shattered tuple levels of a realizable version space. Montasser, [arXiv:2611.37947v1, Nov27](https://arxiv.org/html/2611.37947v1), Thms1–2 and §4/Appendix A, solves agnostic learning for bounded-bracketing classes, including unknown D, with censored variant. In known D the bracketing-based upper is √(T log N_bracket) and εT charged abstentions. As their §3.1 notes, bracketing need not be uniformly polynomial in inverse accuracy just because VC dimension is finite. We instead use a geometric sum of *weighted maxima on all trace cells*, not shattered-set counts and not bracketing. This allows arbitrary VC classes and agnostic/full or censored feedback in the known-D model. The sharp agnostic logarithmic lower is different from the realizable hidden-distribution lower of Edelman–Goel [2602.20111v1](https://arxiv.org/html/2602.20111v1). Direct searches Dec30 for agnostic known-distribution injection/constant-abstention lower, weighted trace potential, and GitHub did not locate equal scope.

## 2. Weighted trace potential

Fix η>0, M>0, r=M/(1+M), c=1−exp(−η). With H nonempty, define weights w_t(h)=exp(−η cumulative comparator loss before t), over the already observed rounds in the appropriate benchmark. For an iid ghost tuple Z of m draws from D, partition H by its binary trace on Z. For each nonempty cell C let W_C=max_{h in C} w_t(h). Define

    W_{t,m} = E_Z Σ_C W_C,
    W_t = (1−r) Σ_{m≥0} r^m W_{t,m}.

These are analytical integrals, not a sampled approximation. All terms finite; by Sauer's bound W_{t,m}≤Σ_{j=0}^d binom(m,j). The exact geometric-binomial identity is (1−r)Σ_{m≥0}r^m binom(m,j)=(r/(1−r))^j=M^j. Hence

    1 ≤ W_1 ≤ Σ_{j=0}^d M^j ≤ (1+M)^d,
    W_{T+1} ≥ exp(−η L*).                        (1)

The last inequality holds because the cell containing any best comparator contributes its weight on every tuple and the geometric mixing weights sum to one. The lower bound also holds if a minimum is replaced by an infimum.

For given x, split each cell into the labels at x; define u_b=max weight of hypotheses with label b in that cell, taking zero for an empty child. Put W=max(u_0,u_1), v=min(u_0,u_1), and choose a maximizing label b0. The virtual cell strategy predicts b0 with probability

    b_C(x) = min(1,(W−v)/(cW))

and otherwise abstains. Aggregate these action probabilities over all m,Z,C with weights (1−r) r^m W_C / W_t, integrated against D^m. This defines a single distribution on {0,1,abstain} of total mass one. Write a_t(x) for its abstention probability. Cell ties have b_C=0.

For any outcome with losses ℓ_0,ℓ_1 ∈[0,1], the cell's updated maximum is

    W' = max(u_0 exp(−ηℓ_0), u_1 exp(−ηℓ_1)).
    
It is at most max(W exp(−ηℓ_{b0}), v). By 1−exp(−ηℓ)≥cℓ for 0≤ℓ≤1, we have

    W−W' ≥ min(cWℓ_{b0}, W−v) ≥ cW b_C(x) ℓ_{b0}.       (2)

Also 1−b_C≤v/W: trivial if b_C=1, and otherwise follows by multiplying (v/W−exp(−η))/c≤v/W by c. Both inequalities hold for empty children, arbitrary imbalance, ties, and either outcome.

Aggregate (2) to get expected virtual instantaneous learner loss at most (W_t−W'_t)/(cW_t)≤log(W_t/W'_t)/c, where W'_t denotes the potential applying the actual outcome update. For clean abstention, appending x to a tuple splits the actual trace cell into its child traces; sum of new maxima minus old maximum is exactly v. Therefore, for a fresh clean x independent of the history,

    E_x a_t(x) ≤ [(1−r) Σ_{m≥0}r^m (W_{t,m+1}−W_{t,m})]/W_t
               = (1−r)(W_t−W_{t,0})/(r W_t)
               ≤ 1/M.                                (3)

The equality telescopes the infinite series; its absolute terms and all sums are finite by the polynomial trace bound. This is the crucial unknown-label extension: maxima are computed with the *same* history of arbitrary observed losses on both tuple sizes. The clean x expectation does not condition on the outcome, and the potential depends on past rounds only. Adaptive legal injections and outcomes thus do not affect (3).

## 3. Full and censored tradeoffs

With full feedback, use the aggregated virtual distribution and update on every round. Conditional on the history, x and the adversary's choice of outcome, the fresh learner draw satisfies (2); telescope and use (1). In expectation, with G=d log(1+M),

    E[Loss−L*] ≤ G/c + (η/c−1) E L*,
    E[Abstentions_clean] ≤ T/M.                   (4)

No interchange of a random hindsight optimizer and an expectation was used: (1) is pathwise for the entire realized sequence. For 0<η≤1, c≥η/2 and η/c−1≤η, so (4) gives 2G/η+η E L*. This is also a first-order bound for a parameter chosen in advance based on an available comparator-loss budget.

With censored feedback, choose a fixed 0<ρ≤1/2. If a_t(x)>ρ, abstain deterministically and do not update any weights. Otherwise normalize the two virtual prediction probabilities by 1−a_t(x), predict on that round, and update the weights after receiving the outcome. The update rounds are precisely the actual nonabstentions. On every such round, expected loss is bounded by the log decrement divided by c(1−ρ). On abstention rounds both loss and log decrement are zero. Equation (3) and Markov give charged abstentions ≤T/(Mρ) in expectation. Thus, for the strict censored comparator,

    E[Loss−L*] ≤ G/[c(1−ρ)] + (η/[c(1−ρ)]−1) E L*,
    E[Abstentions_clean] ≤ T/(Mρ).                 (5)

For η≤1,ρ≤1/2, the excess bound is ≤4G/η+(η+4ρ)E L*. In particular taking ρ=η/2 yields first-order dependence (subject to this parameter choice and corresponding M).

To obtain Theorem A's full-feedback upper, set M=T/A. If G≤T use η=√(G/T); otherwise a constant nonabstaining prediction incurs excess ≤T and zero abstentions. For censored feedback set M=2T²/A, G=d log(1+M). When G≤T take η=√(G/T), ρ=η/2; since d≥1 and A≤1, G≥1 and ρ≥1/(2T), so the abstention budget in (5) is met. If G>T use the same trivial predictor. In both cases the logarithms log(1+M) and log(2T/A) are within absolute multiplicative constants for 0<A≤1. A=0 has trivial O(T) bound. This completes the uniform upper. The known realizable bound from prior 2611.28579 is not a new claim.

## 4. Explicit binary lower

Here d0=min(d,T); take d0 disjoint ordered tasks, each with N=2^L−1 integer positions and the threshold class h_a(x)=1{x≤a}, a∈{0,...,N}. Their independent product has VC dimension exactly d0, since two positions within a task cannot be shattered, and one in each can. Extra unused tasks may raise dimension to exactly d if desired. Set the known clean D uniform on all d0*N active task-position pairs, fixed at time zero.

For every task independently draw a uniform leaf in the complete depth-L binary-search tree over the N internal ordered positions (equivalently a uniform threshold). Its L direction bits are independent fair bits, and the stage j pivot is determined by the preceding j−1 bits only; its true label is the j-th direction bit. The product of these thresholds defines a fixed random comparator h*. All hidden thresholds, injection flags and task choices can be drawn before play; labels can be preassigned by independent random functions of each possible current x, also before play. Thus the adversary law does not react to forecasts. A learner may know this entire law and D but not the hidden random draws.

Take L any positive integer with d0 L≤T, and n=floor(T/L). Use L successive length-n phases. In every phase j, independently each round is clean with probability 1/2 (draw x∼D), else inject the current phase pivot of a uniform task. At every current pivot, use Bernoulli labels with probability 1/2+ε of agreeing with its hidden threshold bit; at every other x use a fair independent binary label. On the fewer than L remaining rounds use fresh clean x and fair labels. The comparator h* has mean loss 1/2−ε at current pivots and 1/2 elsewhere. The actual best comparator loss is pathwise no larger.

**Abstention cost identity.** Conditional on preceding direction bits, prior history and the current x, if x is a current phase pivot, its clean probability is 1/(N+1): the clean mass of that point is 1/(2 d0 N), and the injected mass 1/(2d0). Otherwise clean probability is one. Those posterior probabilities remain true given a fresh learner action (it has no additional information about the flag). In particular, even if the learner does not know the pivot, for any learner's expected clean abstentions ≤A, its expected *total* abstentions on all rounds are at most (N+1)A. This uses exactly that clean and injected observations at the same x are indistinguishable before the action; their label law is also identical. For A=0 no abstention is possible almost surely under this law.

**Current-bit information bound.** For any fixed phase j, task i, reveal all previous direction bits and all other tasks' current bits to the learner for the following estimation lower bound. Before the phase the history is independent of task i's current bit conditional on these bits. Within this phase the law of the contexts does not depend on the unknown bit, and they are independent across rounds. The only informative labels are at the current pivot of task i, appearing with probability (N+1)/(2d0 N)≤1/d0. All other labels have identical conditional distributions under the two hypotheses (conditioned on the additional side information); prior forecast outputs are functions of this history and independent private randomization. Thus the KL divergence of the history up through any time before the prediction in this phase, even given the current x=pivot_i, is ≤32 ε² n/d0. Indeed D_KL(Bern(1/2+ε)||Bern(1/2−ε))=2ε log((1+2ε)/(1−2ε))≤32 ε² if ε≤1/4, using log(1+u)≤u and 1−2ε≥1/2. Chain rule then gives the bound. Future phase pivots are not revealed.

Choose ε=(1/16)min(1,sqrt(d0/n)). KL≤1/8, so total variation≤1/4 by Pinsker. Every binary estimator of the current hidden bit has average error ≥(1−TV)/2≥3/8 under its two equiprobable values. This applies also to randomized estimators, and to censored learners (their history is a function of the full outcome history and their independent random seed).

Replace every abstention by an arbitrary virtual binary prediction while preserving the original strategy's history and information. This replacement can only increase its loss by at most one per abstention. At any current pivot the virtual prediction's expected excess over h* is 2ε times its hidden-bit error; on nonpivots the expected binary loss excess is zero. The probability of a pivot for some task is at least 1/2, so the total expected binary excess is at least (3/8)ε nL. Since nL≥T/2 for L≤T and ε nL≥(1/16)min(nL,sqrt(d0 L·nL)), we get the parameterized lower for the original strategy:

    E[Loss−OPT] ≥ c0 min(T,sqrt(d0 T L)) − 2^L A,        (6)

with absolute c0>0, uniformly for d0 L≤T. This is the full-feedback all-round optimum. In the censored game the best comparator loss on the subset of nonabstentions is no larger than the all-round best pathwise (all losses nonnegative), so (6) also lower bounds that regret.

For 0<A≤1 set
    L=max(1, floor(min{ (1/4)log_2(2T/A²), T/d0 })).
Since d0≤T, d0 L≤T. Absolute-constant comparisons give L≥c min(log(2T/A),T/d0); for sufficiently large universal T, 2^L A≤max(2A,(2T)^{1/4}sqrt(A))=O(T^{1/4}). The first term of (6) is Ω(min(T,sqrt(d0 T log(2T/A))))≥Ω(√T), uniformly, so the penalty can be absorbed for sufficiently large T independent of d,A. If d>T, d0=T and the expression is unchanged after min(T,·). If A=0 choose L=floor(T/d0), giving Ω(T) with no penalty even at d0=1. Theorem A follows. No lower bound is asserted for arbitrary bounded losses, or a full matching frontier at A>1; (4)–(6) give explicit valid bounds there.

## 5. Exact controls

verify.py computes geometric ghost-set masses exactly via inclusion-exclusion (finite marginals), weighted maximization/duplication identities, normalized action and loss inequalities, finite trace-growth and binary-search tree/pivot calculations, and exact rational total variation for the informative bit experiment. It does not sample a classifier or execute a learning system. These are finite algebraic/probability checks, not a replacement for the proof.

Run bash replay.sh.
