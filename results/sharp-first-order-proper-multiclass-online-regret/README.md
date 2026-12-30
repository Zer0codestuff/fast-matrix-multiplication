# Sharp first-order regret for proper online multiclass learning

## 1. Statement

The learner must choose a **finitely supported probability distribution over the actual hypotheses H before the current context**. The adversary can inspect this distribution, but not the private sampled hypothesis, before selecting (x_t,y_t); the learner receives the complete true label after prediction. Prior random choices may be available to the adversary. Loss is 0–1, and regret is learner mistakes minus the smallest number of mistakes of one H-member on the entire sequence. Assume the latter is at most an integer r∈[0,T] on every possible path. The result also applies to the weaker oblivious adversary. There is no assumption of public or private data, model training, computational oracle access, or practical speed. This is an abstract concept-class game.

Let d be ordinary multiclass Littlestone dimension, let K≥2 bound the number of possible H-labels at each x (global alphabet may be infinite), and let P(d,K,T,r) be the worst-class randomized proper minimax expected regret, for given horizon/corruption cap. For 1≤d≤T define

    L0 = log(e K T/d),       Lr = log(e K T/(r+d)).

There are universal positive constants c,C such that

    c min{T, d L0 + sqrt(r d Lr)}
        ≤ P(d,K,T,r)
        ≤ C min{T, d L0 + sqrt(r d Lr)}.                   (1)

The upper holds for every individual class of finite d and uniformly bounded local K, even for infinite domain and H and nonanticipating adaptive adversaries. The lower uses only finite alphabets and fixed oblivious input distributions. At d=0 regret is zero; for d≥T the worst-case is Θ(T). This is an additive first-order regret frontier, not a constant-factor bound on total mistakes. In particular at r=0 it recovers the realizable logarithmic proper-learning frontier; at r comparable to T it recovers the √(dT log(eK)) agnostic frontier, capped at T. In between there is a fundamentally different **localized entropy log(eKT/(r+d))** multiplying the first-order term. The learner in this theorem is permitted to know T,r,d,K; we do not claim oracle-efficient implementation or unknown-cap adaptation.

**Primary prior.** [Hanneke–Livni–Moran, COLT 2021](https://proceedings.mlr.press/v134/hanneke21a.html), Theorem 5 and Proposition 9, establish proper agnostic online learning up to logarithmic loss and binary stable-game minimax, respectively. They explicitly describe earlier nonconstructive Rakhlin–Sridharan–Tewari proper agnostic approaches. [Chase–Mehalel, arXiv:2609.21445](https://arxiv.org/abs/2609.21445) resolves the binary realizable proper O(d log T) bound. [Filmus–Hanneke–Mehalel–Moran, COLT 2023](https://proceedings.mlr.press/v195/filmus23a.html) proves the optimal first-order r+Θ(√(rd)+d) mistake bound for the *improper*, context-aware binary learning game. [Ashkezari–Ben-David, arXiv:2610.32339](https://arxiv.org/abs/2610.32339) gives log-free full-information context-aware multiclass agnostic regret without label cardinality. The proper game here commits before seeing x and generally cannot attain those improper first-order bounds. [Hanneke et al., COLT 2023](https://proceedings.mlr.press/v195/hanneke23b.html) distinguish ordinary multiclass Littlestone dimension from the sequential graph/loss dimension. We use a sharper multiclass fractional cover than a binary loss-dimension substitution, and stable-game finite-support minimax with bounded column offsets. The latter is already covered by [Daskalakis–Golowich, STOC 2022, arXiv:2111.08911](https://arxiv.org/pdf/2111.08911), Theorem 8.8: a bounded fixed column offset preserves finite sequential fat-shattering, since the offset merely shifts each shattering threshold, and the theorem applies after rescaling. Their Theorem 1.1 is the realizable cumulative-loss result. We give an elementary self-contained specialized proof of the shifted minimax step below, not a novelty claim for minimax itself. A current direct search through Dec 30 2026 for proper first-order/small-loss Littlestone regret found no equal-scope joint theorem. Our earlier realizable proper result is not the present agnostic result; here we prove the entire first-order frontier.

## 2. Causal fractional multiclass covers with localized entropy

We use standard multiclass SOA (predict a label of maximum rank among version subclasses, with fixed ties), and the elementary property that any different true label in that version reduces its Littlestone rank by at least one. Fix an arbitrary binary outcome tree of depth T whose node at time t specifies **two** labeled examples z_t^0,z_t^1, both before the random branch ε_t. For every path there are N=2T example positions in the concatenated order (the two within a pair may be processed in either fixed order). This creates an expanded tree, with no new randomness between the two positions. A deterministic prediction code can process both before the branch, so its losses at the two examples are predictable given the previous branch bits. Denote the 0–1 loss of h on z by f_h(z).

Assume d≤T. Build one fixed probability measure μ on finite deterministic prediction codes as follows. Pick k uniformly from {0,…,d}, pick a uniform k-subset of the N positions, and independently pick a uniform formal label index in {1,…,K} for each selected position. At every example x, fix an enumeration of its finite H(x), so label indices have their natural meaning (unused indices default to the SOA label). Each code starts with V=H. At an unselected position predict its SOA label and do not update V. At a selected position, if the selected label is present in V and differs from its SOA, predict it and restrict V to that label's subclass; otherwise predict its SOA without updating. In particular the code always maintains a nonempty version and returns a label from H(x); these virtual codes need not be proper functions before x, because they are only used in the analysis.

For every path, every h∈H and integer m∈[0,N], there exists a set of codes of μ-mass at least exp(−A_m), each differing from h's labels in at most m of the N positions on that path, where

    A_m = C0 d log(e K N/(m+d))                           (2)

with an absolute constant C0 (enlarge the logarithm by a fixed constant if desired). In particular all these codes differ in their 0–1 losses in at most m positions, regardless of the examples' true labels.

To prove this, choose s=max(1,floor(m/(d+1))). Simulate the version containing h. Starting at the current position, if there are at least s SOA disagreements with h in the remaining sequence (no intervening updates), branch on the choice of any of the first s such positions and at that position prescribe the true h label index. This update reduces rank. If fewer than s remain, stop. At most d updates occur; all terminal codes skip at most (d+1)(s−1) disagreements, which is ≤m (for s=1 they are exact). The finite branching construction has exactly s choices at each nonterminal, so the sum of s^{-k} over terminal codes of length k is one. Different terminal paths specify distinct selected-position/label codes. Each terminal length-k code has μ-mass 1/[(d+1) binom(N,k) K^k]. Hence total mass is at least

    min_{0≤k≤d} s^k/[(d+1) binom(N,k) K^k].

By binom(N,k)≤(eN/k)^k and the monotonicity of u→u log(u s/(eNK)) on 0<u≤d (since sd≤N, K≥2), this is at least (d+1)^{-1}(sd/(eNK))^d. As sd≥c(m+d) up to an absolute constant (use s=1 for m<2d+2) and d+1≤2^d, (2) follows. This proves a localized **d log(KN/m)** complexity, not d log K times log(N/m). The same cover μ works simultaneously for every radius and h.

For later use the ordinary binary loss class F={f_h:h∈H} has finite binary Littlestone dimension. Indeed in a binary loss-shattered tree of depth u, encode each realized binary path by the at most d SOA prediction disagreements with a witnessing h along that path's contexts, and their actual local label indices. Simulating the SOA with true h updates recovers each h label, hence loss branch and next context recursively. Thus 2^u≤Σ_{i≤d} binom(u,i)K^i (with i≤u), implying u≤O(d log(2K)) by the binomial theorem. In particular F has finite VC dimension and its dual has finite VC dimension (e.g. the elementary dual VC bound: shattering ≥2^k functions in the dual permits choosing k columns realizing the k coordinate bit patterns over those functions, and shatters k examples in the primal).

## 3. Offset paired martingale chaining

Fix the deterministic paired-example tree from §2 and independent fair signs ε_t∈{−1,+1}. Use the sign to determine which example of each pair is observed and which is the ghost; set S_h equal to the sum of ghost loss minus observed loss, and A_h equal to the sum of both losses. For fixed h or prediction code v, S_v=Σ ε_t b_{v,t}, where b is the suitably oriented difference of its two binary losses, predictable before ε_t, and b_{v,t}²≤sum of its two losses. Consequently

    E exp(λ S_v − (λ²/2) A_v) ≤ 1                        (3)

for every real λ, by cosh(u)≤exp(u²/2). For any pair of codes v,w let D(v,w) be the Hamming distance of their binary losses on the N positions of the realized path. The squared coefficient of the difference martingale S_v−S_w at round t is at most twice their Hamming differences for those two positions. So

    E exp(θ(S_v−S_w) − θ² D(v,w)) ≤ 1.                  (4)

For any posterior σ on the finite code support, the entropy inequality E_σ g≤KL(σ||μ)+log E_μ exp(g) follows directly from Jensen, and holds pathwise even if σ depends on the entire path. An identical assertion holds for the product prior μ×μ.

Fix 0<λ≤1/2 with λ²≥d/N, and m0=min(N,ceil(d/λ²)). For each h on each path let σ_j be μ conditioned on its radius-m_j successful codes from §2, where m_j=floor(m0/2^j), ending at the first zero. Its entropy relative to μ is ≤A_{m_j}. Applying the entropy inequality to (3) and letting W0=log E_μ exp(λ S_v−λ² A_v/2) gives pathwise

    E_σ0 S_v − (λ/2) E_σ0 A_v ≤ (A_m0+W0)/λ.

By (3) Jensen gives E W0≤0. Since E_σ0 A_v≤A_h+m0,

    S_h−λ A_h ≤ (S_h−E_σ0 S_v)+(A_m0+W0)/λ+λ m0/2.

Here the negative residual −λ A_h/2 can be dropped.

Telescoping the first parenthesis from σ0 to the final exact-loss σ_j yields a sum of neighboring-scale increments. For each adjacent pair use posterior σ_j×σ_{j-1}; its two codes satisfy D(v,w)≤m_j+m_{j-1} since both are close to h. Its relative entropy is at most A_mj+A_mprev. Apply (4) and the entropy inequality for each pair, with θ_j>0. The expected supremum over h of the increment is at most

    θ_j(m_j+m_{j-1}) + (A_mj+A_mprev)/θ_j,

because the pathwise log moment for the common pair prior is independent of h and has expectation≤0. Choose θ_j to minimize the bound. Taking the sum is legitimate since the individual inequalities are simultaneous in h. The sum is O(√(m0 d log(e K N/(m0+d)))): m_{j-1}≤m0/2^{j-1} and A_mj≤C d[log(e K N/(m0+d))+j+1]; the geometric sum of 2^{-j/2} sqrt(j+1) is finite. Thus

    E sup_h (S_h−λ A_h)
        ≤ C [ A_m0/λ + λ m0
              + sqrt(m0 d log(e K N/(m0+d))) ]
        ≤ (C d/λ) log(e K N λ²/d).                     (5)

The last step uses m0≈d/λ² (within absolute constants, including truncation at N) and a logarithm bounded below by one. This argument is entirely finite in the cover codes and does not require measurability of a supremum over an arbitrary H: on any finite outcome tree all loss paths are drawn from a finite set.

## 4. Bayesian first-order bound; converting to an actual proper strategy

For any finite-support prior on complete r-realizable input sequences, conditional on past labeled examples let m_t(h)=E[f_h(z_t)|past]. A proper Bayesian learner chooses a hypothesis minimizing m_t (there are finitely many possible patterns on the support) before seeing z_t. Its expected regret is at most

    E sup_{h: Σ f_h(z_t)≤r} Σ_t(m_t(h)−f_h(z_t)).

Introduce at each step a ghost example independently drawn from the same conditional distribution given the actual past; Jensen bounds the expression by the corresponding expected supremum of ghost-minus-actual loss. To realize the joint distribution, build a random paired-example tree: at each node draw two independent examples from the conditional outcome law for the labeled past of that node, then use an independent fair branch to select the actual one. The other is ghost. This produces the same actual/ghost law as just described; conditioning on the finite paired tree leaves independent fair branches. All predicates in §3 are evaluated on that tree. For a comparator with actual loss≤r, its paired loss A_h=2Σ actual loss+S_h. Therefore

    (1−λ) S_h = (S_h−λ A_h)+2λ Σ actual loss
                ≤ sup_h(S_h−λ A_h)+2λ r.

Using (5) with N=2T, we obtain Bayesian regret ≤C[λ r + (d/λ) log(e K T λ²/d)]. If d>T/4 the trivial T upper suffices; otherwise choose

    λ=min(1/2, sqrt(d Lr/(r+d))).

This satisfies λ²≥d/(2T). When λ=1/2, r+d≤4d Lr and the bound is O(d L0). Otherwise r is comparable to r+d, logarithm equals Lr+log Lr up to constants, and the bound is O(√(r d Lr)). In all cases it is at most the right side of (1). This Bayes argument is not yet a proper minimax strategy over arbitrary infinite H: pointwise compactification of H could introduce an inadmissible improper limit. We next justify the conversion without that mistake.

**Shifted stable-game minimax lemma.** Let f(a,b) be binary-valued, with both primal and dual VC dimensions finite and no unbounded triangular submatrices (in either direction). Let c(b) be any bounded real function. Then the finite-support minimax equality holds for payoff f(a,b)+c(b).

Here is a direct specialized proof using the mechanism of Hanneke–Livni–Moran [COLT21, Proposition 9] for binary games; the conclusion also follows from the more general Daskalakis–Golowich STOC22 Theorem 8.8 as explained in §1. Write α=sup over finitely supported column distributions Q of inf over rows a of E_Q(f+c), and β=inf over finitely supported row distributions P of sup over columns b of E_P(f+c). Always α≤β. Suppose gap g=β−α>0.

By finite VC uniform approximation (the sampling lemma in that paper, for any distribution with finite support), a finitely supported row distribution can be approximated uniformly on all column losses by an empirical uniform distribution with a fixed number u of samples, error ≤g/8, independent of support cardinality. A finitely supported column distribution likewise can be approximated on all row losses and also on the average bounded c (ordinary Hoeffding for c), jointly to total error ≤g/8, by an empirical uniform distribution with fixed v samples. All of these sampling statements use only finite-support distributions.

Construct empirical P_i,Q_i inductively. Against the finite union of previous Q-supports, finite minimax gives P_i' with average payoff ≤α at every such column: for these columns only finitely many binary row patterns occur, and their c offsets are fixed. Approximate it by P_i with u samples as above. Against the finite union of P_1,…,P_i supports, there is Q_i' with payoff ≥β−g/8 at every such row: for each distinct binary column pattern on those finitely many rows choose a column whose offset is within g/8 of that pattern's supremal offset; this finite column restriction changes each row mixture's maximal payoff by at most g/8, so finite minimax applies. Approximate Q_i' by Q_i with v samples. Hence for i<j,

    E_{P_i,Q_j}(f+c) ≥ β−g/4,       E_{P_j,Q_i}(f+c) ≤ α+g/8.

Select an infinite subsequence on which the average c under Q_i differs pairwise by <g/8 (boundedness). For each pair i<j, the u×v binary cross matrices between the fixed sample lists of P_i,Q_j and P_j,Q_i have only finitely many possibilities. Infinite Ramsey for a finite coloring of pairs yields an infinite subsequence with a fixed upper cross pattern U and fixed lower pattern L. (The pair case follows by successive infinite subsets on which all outward edge colors from the chosen vertex agree, then an infinite monochromatic color subsequence.) The preceding inequalities imply the average of U is strictly larger than that of L. Some coordinate (s,t) has U_st=1,L_st=0; the s-th row of each P_i and t-th column of each Q_i then give unbounded triangular binary submatrices. Contradiction. Thus α=β, proving the lemma.

The binary loss class from §2 satisfies the hypotheses: finite primal and dual VC as proved there, and unbounded triangular matrices would yield unbounded binary Littlestone dimension by balanced binary search among ordered rows (leave gaps in row indices to avoid diagonal entries). For finite horizon T define the Bellman value on a labeled history s by terminal value −L*(s), where L* is minimum comparator loss, and recursively by

    V(s)=inf_{P finite over H} sup_{z allowed}
             [ E_{h∼P} f_h(z) + V(s,z) ].

An allowed next example maintains a nonempty subclass with accumulated loss≤r, so that the prefix can be extended to a legal r-realizable sequence. Histories with no legal continuation are never needed. Values are bounded in absolute value by T. The shifted lemma applies at every node with c(z)=V(s,z), allowing interchange. Recursing the dual formulation with finitely supported column distributions and arbitrary small errors gives a supremal value approximated by finite-support priors on complete legal sequences: a finite-support distribution at each reached history builds a finite tree, and conditional minimization of one-step expected loss over H is exactly the proper Bayesian strategy used above. Thus the Bayesian bound holds for the Bellman value. In the primal recursion choose at each node a finitely supported mixed action within ε/T of its infimum. This provides a single actual proper strategy, with arbitrarily small extra regret, against all nonanticipating legal inputs, even infinite domain/H. Its current sampled h is private; conditional expected loss is its mixture loss, so the Bellman bound applies also when previous private draws are known to the adversary. This completes the upper bound without relying on compactified improper predictors.

## 5. Rank-one lower bounds

We prove matching lower terms using finite classes and priors on complete oblivious sequences. All mixtures below sample the entire input before play, regardless of how the learner randomizes. For a horizon n and cap b∈[0,n], the target rank-one lower is, up to constants,

    min{n, log(e K n)+sqrt(b log(e K n/(b+1)))}.          (6)

It suffices to attain the individual terms separately, since the worst class may differ and the maximum of a fixed number of terms is comparable to their sum.

### 5.1. Realizable log n (binary)

Take H consisting of singleton-positive predicates h_i on N contexts indexed i, N≥2, all labels binary. Ordinary rank is one: each positive-labeled subclass is a singleton. Sample a uniform hidden i*, then sample contexts iid uniformly among the other N−1 values, all labels zero. The sequence is realizable by h_i*. Given past contexts, posterior i* is uniform among unobserved values. If an additional unseen value besides i* remains, any proper action chosen before the next context has conditional expected loss at least 1/[2(N−1)]: choosing h_i incurs loss zero if i=i*, else probability 1/(N−1), and maximal posterior mass≤1/2.

For n large choose N−1=floor sqrt(n), and examine t up to floor((N−1) log(N−1)/4). This many rounds fit inside n. The expected number μ of the N−1 nonhidden values still unseen is (N−1)(1−1/(N−1))^t≥sqrt(N−1), using log(1−1/m)≥−2/m for m≥2. The indicators of nonappearance have pairwise nonpositive covariance, since (1−2/m)^t≤(1−1/m)^{2t}. Their count has variance≤μ, so it is positive with probability≥μ/(1+μ)≥1/2 by the second moment inequality. Thus the expected number of mistakes is Ω(log N)=Ω(log(en)), with no comparator mistakes. For bounded n the first-round random target from two constant concepts yields an absolute positive lower.

### 5.2. Realizable log K and noisy √(b log K)

For K≥3 let N=2^m≤K−1 with m=floor log₂(K−1), and index the hypotheses by m-bit strings i. Contexts are subsets S of those indices. Hypothesis h_i(S)=0 if i∈S, otherwise its own distinct private label i (label 0 is separate). This finite class has ordinary rank one (all nonzero-label versions are singletons). For the realizable lower take hidden i* uniform, and at each round choose a uniform half-subset of the current remaining set containing i*, reveal that context with true label 0, and retain the half-set. The posterior is uniform on the remaining set, so before seeing the next context any proper action has conditional probability of correctness at most 1/2 (the random half is marginally uniform; indices already excluded cannot be correct). After min(n,m) such rounds pad with the whole-set context, where every hypothesis predicts zero. This gives Ω(min(n,log K)) realizable mistakes.

For b≥1, let n'=min(n,2b) and use only s=min(n',m) bit coordinates. Split n' active rounds into s approximately equal blocks, and at the block for bit j choose independently a fair one of the two complementary contexts S where that bit equals 0 or 1. True label always 0, so any proper action, chosen before seeing the random context, has expected loss 1/2. Hindsight h_i can choose the majority bit in each block independently, making comparator mistakes at most n'/2≤b on every sequence. Pad extra rounds with the whole-set context. By the fair random walk absolute-deviation bound E|Σ ε|≥c√block length, regret is Ω(min(b,√(b log K))) (with n'≥b since b≤n). If b<log K the realizable log-K lower already dominates the needed square-root term up to the cap n. For K=2 the ordinary two constant predictors with n' fair labels give Ω(√b), which handles the constant log K case.

### 5.3. Noisy √(b log(en/(b+1))) (binary sparse loss)

Let H consist of the singleton-positive predicates on N distinct contexts, true labels zero, contexts iid uniform on [N], now with no omitted hidden value. Any proper strategy has expected loss μ=n/N, and the hindsight best loss is the minimum box count in the multinomial occupancy of n balls into N equiprobable boxes. Choose N=ceil(n/b) for 1≤b≤n, unless this is <2 in which case use 2. Then μ≤b, μ≥b/2, so the comparator cap holds deterministically. We show Ω(√(μ log N)) expected regret in the interesting range b≥C log(en) and N above a sufficiently large absolute constant. If b<C log(en), the desired square-root term is O(log(en)) and §5.1 suffices. If N is bounded by an absolute constant, log(en/(b+1)) is bounded and the fair-label two-constant lower from §5.2 suffices.

Take a=(1/16) sqrt(μ log N); by enlarging the absolute thresholds N and b/log(en), ensure 2√μ≤a≤μ/4. Fix a box. Its count under baseline is Bin(n,q), q=1/N. Tilt to q'=q(1−2a/μ)∈[q/2,q]; tilted mean is μ−2a. By Chebyshev the interval |count−(μ−2a)|≤a has tilted probability≥3/4 and lies below μ−a. On this interval the log likelihood ratio of tilt relative to baseline is at most 14 a²/μ: n KL(Bern(q')||Bern(q))≤8a²/μ by χ², and the log odds ratio has absolute value≤6a/μ by elementary log inequalities. Hence baseline probability that the box is below μ−a is ≥(3/4) exp(−14 a²/μ)≥(3/4) N^{-1/2}.

These low-count box indicators have pairwise nonpositive covariance: conditional on the count x of one box, another count is Bin(n−x,1/(N−1)); its low-count probability increases with x, whereas the first box's low-count indicator decreases with x. Oppositely monotone functions of one scalar have nonpositive covariance (use two independent copies and their difference product). Thus if W is the number of low-count boxes, Var W≤E W and E W≥(3/4)√N. The probability W>0 is at least E W/(1+E W), bounded below by 1/2. Always the minimum count≤μ, and on W>0 it is at most μ−a. The expected regret μ−E min count is ≥a/2=Ω(√(b log(en/(b+1)))). This noisy construction uses a comparator cap on every actual sequence, not merely in expectation.

Combine all three constructions. The sum log K+log(en) is log(eKn); the two square-root terms combine up to constants into √(b log(eKn/(b+1))). In regimes where a square-root lower is capped by b, its missing part is dominated by the corresponding realizable log term (if b≤log K or b≤C log(en)). Taking the maximum over the constructions, then capping at n, proves (6).

## 6. Product dimensions and all regimes

For d≤T use d disjoint context domains and n=floor(T/d) rounds per block, product of d rank-one classes as above (choose the same lower family independently on each block). Exact multiclass rank is d: a depth-d shattered tree uses one nontrivial split from each factor, while per-factor SOA gives deterministic realizable mistake bound d. Each factor is independent and its comparator can be chosen independently; past block information cannot reveal the next factor's random stream or hidden target. For b=floor(r/d) the total comparator loss is ≤db≤r. A fixed universally correct padding context can absorb leftover rounds without changing rank. Summing the expected regret lower yields d times (6). If r<2d the √(rd Lr) term is already O(d L0), so take realizable lower. Otherwise b≥r/(2d), n≥T/(2d), and their logarithms in (6) agree within absolute constant factors with L0,Lr: n/(b+1)≥T/[2(r+d)] and Lr≥1. This gives (1). If d≥T, product binary constant choices on d contexts and T independent fair labels at distinct contexts give expected regret T/2 against a perfect comparator. If d=0, H is a single label function, so just predict it.

## 7. Exact reproduction

The attached deterministic standard-library verifier checks literal fractional-code mass on paired-input paths, exact Hamming radii and martingale square guards, physical proper rank-one star/coupon constructions, finite multinomial low-count covariance and proper game values at small parameters. Finite tests support but do not replace the universal proofs. Reproduce with `bash replay.sh`.
