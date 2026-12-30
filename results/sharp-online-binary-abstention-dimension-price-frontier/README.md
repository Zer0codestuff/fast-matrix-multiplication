# Sharp finite-Littlestone online prediction with a reject option: joint horizon, dimension and abstention-price frontier

Independent pure concept-class mathematical candidate, December 30, 2026. Binary full-feedback predictions, no actual model/data, privacy, limited feedback, training, or hardware claim.

Fix H subset {0,1}^X with ordinary Littlestone dimension d>=1. In each round the context x is shown, learner predicts 0,1 or rejects (randomly), then y∈{0,1} is shown in all cases. Mistake costs1, correct prediction0, rejection fixed c∈[1/4,1/2]. Comparator is best h in H (no rejection). Adversary may depend on past and the distribution but not current random sample. Write e=.5−c∈[0,1/4]. For d≤T, worst-class minimax expected regret is

    Θ(min{sqrt(d T), (d/e) log(euler + e² T/d)}),         (1)

second term interpreted infinity at e=0. For d>=T it is Θ(T); d=0 zero. Absolute constants, finite witnesses exact rank d, no efficient computation claim. We also obtain the stronger offset complexity estimate underpinning this joint transition. All lower examples oblivious fixed tapes in expectation over a finite distribution.

Direct prior Neu–Zhivotovskiy COLT20 arXiv:2001.10623 and https://proceedings.mlr.press/v125/neu20a/neu20a.pdf Cor13, infinite classes O(min{d log(euler T/d)/e,sqrt(dT log(euler T/d))}); finite experts optimal rates separately Theorems9,12. Ordinary log-free binary agnostic established by sequential majorizing measures, e.g. Block–Dagan–Rakhlin COLT21 https://arxiv.org/abs/2102.01729, explicitly credited as fractional-cover predecessor. Our sharp reject-specific transition removes the extra log at near-critical price, gives matching middle regime, and rank-one fixed-price lower forces a genuine horizon log (not a finite-cardinality artifact). Dec30 direct title/model arXiv/GitHub/2025–26 searches found no equal joint result; recheck after proof. We do not assert novelty for finite expert regret or ordinary e=0.

## 1. Conditional martingale reduction

Bellman recursion for finite horizon has context supremum followed by min over randomized action simplex and max over two labels; future value only depends on the context/label history, not sampled predictions. Minimax swaps the latter two finite mixed actions, with real continuation offsets. Repeated recursion gives supremum over processes choosing predictable contexts and conditional label probabilities p_t. In each such process the optimal current expected cost m_t=min(p_t,1−p_t,c). This establishes an upper by bounding E[Σ m_t−min_hΣ loss(h)] for all such processes. For infinite contexts/class one may take suprema and arbitrarily accurate maximizing choices at the finitely branching histories, and arbitrarily accurate minimizing actions; values bounded for finite horizon. No global compactness or prior over H is assumed.

Let s_t be a predictable majority label, δ_t=|p_t−.5|, a_t=(e−δ_t)_+, and b_h(t)=1[h(x_t)≠s_t]. Let σ_t=+1 when y_t≠s_t and −1 otherwise, so E[σ|past]=−2δ_t. Then ξ_t=σ_t+2δ_t is centered conditional on past, |ξ_t|≤2. The difference between center expected loss and m_t is a_t; comparing actual comparator mistakes to center mistakes and taking expectation gives expected regret

    E sup_h [ Σ ξ_t b_h(t) − Σ (2δ_t b_h(t)+a_t) ]
       <= E sup_h [ Σ ξ_t b_h(t) − e Σ b_h(t) ].         (2)

The common center realized-vs-expected difference has expectation zero. The inequality uses 2δ b+a≥ e b for both b choices. This holds under the actual history filtration and arbitrary predictable majority sign. For e=0 it is the ordinary process without drift.

## 2. Elementary fractional rank cover, at all resolutions

Fix the binary history tree of a process (contexts/p_t/s_t are deterministic functions on it; external randomness can be conditioned on first). Use standard optimal algorithm (SOA) of a nonempty version space, output the label with higher Littlestone rank, with fixed ties. A feasible opposite-label restriction drops rank at least one: otherwise two rank-r fibers would shatter rank r+1. If rank zero, all members agree everywhere.

Our reference probability μ on binary prediction trees: choose k uniformly in {0,...,d} (assume d≤T), then a uniform k-subset of round indices. Predict the SOA label except at those flip times; there flip and restrict to the chosen opposite-label fiber if nonempty, never restrict at other times. If empty, choose arbitrary subsequent labels. The resulting trees predict functions of history, not future. Finally xor with the predictable majority sign s_t, so the trees v predict the binary disagreement indicator. For any path and any h, and any real m∈[1,T], at least mass

    (m/(C T))^d                                           (3)

of μ has path Hamming distance ≤m from b_h, for universal C. For exact radius 0 use the same bound with m replaced by 1. This is a self-contained fractional-cover proof specialized to binary classes.

Indeed let s=max(1,floor(m/(d+1))); for exact use s=1. Fix h/path. Starting at the full version, if fewer than s remaining SOA disagreements on the path (without further updates), stop; otherwise choose uniformly one of the first s of them as the next flip, update, and continue. Feasible rank drops allow at most d flips, all versions contain h. On every resulting flip subset the total uncorrected disagreements are ≤(d+1)(s−1)≤m. All distinct leaves of this selection tree correspond to distinct flip subsets, because their sorted indices reconstruct the path of choices exactly. A leaf of length k receives probability s^{-k} from this auxiliary selection procedure, and reference mass 1/[(d+1) binom(T,k)]. Thus μ mass of good paths is at least min_{0≤k≤d} s^k/[(d+1)binom(T,k)]. For k>0 use binom≤(euler T/k)^k, s≥m/[2(d+1)] (also exact m=1), d+1≤2d, k≤d, and (k/d)^k≥exp(−d/euler). Since m/T≤1 and d+1≤euler^d, obtain (3) after absorbing absolute factors (k=0 trivial). No covering cardinality over all contexts/paths is asserted. Fractional path locality suffices.

## 3. Offset PAC-Bayes chaining

For a fixed predictable tree z_t∈[-1,1], bounded centered ξ implies

    E exp( λ Σ ξ z − 2λ² Σ z² ) <=1                      (4)

by conditional Hoeffding, as the underlying σ increment has range length 2 (factor2 is conservative). The prior on z can be integrated, preserving (4). For any probability Q depending on the whole outcome path on a finite prior μ, the elementary log-sum/relative entropy inequality gives pathwise
    E_Q[Σ ξ z−2λΣ z²] <= [ KL(Q||μ)+ log Z ]/λ
where Z=E_μ exp(λΣ ξ z−2λ²Σ z²). Jensen gives E log Z≤0. Crucially this holds for every Q, so the logarithm on the RHS is common to all h; selecting a maximizer at the end needs no union bound over H.

Assume e>0 and let m0=d/e² if ≤T. Consider radii m_j=4^{-j}m0, stopping on first j=J with m_j<1 (then distance 0 exactly; use log mass cost d log(C T) for last). At a given path and h, Q_j is μ conditioned on the ball of radius m_j about b_h. By (3), KL≤d log(C T/max(1,m_j)); for the last exact radius use m=1. The endpoint Q_J equals b_h on path. Take independent products Q_j×Q_{j+1} at adjacent scales. Their KL to μ×μ is the sum; pathwise squared Hamming norm between their two trees is ≤m_j+m_{j+1}≤2m_j. Thus (4) and log-sum bound each increment expectation by
    [2d log(C' T/max(1,m_{j+1})) + log Z_j]/λ_j +4 λ_j m_j .
Choose λ_j=sqrt(d log(C'T/max(1,m_{j+1}))/m_j). After summing, taking sup_h and expectation of the common logarithms, the increment debit is
    C sqrt(d m0 log(C'T/m0)).
This follows since consecutive m's quarter and the logs grow by at most log4, including the final radius; sum of 2^{-j}sqrt(A+j log4)≤C sqrt(A) when A≥1. No random cover approximation is chosen predictably for a hidden h; the KL argument explicitly accounts for end-of-path selection.

For base scale, approximate b_h by Q0, noting Σ b_h≥E_Q0 Σv −m0. Therefore the full offset quantity is at most
    E_Q0[Σ ξ v −(e/2)Σv] + e m0 + telescoping increments .
For the first term (4) with λ=e/4 and v²=v gives expectation of its supremum ≤4 d log(C T/m0)/e (the compensator 2λ=e/2 absorbs the offset). Taking sup_h over the whole displayed estimate is legitimate since all log Z terms depend only on path/common priors. For m0=d/e², e m0=d/e, and chaining costs O((d/e)sqrt(log(C e²T/d))) which is dominated. This proves upper O((d/e)log(euler+e²T/d)). If m0>T, or e=0, simply use unoffset chaining starting with m0=T, base zero tree (indeed every h is within T of it) and omit the first offset debit; the first increment from zero to Q1 costs O(sqrt(dT)) by the same (4), and subsequent increments as above. Trivial T cap handles d≥T. Exact fractional masses and deterministic positive cost of each offset form provide a mathematical rule by the Bellman recursion, not a practical finite-support algorithm.

## 4. Matching lower for all d,T,e

Rank-one class: all-zero plus singletons (label 1 on exactly one possible context, 0 elsewhere), with a special fixed-zero padding context. Ordinary rank exactly 1 since at each varying context the positive fiber is singleton and a depth-one tree exists. Use distinct contexts for successive blocks, and product copies over d disjoint domain groups. The product has rank exactly d: one ordinary full-information mistake per group suffices (predict 0 until the first positive, which identifies the local hypothesis), and independently selectable binary labels at one context in each group shatter depth d. Learner's marginal local policy can be arbitrary. All input tapes in the following randomized adversarial experiments are chosen obliviously; averaging yields a fixed tape with the lower expected loss for each learner.

Let n be the available horizon in one group. For e=0 or small x=e²n, use fair independent labels on one repeated context. If L fair rounds are used, any learner costs at least cL in expectation while the best of constant 0/1 on this context makes (L−|Z|)/2 mistakes, where Z is a sum of L signs. E Z²=L and E Z⁴=3L²−2L<=3L²; Paley–Zygmund gives Pr(|Z|>=sqrt(L/2))>=1/12, so E|Z|>=sqrt(L)/17. Hence expected regret at least sqrt(L)/34−e L. For e=0 take L=n. For e>0 choose L=min(n,floor(1/(4624 e²))) if this is >=2; then e sqrt L<=1/68, proving sqrt(L)/68. If that floor or n is below 2, one fair round costs >=1/4 while comparator can fit it. Use special fixed-zero padding for the remaining rounds, which contributes nonnegative regret. These estimates give Omega(min(sqrt n,1/e)) (e=0 means Omega(sqrt n)), uniformly, including floor cases by absolute constants.

For large x=e²n, use L=floor(log x/(128 e²)), M=floor(n/L) blocks of L identical contexts each, with different contexts in different blocks. Labels are iid 1 with probability p=.5−e=c. Learner's best conditional expected cost is at least c, and baseline all-zero has that same expected loss. If K_i is number of ones in block i, best singleton among the block contexts or allzero improves actual loss over baseline by max(0,max_i (2K_i−L)). Remaining padding contributes no comparator loss. We lower bound this expected gain.

For x>=exp(512) we have e²L>=2, L>=log x/(256 e²), and M>=n/(2L)>=64 x/log x. Let q=.5+e. Under iid Bernoulli q, the event |K−qL|<=eL/2 has probability >=1−1/(e²L)>=1/2 by Chebyshev, and on it 2K−L>=eL. Write likelihood original p divided by tilted q for any such word. Its log at K=qL (linearly interpolated in K) is −L KL(q||p), with slope log(p/q)−log((1−p)/(1−q)). Since p,q∈[1/4,3/4], log(q/p)<=6e (integrate derivative 1/(.5+e)+1/(.5−e)<=6), KL(q||p)=2e log(q/p)<=12e², and slope magnitude<=12e. The event thus has likelihood ratio >=exp(−18e²L), proving probability under actual p of gain >=eL at least .5 exp(−18e²L)>=.5 x^{-1/4}. Our M independent blocks satisfy M times this probability >=1, hence some block has gain >=eL with probability at least 1−exp(−1)>=1/2. Expected gain >=log x/(512 e). For 1<=x<exp(512), the previous shortened fair-prefix bound Omega(1/e) suffices for (1) at rank1, since log(euler+x)<=514; for x<1 it suffices as well because min in (1) is <=sqrt n. These absolute constants need not be optimized.

When T>=d, allocate floor(T/d) rounds to each of d independent groups, plus any fixed-zero padding. All local best functions form one comparator tuple, so expectations add. Since n>=T/(2d), min(sqrt n, log(euler+e²n)/e) is within an absolute factor of min(sqrt(T/d),log(euler+e²T/d)/e), proving the full lower. If T<d, one fair round in each of T fresh groups gives expected regret >=T/4; additional groups retain exact rank d. All witnesses are finite for any fixed parameters.

## 5. Verification scope

Exact finite controls reproduce ordinary rank of the witness product, physical subset-flip fractional path-cover masses and rank decrements for actual adaptive trees, deterministic entropy/mass guards, binomial random-walk fair and biased block expected gains with rational prices, and offset-chain geometric guards. Mathematics, not the finite controls, proves the quantitative theorem. Run bash replay.sh. No practical speedup, limited-feedback, arbitrary c near zero, or model-training result is claimed.
