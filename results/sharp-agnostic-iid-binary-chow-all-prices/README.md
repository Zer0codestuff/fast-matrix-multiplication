# Sharp agnostic IID learning with a reject option: all prices and confidence levels

## 1. Main theorem and comparison

A nonempty total binary benchmark class \(H\subseteq\{0,1\}^X\) has VC dimension \(d\ge1\). Given \(n\ge1\) IID labeled observations from an arbitrary joint law \(P\), a learner can predict 0, 1, or abstain at cost \(c\in[0,1/2]\); an incorrect answer costs 1 and a correct one costs 0. Its risk \(R_c\) may average internal pointwise action randomness, and confidence is over training data (and any training random seed). The comparator \(R_*=\inf_{h\in H}P(h(X)\ne Y)\) cannot abstain. All results are information-theoretic, abstract statistical statements on finite/countable domains or under standard measurability assumptions, not actual model prediction, calibration, implementation, or measured hardware claims.

Let \({\cal R}_{n,d,c,\delta}\) be the worst-class minimax \(1-\delta\) quantile of excess \(R_c-R_*\) (the guarantee uses a nonnegative upper threshold). Fix \(0<\delta\le1/32\), \(L=\log(1/\delta)\), and let \(\rho=1/2-c\). For absolute constants independent of all parameters,
\[
\boxed{
{\cal R}_{n,d,c,\delta}\asymp
\begin{cases}
0, &c=0,\\[2pt]
\displaystyle\min\left\{c,\frac{d}{n}\left(1+\frac{\log(1+nc/d)}{\log(1/c)}\right)+\frac{L}{n}\right\},
       &0<c\le1/4,\\[6pt]
\displaystyle\min\left\{1,\sqrt{\frac{d+L}{n}},
\frac{d\log(e+n\rho^2/d)+L}{n\rho}\right\},
       &1/4\le c\le1/2 .
\end{cases}}
\]
The term divided by \(\rho\) is interpreted as \(+\infty\) at \(\rho=0\). The two expressions agree up to constants at \(c=1/4\). Upper bounds apply to every class; lower bounds use explicit finite classes of exactly the indicated VC dimension (zero-mass points may raise the dimension). The cheap-reject upper uses randomized test-time actions; the expensive-reject upper is deterministic given data. All lower bounds apply to randomized predictors with risk averaging their action randomness.

The principal new behavior is the whole cheap-reject frontier: the sharp improving factor \(\log(1/c)\) on the complexity term, with an unavoidable additive \(d/n\) until saturation at \(c\), while confidence still costs \(L/n\) in the worst case because the marginal is unknown. The expensive-reject frontier also identifies the correct localization inside the logarithm and the sparse-star lower mechanism. This is not a class-specific exact constant or a first-order fixed-\(R_*\) claim.

Prior: Bousquet and Zhivotovskiy, *Fast classification rates without standard margin assumptions*, Information and Inference 10(4), 2021 [DOI and primary paper](https://doi.org/10.1093/imaiai/iaab010) (Theorem 2.1, §4.3; [primary text](https://www.research-collection.ethz.ch/server/api/core/bitstreams/961c1061-974f-47f7-9fc8-dcb3f6c316e5/content)). Their bound for \(p=1/2-c\) is \(O((d\log(en/d)+\log(1/\delta))/(np))\); in §4.3 they explicitly cap the algorithm at \(p=1/4\) for cheaper rejection. The present strong-mixability/dual/martingale proof does not cap that gain; it gives a growing \(\log(1/c)\) improvement in complexity and matches the actual joint lower bound. Their midpoint disagreement method is credited as the starting geometry of §4, not a new structural idea in isolation. Puchkin–Zhivotovskiy [arXiv:2102.00451](https://arxiv.org/abs/2102.00451) study active queries; not this passive minimax frontier. Neu–Zhivotovskiy, *Fast Rates for Online Prediction with Abstention*, COLT 2020, study expert sequential regret; their near-half-cost dependence is not an IID VC sample/confidence characterization. Dughmi–Kalayci–York [arXiv:2405.05190](https://arxiv.org/abs/2405.05190) analyze ordinary transductive-to-PAC conversion, whose generic additive-confidence cost is quadratic. Our positive absolute-excess tilt supports a different linear confidence conversion. [arXiv:2611.40653](https://arxiv.org/abs/2611.40653), *Answer or Abstain: The Sample Cost of a Confidence Threshold* (November 2026), is a detailed **realizable** panel/profile and confidence analysis, not the agnostic minimax in this theorem. General Massart sparse-star methods are known (Massart–Nédélec 2006; Zhivotovskiy–Hanneke 2018), and credited here; the lower must account for cheap abstention and the larger permitted candidate list. Direct post-proof arXiv/GitHub/2025–26 searches found no equal-scope agnostic all-price/all-confidence theorem.

## 2. Strong finite-expert mixability for cheap rejection

For \(0<c\le1/4\) fix
\[
\lambda=1/16,\quad \eta=\log(1/c)/16,\quad a=\eta(1+\lambda),\quad b=\eta(1-\lambda),\quad
D=1-e^{-b(1-c)},\quad E=e^{ac}-1.
\]
Represent a randomized action by its loss pair \(x=(x_0,x_1)\) in the triangle with vertices \((0,1),(1,0),(c,c)\). For a binary expert's loss \(\ell_e(y)\in\{0,1\}\), put
\[
g(x_y,\ell_e)=x_y-\ell_e+\lambda |x_y-\ell_e|.
\]
For any distribution of expert predictions there exists an action satisfying, for either label \(y\),
\[
\tag{1}\sum_e p_e e^{\eta g(x_y,\ell_e(y))}\le1.
\]

Proof: let \(p\in[0,1/2]\) be the probability of the minority label (choose either if tied). Predict the majority label with probability \(1-r\), abstain with probability \(r=\min(1,pD/((1-p)E))\). At the majority outcome its loss is \(cr\), and the left side in (1) is
\((1-p)e^{acr}+p e^{-b(1-cr)}\).
Convex interpolation \(e^{acr}\le1+rE\) and \(1-cr\ge1-c\) show this is at most \(1+(1-p)r E-pD\le1\). At the minority outcome the loss is \(1-(1-c)r\), and the left side is
\(p e^{a(1-(1-c)r)}+(1-p)e^{-b(1-c)r}\).
For \(r<1\), bound the first exponential by \(e^a\), the second by \(1-rD\); the result is at most \(1+p(e^a-1)-(1-p)rD\le1\) provided \((e^a-1)E\le D^2\). For \(r=1\), both actions have loss \(c\) and the left side decreases as the fraction of wrong experts grows; the already-proved majority inequality implies the minority one as well.

The numerical condition holds uniformly. Write \(t=\log(1/c)\ge\log4\), \(a=17t/256,\ b=15t/256\). Using \(e^z-1\le ze^z\), \(1-e^{-z}\ge z/(1+z)\) and \(1-c\ge3/4\), the ratio \((e^a-1)E/D^2\) is at most
\[
(17/15)^2(4/3)^2 e^{-(1-85/1024)t}(1+15t/256)^2 .
\]
This decreases for \(t\ge\log4\), since the log derivative is at most \(-939/1024+30/256<0\), and at \(t=\log4\) is less than \(0.77\) (e.g. bound \(\log4\) between \(1.38\) and \(1.39\) in the respective monotone factors). Thus (1) is valid including \(p=0\).

For \(N\) fixed binary experts, start weights \(1/N\), choose the actual action from (1) on every observation, and update expert weights by multiplication by \(e^{\eta g}\), with the normalized old weights used to select the action. Their unnormalized total never grows, so every expert on every label path satisfies
\[
\tag{2}\sum_{i=1}^{m} g(x_{i,y_i},\ell_e(y_i))\le\frac{\log N}{\eta}.
\]
It is important that the positive **absolute excess** term is in (2), and the comparator is an actual expert even if not the best on that path.

## 3. From finite-expert tilt to high-confidence VC learning

### 3.1 Transductive minimax with a comparator in the adversary's state

Fix a list of \(m\) unlabeled instances \(U=(x_1,\ldots,x_m)\), with a finite trace bank of \(N=|\{h|_U:h\in H\}|\) binary vectors (repeats allowed). A transductive strategy chooses a triangle-valued action based on a missing index and the other \(m-1\) observed labels. Its loss on a state \((y,e)\) is the sum over held-out positions of \(g(x_{i,y_i},1_{e_i\ne y_i})\). The adversary is allowed every full label vector and every trace \(e\), not just an empirical minimizer. Against **any** probability distribution on these finite states, the Bayes-optimal choice at position \(i\) conditional on all other labels can do no worse in expected tilted loss than the sequential expert strategy that sees only the earlier labels in the fixed order (the learner never sees \(e\) in either case). Summing those conditional Bayes inequalities and (2) gives Bayes value at most \(\log N/\eta\) for every adversary prior. The choice space is a finite product of compact convex triangles, \(g\) is convex in the action's loss coordinate, and the adversary's mixed state simplex is finite. Minimax therefore gives a single strategy with
\[
\tag{3}
\sum_{i=1}^m [z_i+\lambda|z_i|]\le\frac{\log N}{\eta},\qquad
z_i=x_{i,y_i}-1_{e_i\ne y_i},
\]
simultaneously for all states. Symmetrize over permutations by averaging loss pairs; convexity preserves (3). Thus the predictor is defined on a training multiset and a query instance, even with repeated instances or conflicting noisy labels. No probability-of-a-signed-excess inference was used.

### 3.2 Reverse and forward exponential conversion

On \(n\) IID observations, \(n\ge2\), for each \(t=\lfloor n/2\rfloor+1,\ldots,n\), construct the predictor \(h_{t-1}\) via (3) from the first \(t-1\) labeled observations and any query \(X\). Fix any deterministic comparator \(h^*\in H\), write \(R(h^*)=P(h^*(X)\ne Y)\), and let \(z_t\) denote the difference of the expected action loss of \(h_{t-1}\) on observation \(t\) and the binary loss of \(h^*\) there. It lies in \([-1,1]\).

In the reverse filtration that reveals the last observations in order and the unordered remaining prefix, the next removed example is uniform in that prefix by exchangeability. Permutation invariance and (3) give the conditional bound
\(\mathbb E_{\rm rev}[z_t+\lambda|z_t|]\le b_t\), where \(b_t=\log(\max_U |\{h|_U:h\in H\}|)/(\eta t)\).
In the ordinary forward filtration \(\mathbb E_{\rm fwd} z_t=R_c(h_{t-1})-R(h^*)\).

Take \(\alpha=\lambda/8\) and \(u=z+\lambda |z|/2\). For all \(|z|\le1\),
\[
 e^{\alpha u}\le1+\alpha(z+\lambda|z|),\qquad
 e^{-\alpha u}\le1-\alpha z .
\]
Indeed \(|\alpha u|\le1\), \(e^w\le1+w+w^2\) there, and the quadratic bound \(\alpha^2(1+\lambda/2)^2 |z|\le\alpha\lambda|z|/2\) proves both. Iterating conditional expectations in the two filtrations yields respectively
\[
\Pr\left\{\sum_t u_t>\sum_t b_t+\log(2/\delta)/\alpha\right\}\le\delta/2,\qquad
\Pr\left\{\sum_t[\mathbb E_{\rm fwd}z_t-u_t]>\log(2/\delta)/\alpha\right\}\le\delta/2.
\]
For the second, \(e^{\alpha\mathbb E z}\mathbb E e^{-\alpha u}\le e^{\alpha\mathbb E z}(1-\alpha\mathbb E z)\le1\). For the first, the corresponding conditional exponential bound is \(\le e^{\alpha b_t}\). No independence between different predictions is assumed. The reverse conditioning includes the unordered prefix and already removed observations; multiplying reverse conditional bounds in that filtration is legitimate.

Return the pointwise uniform mixture of the action distributions of \(h_{t-1}\) over the indicated late prefixes. Its risk is exactly the corresponding average. The two inequalities and Sauer's lemma show with probability \(1-\delta\),
\[
\tag{4}
R_c(\widehat h)-R(h^*)\le C\frac{d\log(e+n/d)/\log(1/c)+\log(2/\delta)}{n}.
\]
The trace bound \(\log|H|_U|\le C d\log(e+m/d)\) also holds when \(d\ge m\) by using \(2^m\). If the infimum is not attained, apply the same bound to comparators with risks decreasing to \(R_*\); the corresponding guarantee events decrease to the desired event, so continuity from above preserves their probability. For \(n=1\) always abstain. Select between (4) and always abstaining using only the parameters. Since \(R_*\ge0\), the latter has excess at most \(c\). On \(nc/d\ge1\), \(\log(e+n/d)\asymp\log(1/c)+\log(1+nc/d)\); on \(nc/d\le1\), the claimed upper is \(O(c)\). This proves the cheap-reject upper, including all confidence levels.

## 4. Expensive rejection: localized disagreement

For \(1/4\le c<1/2\) and \(\rho=1/2-c\), ordinary VC empirical minimization gives \(O(\sqrt{(d+L)/n})\) high-confidence excess (standard VC entropy integral without the elementary Sauer logarithmic loss). Also always abstaining is safe at excess at most \(1/2\). We prove the remaining fast bound \(C A/\rho\) with \(A=[d\log(e+n\rho^2/d)+L]/n\).

We record the local deviation input. For \(h,k\in H\), let \(q=P(h\ne k)\), \(\Delta=R(h)-R(k)\), and hats denote empirical quantities. Both their pointwise indicator and signed loss difference have squared \(L_2(P)\) norm \(q\). Their uniform \(L_2\) metric entropy is \(O(d\log(C/\varepsilon))\) by the ordinary VC packing bound for \(H\), product covers, and the pointwise Lipschitz dependence on two binary vectors. The local maximal inequality of van der Vaart–Wellner, *A local maximal inequality under uniform entropy*, Electron. J. Stat. 2011 [primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC3299941/), Theorem 2.1, bounds the expected sup deviation on \(q\le u\) for either class by
\[
C\left[\sqrt{u d\log(e/u)/n}+d\log(e/u)/n\right]\quad(0<u\le1).
\]
Indeed its entropy integral at \(\sqrt u\) is \(O(\sqrt{u d\log(e/u)})\), and the second term of that inequality after \(1/\sqrt n\) normalization is the squared integral divided by \(nu\). The bounded-class Talagrand/Bousquet inequality adds at most a constant times \(\sqrt{u s/n}+s/n\) and the displayed expectation bound at failure \(e^{-s}\) (absorb the mixed square root by AM–GM). These classical empirical-process tools are the only analytic inputs to the following localization.

Put \(q_0=C_0 A/\rho^2\) for a sufficiently large absolute constant \(C_0\). If \(q_0\ge1/100\), then the square-root or unit bound already gives \(O(A/\rho)\), since \(A\ge\rho^2/(100C_0)\), \(A\ge(d+L)/n\). Otherwise peel the population disagreement into \(q\le q_0\) and \(2^{j-1}q_0<q\le2^j q_0\), capping upper radius at 1. Apply the local result at each upper radius and confidence parameter \(s=L+(j+3)\log 2\). The sum of failure probabilities is at most \(\delta\) over both functions and all shells. Since \(\log(e/q_0)\le C\log(e+n\rho^2/d)\) and \(j+1\le C2^j\), the root terms are bounded by \(C\sqrt{\max(q,q_0)A}\) plus at most \(C\sqrt{2^j q_0\,j/n}\), both bounded by \((\rho/200)\max(q,q_0)\) for sufficiently large \(C_0\). The linear terms \(C[d\log(e/q_0)+L+j]/n\) are also bounded by \((\rho/200)\max(q,q_0)\), using \(A\ge L/n\), \(\rho\le1/4\) and the definition of \(q_0\). Enlarging \(C_0\), we have simultaneously
\[
\tag{5} |q-\widehat q|,\quad|\Delta-\widehat\Delta|
 \le(\rho/100)\max(q,q_0).
\]

Choose empirical ERM \(h_0\); form candidates \(k\) with \(\widehat R(k)-\widehat R(h_0)\le (\rho/4)\widehat q(k,h_0)\), and choose \(h_1\) among them maximizing \(w=\widehat q(h_1,h_0)\). Finite traces ensure choices. Any true comparator within \(\xi\le\rho q_0/100\) of the infimum belongs to the candidate set if \(q_*=P(h_*,h_0\text{ differ})\ge q_0\): by (5) its empirical risk gap is at most \(\xi+(\rho/100)q_*\), and empirical disagreement is at least \((1-\rho/100)q_*\). Otherwise its disagreement is small. This yields
\[
R(h_0)-R_* \le C\rho \max(w,q_0)/100
\]
where one can take \(C=3\): indeed \(q_*\le\max(q_0,w/(1-\rho/100))\), and compare via ERM and (5), then infimize in \(\xi\).

If \(w<10 q_0\), return \(h_0\) with excess \(O(\rho q_0)=O(A/\rho)\). Otherwise its selected partner has \(q=P(h_0\ne h_1)\) between \(w/2\) and \(2w\), and true risk difference \(\Delta=R(h_1)-R(h_0)\le\rho w/4+2\rho w/100\). On their disagreement set their errors have complementary indicators regardless of stochastic labels. Abstaining there and predicting \(h_0\) elsewhere reduces \(h_0\)'s risk by exactly \(\rho q-\Delta/2\ge0.36\rho w\) using \(q\ge w/2\), larger than its possible excess \(0.03\rho w\). Thus the returned deterministic selective rule is at least as good as the benchmark in this case. This gives the fast bound. Selecting the best *a priori* parameter bound among this, the ordinary square-root bound, and always abstaining proves the upper. At \(\rho=0\) use the ordinary agnostic bound.

## 5. Lower bounds: reusable finite-star and testing mechanism

All constants below can be chosen absolute; lower bounds at fixed small failure probability extend to all smaller \(\delta\). We explain both costs and actual confidence terms. A basic finite class is a product of \(d\) blocks of \(M\ge2\) points, one positive index per block, all others negative, and a fixed negative dummy. It has VC dimension exactly \(d\): at most one point per block can be simultaneously shattered, and each block's single chosen coordinate can have either label by using another point if needed. The marginal gives each block total mass \(w/d\) uniform on its \(M\) points, dummy mass \(1-w\). The hidden positive indices \(V_g\) are independent uniform on their blocks. Optionally flip each true label with independent probability \(r\); the benchmark contains the Bayes rule. With noise margin \(h=1-2r\), a wrong answer has excess \(h\) and rejection has excess \(c-r=h/2-\rho\) relative to this optimal benchmark. These are nonnegative in every construction below.

For a predictor with pointwise action probabilities, define a candidate list in each block by including points with probability at least \(1/2\) of a nonzero action (positive or reject). Missing \(V_g\) forces at least half the wrong-answer cost there. Every listed negative point incurs at least half the smaller of the wrong-answer and rejection excess. If that smaller excess is \(a_0\), then list size exceeding \(K h/a_0+1\) also forces block excess at least a constant times \(wh/(dM)\), since at most one list point is positive. Here \(K\) is any sufficiently large numerical constant. Thus a block can avoid that excess only by identifying its hidden index within a list of size at most \(\ell=\lceil K h/a_0+1\rceil\).

For independent block indices, the mutual information between \(V_g\) and the full training transcript (even conditional on all other indices or including the learning seed) is at most
\[
\tag{6}
I_g\le \frac{n w}{dM}\operatorname{kl}(\operatorname{Bern}(1-r)\,\|\,\operatorname{Bern}(r)).
\]
To see this, condition on the other indices, and compare the experiment for each \(V_g=i\) to the reference which has only negative labels in block \(g\) with the same noise rate; all other points have identical laws. The average KL to this reference dominates the mutual information. The ordinary list Fano inequality for list size \(\ell<M\) gives success probability at most \((I_g+\log2)/\log(M/\ell)\) (via conditional entropy, split on list membership). An algorithm returning a longer list can be treated as failure in this test, since its block already incurs the stated excess. If this ratio is bounded by \(1/2\), a constant fraction of blocks fail in expectation. Without any inter-block independence of predictions, their count is bounded by \(d\), so with constant probability at least a positive constant times \(d\) blocks fail; total excess at least a constant times \(wh/M\). Averaging over the hidden index vector gives an actual instance with that failure probability.

### 5.1 Expensive rejection, dimension

For \(c\ge1/4\), use \(0<h\le3/4\) with \(h\ge3\rho\). Then \(c-r\ge h/6\) and the KL in (6) is at most \(C h^2\). For \(x=n\rho^2/d\) exceeding a sufficiently large fixed numerical constant, choose \(h=3\rho,\ w=1,\ M=\lceil C_1 x/\log(e+x)\rceil\) with large fixed \(C_1\). The allowed list size is a numerical constant; \(\log(M/\ell)\ge c_1\log(e+x)\) and (6) is at most \(C\log(e+x)/C_1\). The list failure bound applies and yields excess \(\Omega(d\log(e+x)/(n\rho))\).

For \(x\) below that fixed constant (including \(\rho=0\)), use \(d\) independently signed single points plus dummy, with total informative mass \(w\) and the full \(d\)-bit benchmark. Take
\(h=\min(3/4,\max(3\rho,\frac1{10}\sqrt{d/n}))\),
\(w=\min(1,c_2 d/(nh^2))\) with small absolute \(c_2\). Each sign has transcript KL between its two choices at most \(C nwh^2/d\le Cc_2\), even revealing all other signs. Guessing the sign by the larger prediction probability of its two binary labels, a wrong guess means correct action probability at most \(1/2\); the block incurs at least \(wh/(12d)\) excess. Le Cam and the same bounded-count argument give constant-probability excess \(\Omega(wh)=\Omega(\min(1,\sqrt{d/n}))\) since \(x\) is bounded by an absolute constant. Together the dimension lower is
\[
\Omega\left(\min\{1,\sqrt{d/n},d\log(e+n\rho^2/d)/(n\rho)\}\right).
\]

### 5.2 Expensive rejection, confidence

Use one informative point of mass \(w\) with unknown label sign as in the preceding construction, and dummy. Set
\(h=\min(3/4,\max(3\rho,\frac1{10}\sqrt{L/n}))\),
\(w=\min(1,c_3 L/(nh^2))\).
The two training laws have KL at most \(C c_3 L\). Bretagnolle–Huber implies an equal-prior decision error at least \(\tfrac14 e^{-C c_3 L}\), which exceeds \(\delta\) for sufficiently small numerical \(c_3\) and all \(\delta\le1/32\). A wrong sign decision incurs excess \(\ge wh/12\). This yields \(\Omega(\min(1,\sqrt{L/n},L/(n\rho)))\); add zero-mass independent points to make VC dimension exactly \(d\).

The maximum of these two lower expressions is comparable to the single expression in §1. If \(n\rho^2<d+L\), at least one of \(d,L\) is \(\ge n\rho^2/2\), where its square-root/cap term agrees with its own minimum up to constants, and dominates the combined square-root/cap. Otherwise both individual fast terms are at most a constant times their corresponding square-root terms (\(\log(e+x)/\sqrt x\) is bounded for \(x\ge1\)); the combined fast term is their sum, with the cap. This proves the expensive-reject lower.

### 5.3 Cheap rejection, dimension and the larger-list effect

Let \(0<c\le1/4\), \(H_c=\log(1/c)\), \(x=nc/d\). First prove baseline \(\Omega(\min(c,d/n))\) without any noise. Use the block class with \(w=1\), \(r=0\), \(M=\lceil C_4(1/c+n/d)\rceil\) with large constant \(C_4\). A longer list than \(K/c+1\) already costs a constant times \(1/(dM)\). Otherwise the hidden positive must be included among at most \(K/c+1\) points. With probability at least \(1-n/(dM)\) the true positive in the block has never been sampled, and with probability at least \(1-4n/(dM)\) the total number of draws from that block is at most \(M/4\), by Markov. Conditional on the full transcript and the positive not being seen, its index is uniform on the unseen positions in this block (the marginal is fixed, other blocks independent). The small list covers at most \(1/4\) of these if \(C_4\) is large. Thus block failure probability is constant and the bounded-count argument gives the baseline, since \(1/M\asymp\min(c,d/n)\).

For the growing logarithmic regime \(\log(1+x)\ge 8H_c\), use instead \(r=c/4,\ h=1-c/2,\ w=1\), and
\[
 M=\left\lceil C_5\,\frac{nH_c}{d\log(e+x)}\right\rceil .
\]
Now rejection excess \(c-r=3c/4\), wrong-answer excess \(h\ge7/8\); the allowed list size is \(O(1/c)\), not a constant. The Bernoulli KL in (6) is at most \(C H_c\). Moreover \(M c\ge C_5 x H_c/\log(e+x)\), so in this regime \(M>\ell\) and \(\log(M/\ell)\ge c_4\log(e+x)\) for an absolute \(c_4>0\) and large numerical \(C_5\) (use \(\log x\ge8H_c-O(1)\), \(\log\log(e+x)\le\frac12\log x+O(1)\)). Choose \(C_5\) large so (6) plus \(\log2\) is at most half the list denominator. Then with constant failure probability the excess is \(\Omega(1/M)=\Omega(d\log(e+x)/(nH_c))\). When \(\log(1+x)<8H_c\) the baseline already matches the dimension expression up to constants. Thus for every cheap price the dimension lower is \(\Omega(\min\{c,(d/n)(1+\log(1+x)/H_c)\})\).

### 5.4 Cheap rejection, sharp confidence despite cheap uncertainty

The marginal cannot be assumed known. Use a single block of \(M\ge100(n+1)\) points, benchmark the \(M\) positive-singletons (VC 1), and choose the true positive index \(V\) uniformly. Assign its point mass \(q=\min(c/16,L/(16n))\), and assign every other point mass \((1-q)/(M-1)\). Labels are deterministic; the comparator risk is zero. With probability \((1-q)^n\ge e^{-2nq}\ge e^{-L/8}\) the positive has not been observed. Given the full ordered transcript on that event, \(V\) is uniformly distributed among unseen points: the likelihood of each sequence of negative points is the same for every unseen candidate.

Condition also on the learner's seed. If its average probability of a nonzero action over the unseen points is at least \(1/4\), the total negative-point contribution to the actual risk is at least \(c(1-q)[(M-n)/4-1]/(M-1)\ge c/8\), regardless of the hidden index. Otherwise at least half the unseen indices have probability of predicting 0 larger than \(1/2\); conditional on the transcript, with probability at least \(1/2\) the true positive is such an index and risk at least \(q/2\). In either case \(\Pr(R_c\ge q/2)\ge\tfrac12 e^{-L/8}>\delta\). This is an actual deterministic-label lower bound with *unknown common-domain marginal*, even allowing randomized rejection. It gives the confidence term \(\Omega(\min(c,L/n))\), not multiplied by \(c\); unused points again raise the dimension to exactly \(d\). Combined with §5.3 via maximum, the two lower bounds give the stated sum-and-cap expression up to a factor two.

## 6. Reproduction and limits

The accompanying standard-library replay verifies rational interval guards for strong mixability and both exponential martingale inequalities, concrete finite weighted expert sequences and their potentials, exact risk on actual abstention regions, the small-price list/hidden-index constructions with physical finite laws and posterior uniformity, and the parameter scale relations. The asymptotic statements are proved above, not inferred from finite experiments. No computational runtime or hardware result is asserted. Run the exact fixture and SHA checks with `bash replay.sh`.
