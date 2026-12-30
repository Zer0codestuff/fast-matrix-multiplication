# Complete universal agnostic confidence frontier: exact-zero attainment and sharp quantile rates

Candidate theorem (December 30, 2026). Pure abstract IID statistical classification, countable discrete spaces, unrestricted total prediction, 0–1 loss. No concrete model, optimizer, actual dataset, or hardware benchmark.

## 1. Statement

Let $X,Y$ be nonempty countable discrete spaces and let $H\ne\varnothing$ be any class of total classifiers $X\to Y$. An IID learning rule may return a classifier outside $H$ and may use internal randomization. Each output is a total classifier; the probability statements below include both the training sample and the learner's random seed. Write
\[
 L_H(P)=\inf_{h\in H}P(h(X)\ne Y),\quad L_*(P)=\inf_{h:X\to Y}P(h(X)\ne Y),
 \quad Z_n(P)=(L_P(\widehat h_n)-L_H(P))_+.
\]
We use the nonnegative positive part to define
\[
 q_\delta(n,P)=\inf\{u\ge0:\Pr(Z_n(P)>u)\le\delta\}.
\]
In particular $Z_n=0$ means that the classifier attains **or beats** the in-class benchmark, not necessarily Bayes optimality when the benchmark is misspecified.

The usual infinite multiclass Littlestone and DSL trees are those of Hanneke–Moran–Zhang (COLT 2023, Definitions 5–7): every finite path is realized in $H$. A positive eluder chain means a sequence $(x_i,y_i)$ with witnesses $h_i\in H$ matching all labels $y_j$ at $x_j$ for $j<i$ but failing at $i$. For an infinite chain all $x_i$ are distinct. All little-o upper bounds below may have a distribution-dependent speed. A matching lower "no faster fixed profile" means that for every proposed nonnegative deterministic target profile of the stated smaller order and every learner there is **one fixed** law $P$ with violations along infinitely many sample sizes.

**A. Exact-zero attainment and its failure exponent.**
1. In the absence of an infinite Littlestone tree, for every chosen nonnegative $\psi(n)=o(n)$ one learner satisfies $\Pr(Z_n(P)>0)\le e^{-\psi(n)}$ eventually for every $P$. Hence for any confidence schedule $\delta_n$ with $\log(1/\delta_n)=o(n)$ there is a learner whose $q_{\delta_n}(n,P)$ is identically zero for sufficiently large $n$, distribution-dependently. Choosing a summable failure profile also gives eventual exact nonpositive excess almost surely.
2. Within case 1, all tie-breakings of exact proper ERM achieve $\Pr(Z_n(P)>0)\le C_P e^{-c_Pn}$ if there is no infinite positive eluder chain. Conversely an infinite positive eluder chain rules out an exponential failure bound on all distributions, even for an improper learner. More precisely, every learner has a fixed law $P$ and a function $\psi=o(n)$ such that its exact-zero failure is at least $e^{-\psi(n)}$ infinitely often. This is the near-exponential failure regime, not a claim that one learner meets every subexponential failure target simultaneously. A nontrivial class cannot achieve faster than exponential probability of failure (a singleton class has zero failure).
3. If an infinite Littlestone tree exists, **every** learner has a fixed deterministic-label distribution with $L_H=L_*=0$ for which $\Pr(Z_n(P)>0)=1$ at every finite $n$. In particular no positive confidence level gives an eventual exact-zero quantile on all distributions.

Thus the absence of an infinite Littlestone tree exactly characterizes universally achievable eventual exact nonpositive excess in probability (and also almost surely), and the failure probability in that regime has an exponential / near-exponential split.

**B. Complete fixed-confidence quantile trichotomy.** Fix any $0<\delta\le1/32$.
* No infinite Littlestone tree: the universal quantile is eventually zero, as above.
* An infinite Littlestone tree but no infinite DSL tree: there is a learner with $q_\delta(n,P)=o(n^{-1/2})$ for every $P$; every learner and every nonnegative fixed $s(n)=o(n^{-1/2})$ has a fixed $P$ with $q_\delta(n,P)>s(n)$ infinitely often (indeed violations at fixed positive probability).
* An infinite DSL tree: there is a universally consistent learner with $q_\delta(n,P)\to0$ for every $P$, but every learner and every nonnegative fixed $s(n)\to0$ has a fixed deterministic-label $P$ with $q_\delta(n,P)>s(n)$ infinitely often.

**C. Growing-confidence sharp scale for arbitrary countable alphabets.** Let $0<\delta_n\le1/32$, $\lambda_n=\log(1/\delta_n)=o(n)$. In the infinite-Littlestone/no-infinite-DSL regime an unrestricted learner satisfies
\[
 q_{\delta_n}(n,P)=o\left(\sqrt{\lambda_n/n}\right)
\tag{1}
\]
for every fixed $P$, including countably infinite alphabets, with no bound on the number of labels at any instance. The alphabet-independent confidence amplifier uses a single candidate bank, a nested family of plurality/individual hybrids and variance-sensitive validation against a common reference. If there is an infinite Littlestone tree, for every learner and every nonnegative fixed $s(n)=o(\sqrt{\lambda_n/n})$ there exists a fixed law $P$, with Bayes risk attained in the infimum over $H$, such that $\Pr(Z_n(P)>s(n))>\delta_n$ infinitely often. The infinite DSL lower is even stronger: it violates every fixed target $s(n)\to0$ at confidence bounded away from zero, hence for these schedules as well. A countable-label universal learner always has quantiles tending to zero for subexponential confidence schedules. Thus the fixed-confidence trichotomy extends to every prescribed subexponential confidence schedule, with the displayed sharp super-root quantile scale, in the entire countable-label setting.

All statements refer to the IID universal model, not uniform distribution-free sample bounds. Rejection, properness, active labels, and empirical optimization computation time are not part of this theorem.

### Direct comparison

[Bousquet, Hanneke, Moran, van Handel, Yehudayoff, A Theory of Universal Learning](https://arxiv.org/abs/2011.04483), STOC 2021, and [Hanneke, Moran and Zhang, Universal Rates for Multiclass Learning](https://arxiv.org/abs/2307.02066), COLT 2023, Definitions 5–7/Theorem 8, characterize expected realizable learning curves via these trees. [Hanneke and Moran, A Theory of Universal Agnostic Learning](https://arxiv.org/abs/2601.20961), current primary PDF, Theorems 19, 22, 23 and main theorem, proves the expected-risk binary agnostic tetrachotomy, including the eluder likelihood and noisy Littlestone testing lower. Those ideas are credited explicitly in §§3–4 below; moreover, the direct binary proof already obtains exact nonpositive excess on high-probability events (in the current PDF, p.24 for misspecified and p.30 for Bayes-realizable laws), not just an expected-risk bound. We therefore do not claim a new binary zero-attainment mechanism. The novel scope is the countably multiclass exact-zero iff, the full fixed/growing-confidence quantitative frontier with one fixed-distribution lower, and the alphabet-independent confidence amplifier that preserves the little-o root improvement. The authorized [previous public multiclass expected-risk theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/97236ea61a8add6a083e7652844ecc8632ceddad/results/universal-agnostic-multiclass-complete-tetrachotomy/README.md), commit 97236ea6, establishes the **positive-part** upper needed here: when no infinite DSL tree exists, on Bayes-realizable $P$ its nonnegative excess has expectation $o_P(n^{-1/2})$, and on misspecified $P$ the positive part is at most $C_P\exp(-c_P\sqrt n)$ in expectation. We cite that result rather than re-proving its expected-risk algorithm. [Hanneke–Xu, Universal Rates of ERM for Agnostic Learning](https://arxiv.org/abs/2506.14110), COLT 2025, concerns expected excess of worst-tie ERM, and the authorized [proper-fast theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/6f0a2ceb/results) already supplies the no-positive-chain ERM exponential gap and the related likelihood proof. We do not present either as new here. Current targeted arXiv/GitHub/2025–26 searches found no equal-scope agnostic universal confidence characterization, including eventual exact benchmark attainment and simultaneous arbitrary confidence schedules.

## 2. A countable Bayes-candidate lemma and exact-zero upper

Represent a total classifier by its agreement graph $\Gamma_h=\{(x,h(x)):x\in X\}$ in the compact metrizable countable product $\{0,1\}^{X\times Y}$. Put $K_H=\overline{\{\Gamma_h:h\in H\}}$. Every member of $K_H$ is the graph of a partial labeling: two different labels at one instance is a clopen constraint that cannot occur in any $\Gamma_h$. A finite set of agreements in a closure graph is literally realized by some member of $H$, by the definition of closure.

Call two partial graphs compatible if they do not assign two different labels at the same instance. Any pairwise compatible family extends jointly to a **total function** by taking its union and arbitrarily assigning a fixed label at every still-undefined instance. For a family $S\subseteq K_H$, say it has a countable total covering family if it is covered by countably many compatibility classes each so extended (equivalently, every $g\in S$ is a subset of some total graph on a single countable list).

**Lemma.** $K_H$ has a countable total covering family if and only if $H$ has no infinite multiclass Littlestone tree.

Proof. Countable total coverability is closed under subsets and countable unions. Suppose $S\subseteq K_H$ is not countably coverable. Take a countable base of the product topology, and delete from $S$ the union of all basic-neighborhood intersections that are countably coverable. The deleted part is countably coverable. If the remaining core were pairwise compatible, it would have one joint total extension, a contradiction. Thus there are incompatible $g,h$ in the core, with different defined labels $y_0,y_1$ at the same $x$. Intersect $S$ with each positive cylinder containing the indicated pair $(x,y_i)$. These are basic clopen neighborhoods and each retained family is still not countably coverable by the core definition. Recursing on the two child families defines an infinite binary tree of instance labels and distinct edge labels. At every finite path the retained family is nonempty; its graphs contain all the finite path constraints, which are realized by $H$. This is an infinite Littlestone tree. Conversely, along any infinite tree path the finite positive cylinders have nonempty intersection in the compact $K_H$. Graphs obtained for two different infinite paths assign different labels at their first divergent node, so are incompatible. There are continuum many paths, and no total function extends more than one of those graphs. A countable total covering family is impossible. The argument is purely set-theoretic on countable $X,Y$; it makes no claim about finite disambiguation size, preservation of finite dimensions, or uncountable label spaces.

Assume now no infinite Littlestone tree and choose one countable list of total covering candidates. Adjoin all total functions that are arbitrary on some finite subset of $X$ and predict one fixed label elsewhere; the combined list remains countable. The second list has Bayes risk as the infimum of its risks for every $P$: on any finite set of positive-mass instances choose optimal conditional labels and approximate the Bayes rule on more and more instances. For a countable label law, its largest atom is attained whenever the conditional mass is one, so Bayes labels exist at every positive-mass instance.

For a Bayes-realizable law ($L_H=L_*$), the functional $g\mapsto P(g)$ is continuous on $K_H$ by uniformly truncating the countable atom sum. Its maximum is $1-L_H=1-L_*$. Every maximizing graph must assign a Bayes label at each positive-mass instance: omitting one such instance or assigning a nonoptimal label loses a strictly positive summand relative to the Bayes sum. Hence at least one covering candidate is Bayes-optimal for this law. For misspecified $P$ ($L_H>L_*$), at least one candidate from the finite-modification list has risk strictly below $L_H$.

Given $\psi=o(n)$, nonnegative, use the first $n$ candidates (or all if fewer), choose the earliest one whose empirical error is within
\[
 t_n=\sqrt{8(\psi(n)+\log(2n)+1)/n}\to0
\tag{2}
\]
of the minimum empirical error. The finite prefix scores all have empirical deviation at most $t_n/2$ with probability at least $1-e^{-\psi(n)}$ by Hoeffding and a union bound. Under a Bayes-realizable law, let $i_*$ be the first Bayes-optimal candidate in the entire countable list. It belongs to the prefix eventually; it is empirically within $t_n$ of the minimum on the event. The selected index is at most $i_*$. All earlier (if any) candidates have strictly positive gaps, and once $2t_n$ is less than the smallest one, they cannot be selected on this event. Thus the output is Bayes-exact. Under a misspecified law, once the prefix contains a candidate beating $L_H$ by a fixed positive gap, the selected candidate has risk at most that candidate's plus $2t_n$ on the event, hence is below $L_H$ eventually. This proves part A.1, including the almost-sure consequence by Borel–Cantelli for $\psi(n)=3\log(n+1)$.

For an arbitrary class (even with an infinite Littlestone tree), the finite-modification list alone and empirical minimization over its first $n$ candidates have risk within any fixed positive tolerance of Bayes with exponentially small failure for sufficiently large $n$, distribution-dependently. Indeed a fixed near-Bayes finite modification lies in the list, and a fixed-deviation union bound over the prefix applies. Thus the quantile tends to zero under every confidence schedule with $\log(1/\delta_n)=o(n)$, proving the consistency upper in the slow regime.

## 3. Exact-zero lower and its exponential / near-exponential split

No positive eluder chain implies exponential ERM failure by the positive gap argument of the cited proper-fast result (§5 there): if strictly suboptimal total graphs have scores tending to the supremum, pass to a convergent subsequence in the countable product, with maximizing partial limit $g$. If infinitely many graphs miss a positive-mass agreement of $g$, coordinatewise convergence recursively supplies witnesses agreeing on all previously chosen omitted pairs and missing one more, an infinite positive eluder chain. Otherwise they eventually contain all positive-mass agreements of $g$ and cannot be strictly suboptimal. This proves the fixed positive gap. Uniform empirical agreement deviations have exponentially small fixed-deviation tails under a fixed discrete law (truncate to finitely many atoms for mean convergence, then bounded differences). So all ERM outputs are actual population-optimal eventually except on exponential-probability failure events.

If a class has two distinct possible labels at an instance, consider two distributions supported on that single instance with label probabilities $3/4,1/4$ interchanged. The sample consisting entirely of the first label has probability at least $4^{-n}$ under each law; the same output law on that sample cannot be Bayes-optimal under both. The comparator is Bayes in each case because the two labels are realized by hypotheses. One fixed law therefore gives failure probability at least $4^{-n}/2$ along infinitely many $n$. A singleton class itself always attains the comparator.

For the converse exponential obstruction, suppose there is a positive eluder chain with witnesses $h_i$ and put $z_i=h_i(x_i)\ne y_i$. As in the binary likelihood method of Theorem 19 in [arXiv:2601.20961](https://arxiv.org/abs/2601.20961), assign instance probabilities $p_i=(1-a)a^{i-1}$, $a=1/100$. Baseline $P^0$ labels each $x_i$ by $y_i$ with probability $9/10$, and $z_i$ otherwise. Its benchmark equals its Bayes risk $1/10$ by finite prefix realizability. Alternative $P^i$ flips the two conditional probabilities at $x_i$ alone. The witness $h_i$ is Bayes-optimal through $i$ and arbitrary thereafter, so $L_H(P^i)-L_*(P^i)\le\sum_{j>i}p_j=p_i/99$. Missing the Bayes label $z_i$ at that instance incurs excess over Bayes at least $(4/5)p_i$, strictly more than the comparator's possible gap above Bayes.

For any learner, if $\Pr(Z_n(P^i)>0)$ does not go to zero for some fixed alternative, it is bounded below by a positive constant infinitely often. Otherwise under $P^i$ the learner predicts $z_i$ at $x_i$ with probability at least $9/10$ for sufficiently large $n$. Markov bounds the probability of observing more than $4np_i$ instances of $x_i$ by $1/4$. On the intersection event the likelihood ratio under $P^i$ against $P^0$ is at most $9^{4np_i}$. Internal randomization has the same law conditionally on the data. Under the **single fixed** baseline
\[
 \Pr(Z_n(P^0)>0)\ge (9/10-1/4)\exp(-4np_i\log9)
 \quad\text{for every fixed }i\text{ and all sufficiently large }n.
\tag{3}
\]
This follows because predicting $z_i$ at $x_i$ entails a strictly positive excess over the Bayes benchmark. As $p_i\to0$, no exponential upper is possible on $P^0$. By taking a suitable increasing subsequence $n_i$ beyond the stage thresholds, the negative logarithm of the right side is $o(n_i)$; extend that prescribed function arbitrarily as zero away from the subsequence. This proves the near-exponential failure lower with the correct per-learner quantifiers. This is the probability form of the credited likelihood obstruction, not a new binary expected-risk lower.

Finally suppose an infinite Littlestone tree exists. Select a random infinite fair independent binary path $\theta$. Let $P_\theta$ assign mass $2^{-i}$ to the $i$-th node instance on that path and deterministic label equal to the chosen edge label there. Distinct nodes along a path have distinct instances, since every finite path is realized and each node admits either of two labels. The comparator risk is zero as an infimum by consistency with every finite path prefix. A training sample can be generated by first drawing independent level indices from the fixed distribution $(2^{-i})$; given those indices and the path prefix through their maximum, the observed labeled examples and the conditional law of the learner's output are fixed. The remaining fair path bits are independent of this information. For any total classifier the event of correctly predicting the chosen labels at *all* remaining path nodes permits at most one continuation (at each subsequent node at most one of the distinct two labels agrees with that classifier). Thus conditionally it has probability zero, also after integrating learner randomness. Fubini gives, for each finite $n$, a.e. path with $\Pr_{P_\theta^n}(Z_n=0)=0$; the intersection over countably many $n$ still has full path measure. Choose one such fixed path. This proves A.3 and the claimed almost-sure characterization, without requiring the infinite target itself to be an actual member of $H$.

## 4. One fixed law with sharp high-confidence noisy-tree lower

Assume an infinite Littlestone tree. Let $\delta_n\le1/32$, $\lambda_n=\log(1/\delta_n)=o(n)$ and let some deterministic nonnegative $s(n)=o(\sqrt{\lambda_n/n})$ be prescribed. Fix any learner.

Use one arbitrary root edge as a base deterministic atom $z_0$ and descend to its child. At stage $i$, the current tree node $x_i$ has two distinct candidate labels. Let $p_1=1/64$, and after stage $i$ choose
\[
 0<p_{i+1}\le\min(p_i/2,\ 1/(128n_i)).
\tag{4}
\]
Before choosing the next branch, choose $n_i$ arbitrarily large, increasing, such that
\[
 \epsilon_i=\frac1{16}\sqrt{\lambda_{n_i}/(n_i p_i)}\le1/4,
 \quad s(n_i)<\frac1{16}\sqrt{p_i\lambda_{n_i}/n_i}
\tag{5}
\]
(the strict inequality is attainable even if $s$ vanishes). Conditional labels at $x_i$ are the two node labels with probabilities $1/2+\epsilon_i,1/2-\epsilon_i$, oriented one way or the other. The two candidate stage laws $P_i^0,P_i^1$ otherwise agree on all previous chosen atom masses/conditional laws, and put residual mass $1-\sum_{j\le i}p_j$ at the base atom. Both have instance mass $p_i$ at the current node.

For one draw, the KL divergence of the stage laws is at most $16p_i\epsilon_i^2$: indeed the Bernoulli divergence of $1/2+\epsilon$ versus $1/2-\epsilon$ is $2\epsilon\log((1+2\epsilon)/(1-2\epsilon))\le16\epsilon^2$ for $\epsilon\le1/4$. Thus the $n_i$-sample KL is at most $\lambda_{n_i}/16$. By the Bretagnolle–Huber testing bound, for any test (also randomized), the sum of errors under the two sample distributions is at least $(1/2)\exp(-\lambda_{n_i}/16)$. Apply it to whether the learner predicts the designated Bayes label at the current instance (a prediction outside the two labels is an error under either orientation; map it arbitrarily to a binary test). For one of the two branches the learner's probability of a non-Bayes prediction at $x_i$ is at least
\[
 \frac14\delta_{n_i}^{1/16}.
\tag{6}
\]
Choose that orientation and descend to the branch of its Bayes label. All future nodes are distinct and all finite Bayes-label prefixes are realized by $H$.

The final fixed law $P$ puts mass $p_i$ at each chosen node with these conditional probabilities, and the unused mass at the base atom. Its benchmark equals its Bayes risk because the Bayes labels on every finite path prefix are realized by $H$, and the leftover node mass tends to zero. At sample size $n_i$, $P$ differs from the chosen stage law by moving a residual mass $\tau_i=\sum_{j>i}p_j\le1/(64n_i)$ from the base atom to later nodes. At every labeled atom $P(z)\ge(1-2\tau_i)P_i(z)$ since the base has residual mass at least $31/32$. The full training laws therefore satisfy the pointwise domination
\[
 P^{n_i}\ge(1-2\tau_i)^{n_i}P_i^{n_i}\ge(3/4)P_i^{n_i},
\tag{7}
\]
by Bernoulli's inequality. This permits any sample-dependent learning rule and the internal random seed. In the final test risk a non-Bayes prediction at $x_i$ incurs excess at least $2p_i\epsilon_i=(1/8)\sqrt{p_i\lambda_{n_i}/n_i}$, since any third label fares at least as badly as the other node label. From (5)–(7),
\[
 \Pr_P(Z_{n_i}>s(n_i))\ \ge\ (3/16)\delta_{n_i}^{1/16}>\delta_{n_i}
 \quad(\delta_{n_i}\le1/32).
\tag{8}
\]
There is no averaging over an unknown path in the conclusion; each branch is selected before constructing later stages, and all sample sizes concern this one fixed law. In particular with any fixed $\delta\le1/32$ this tests every target $o(n^{-1/2})$ at probability bounded away from zero. The variable-confidence scaling, exact probability charge and prefix domination distinguish this from quoting the expected-risk lower.

## 5. Infinite DSL tree: arbitrary-slow quantile lower

Assume an infinite DSL tree in the sense of the direct COLT 2023 Definition 7. Its level-$k$ node has $k+1$ instances, a nonempty finite pseudo-cube $C$ of label vectors, and one outgoing branch for every label vector in $C$. Every vector in $C$ has at least one neighbor differing in any specified coordinate only. Every finite chosen path of these labels is realized. The instances in a tuple are distinct and do not occur in any preceding tuple on its path: otherwise such a one-coordinate pseudo-cube neighbor could not be realized consistently. We may descend through any number of levels choosing arbitrary intermediate vectors without assigning those intermediate instances any probability mass.

Fix an arbitrary learner and any $s(n)\ge0$ tending to zero. Fix a base atom from one root branch. Proceed with probability budgets $p_i$ as in (4). At stage $i$ choose a large increasing $n_i$ with $s(n_i)<p_i/4$. Then descend as needed to a node with dimension $d_i\ge8n_i p_i$ (and at least one) and pseudo-cube $C_i$. The actual label vector is to be chosen; at this stage let it be uniform in the finite pseudo-cube, and assign mass $p_i/d_i$ to each of its distinctly indexed instances. The stage training law otherwise consists of previous fixed atoms and the residual at the base, exactly as in §4.

The distribution of sample instance indices does not depend on the chosen label vector. Given the training instance sequence, the observed entries of the vector, and even all the nonobserved entries other than one target coordinate, the remaining target coordinate of a uniform pseudo-cube vector is uniform over its nonempty fiber of possible labels. The fiber contains at least two labels by the pseudo-cube property. Hence conditioned only on the training data, every unobserved coordinate has conditional probability at most $1/2$ for any particular label. The learner, conditionally on its training data, cannot do better there; this holds for randomized output too.

Let $E_i\in[0,1]$ be the fraction of coordinates in the current tuple misclassified, over the uniform vector, sample and learner randomness. At most the number of training draws from this tuple have been observed. Its expectation is $n_i p_i\le d_i/8$. Thus
\[
 \mathbb E E_i\ge (d_i-n_i p_i)/(2d_i)\ge7/16.
\]
Since $E_i\le1$, we obtain $\Pr(E_i\ge1/4)\ge(7/16-1/4)/(1-1/4)=1/4$. Averaging over the finite possible vectors yields an **actual fixed vector** in $C_i$ for which the stage probability is at least $1/4$. Choose this vector and descend along its branch. All later allocations remain consistent with it.

The final fixed distribution has deterministic labels and in-class infimum risk zero by finite path consistency, even if the infimum is not attained. At every selected $n_i$ the same training-law prefix domination (7) holds. The error on the current tuple is at least $p_i E_i$ on the final law and cannot be canceled by other points. Hence $\Pr(Z_{n_i}>s(n_i))\ge3/16$ for infinitely many $n_i$ on this one law. This proves the arbitrary-slow lower for fixed or growing confidence. The argument is a probability lower for the original unrestricted predictor, not merely an expected loss or an ERM construction.

## 6. Sharp upper quantiles: alphabet-independent variance-aware confidence amplification

We use the previously published expected-risk result stated precisely in §1. To avoid a measurability gap on arbitrary countable $X,Y$, select one witness from $H$ for every realizable finite labeled pattern. There are countably many such patterns, so the resulting subfamily $H_0$ is countable and has a measurable parameterization by a countable discrete index. It has all the same finite traces as $H$ and hence the same existence or nonexistence of infinite Littlestone/DSL trees. Its risk infimum equals that of $H$ for every $P$: approximate any given total hypothesis on every finite instance prefix and make the tail probability small. Thus the cited theorem applies to $H_0$ with exactly the original comparator, on the countable discrete Polish domain. In the no-infinite-DSL case its expected positive excess is $o_P(n^{-1/2})$ by the explicit positive-part bounds in §1, including the misspecified case. For any fixed $\delta>0$, Markov therefore gives the stated $q_\delta=o_P(n^{-1/2})$. The probability lower in §§4–5 is for the stronger confidence quantifiers; no signed expected excess is used here.

For growing confidence, ordinary majority amplification does not extend directly to an unlimited set of output labels: arbitrarily many equally Bayes-optimal labels can split good votes, allowing a concentrated minority of bad voters to win the plurality. Likewise ordinary validation among candidates pays a potentially nonvanishing coefficient at the root confidence scale. Instead we derive a general variance-aware confidence amplifier for 0–1 classification whose constants do not depend on the label alphabet. The essential step is to pay validation variance only on a low-vote region, where the Bayes label probability itself must be small on average if the voter bank is good.

### 6.1. Independent bank, reference and hybrid candidates

For the given schedule in C let $D_n=\log(16/\delta_n)$ and $B=\lceil8D_n\rceil$. Use at most a third of the data for $B$ disjoint independent blocks each of size $m=\lfloor\lfloor n/3\rfloor/B\rfloor$, and train the expected-super-root algorithm independently on each block. For all sufficiently large $n$, $m\ge1$ and $m\to\infty$ since $D_n=o(n)$. In fact $m$ is within absolute constant factors of $n/\lambda_n$. For early $n$ where splitting is impossible use an arbitrary total function. The remaining samples are divided into an independent third for a second candidate and an independent third for validation; ignore unused rounding observations.

Let the $B$ trained outputs be $h_1,\ldots,h_B$. Define their pointwise plurality $r(x)$ (fix ties) and let $v(x)$ be the largest fraction of all $B$ votes assigned to any one label at $x$. Even for infinitely many possible labels, there are only $B$ actual votes, so $1/B\le v(x)\le1$. For the deterministic threshold grid $\tau_l=2^{-l}$, $1\le l\le\lceil\log_2 B\rceil$, define the actual total hybrid candidate
\[
 f_{l,j}(x)=
 \begin{cases}
 r(x), & v(x)\ge \tau_l,\\
 h_j(x), & v(x)<\tau_l,
 \end{cases}
 \quad 1\le j\le B .
\tag{9}
\]
Include the reference $r$ itself. As a second, independent candidate $u$, empirically minimize over the growing countable finite-modification list from §2 using the middle third of the data. Under any fixed misspecified $P$, this candidate has $L_P(u)\le L_H(P)-\gamma_P$ for a fixed positive $\gamma_P$, except with probability $e^{-c_P n}$ eventually, by the fixed-deviation bound. The hybrid bank and $u$ are fully defined before observing validation data.

### 6.2. A small-variance oracle among the hybrids

Suppose first $P$ is Bayes-realizable and write $\mu=\mu_m(P)=\mathbb E[L_P(h_j)-L_*(P)]\ge0$. Fix any $0<\tau\le1/2$ from the dyadic sequence (the learner will not need to be told which scale is useful). For analysis put
\[
 t_\tau=\mu\exp(8/\tau).
\tag{10}
\]
A voter is good if its excess relative to Bayes is at most $t_\tau$. If $\mu=0$ all are good almost surely; otherwise Markov bounds each bad probability by $\exp(-8/\tau)$. Independence and a union bound over subsets of at least $\tau B/2$ voters give
\[
 \Pr(\#\text{bad}\ge\tau B/2)
 \le 2^B \exp(-(8/\tau)(\tau B/2))
 \le e^{-3B}<\delta_n/16.
\tag{11}
\]
This handles every $B$, including bounded confidence schedules and small $\tau B$, because any event with at least $\tau B/2$ literal voters has an integer witness subset of size at least that real threshold. There is no need to know $\mu$ or select the good voters in the algorithm.

On the good event, at each instance in the high-vote region $v(x)\ge\tau$, the plurality label gets at least $\tau B$ votes, of which at least $\tau B/2$ are good. Write $p^*(x)=\max_y P(Y=y|X=x)$ and the conditional Bayes gap $\Delta_x(y)=p^*(x)-P(Y=y|X=x)\ge0$. Every good voter predicting that same plurality label incurs the same conditional gap. Hence pointwise in the high region
\[
 \Delta_x(r(x))\le \frac{2}{\tau B}\sum_{j\ \mathrm{good}}\Delta_x(h_j(x)).
\tag{12}
\]
Its integrated loss above Bayes there is at most $2t_\tau/\tau$.

On the low-vote region $v(x)<\tau$, let $\nu_{\rm good}(y\mid x)$ be the fractions of votes just among good voters. There are at least $(1-\tau/2)B$ good voters; each particular label's count is less than $\tau B$. Thus no good-vote fraction exceeds $\tau/(1-\tau/2)\le2\tau$, regardless of how many distinct labels occur. Their average conditional accuracy is consequently
\[
 \sum_y\nu_{\rm good}(y\mid x)P(Y=y|X=x)\le2\tau.
\]
It follows from the definition of the Bayes gap that
\[
 \int_{\{v<\tau\}}p^*(x)\,dP_X(x)
 \le 2\tau+
 \int_{\{v<\tau\}}\frac{1}{\#\mathrm{good}}
          \sum_{j\ \mathrm{good}}\Delta_x(h_j(x))\,dP_X(x)
 \le 2\tau+t_\tau .
\tag{13}
\]
This is an actual pointwise probability argument, not a bound on the number of possible labels.

If the grid includes the fixed $\tau=\tau_l$, choose any good voter $j$ as an analysis oracle. Its hybrid has excess over Bayes at most
\[
 L_P(f_{l,j})-L_*(P)\le (2/\tau+1)t_\tau
\tag{14}
\]
by (12) in the high region and its own good-risk bound in the low region. Moreover for **every** $j$, good or not, the loss difference from the reference,
\[
 W_{l,j}=1\{f_{l,j}(X)\ne Y\}-1\{r(X)\ne Y\},
\]
is zero in the high region and can be nonzero in the low region only when the true label is one of the two predicted labels. Its second moment, conditional on the trained bank, therefore satisfies
\[
 V_{l,j}=\mathbb E[W_{l,j}^2\mid\text{bank}]
 \le 2\int_{\{v<\tau\}} p^*(x)\,dP_X(x)
 \le 4\tau+2t_\tau .
\tag{15}
\]
The bound does not require the two classifiers to agree except on low-label-probability regions, nor assume any uniform bound on Bayes-label multiplicity. If a fixed dyadic $\tau$ is not in the finite grid, then $\tau<1/B$ and the low region is empty. The reference itself has excess at most $2t_\tau/\tau$ by (12), and will be included in the decision below.

### 6.3. Relative validation confidence bounds, paying only the oracle variance

Conditional on all training data, for any candidate $f$ define the validation observations $W=1\{f(X)\ne Y\}-1\{r(X)\ne Y\}\in\{-1,0,1\}$. Let $\bar W_f$ be their empirical average, $\widehat V_f$ the empirical average of $W^2$, $\mu_f=L_P(f)-L_P(r)$, and $V_f=\mathbb E W^2$. For the hybrid at level $l$, voter $j$, set
\[
 z_f=\log(256 B(l+1)^2/\delta_n),\qquad A_f=z_f/n_v,
\]
where $n_v\ge n/4$ is the validation size for large $n$. For the extra candidate $u$ set $z_u=\log(256/\delta_n)$. The reference's relative score and radius are both exactly zero.

For $f\ne r$, use the radius
\[
 c_f=4\sqrt{\widehat V_f A_f}+6 A_f .
\tag{16}
\]
For clarity, ordinary scalar Bernstein gives simultaneously
\[
 |\bar W_f-\mu_f|\le\sqrt{2V_f A_f}+\tfrac43 A_f,\quad
 |\widehat V_f-V_f|\le\sqrt{2V_f A_f}+\tfrac23 A_f
\]
except with probability at most $4e^{-z_f}$ (we use loose constants valid for ranges $[-1,1]$ and $[0,1]$ respectively). Since $\sqrt{2V_f A_f}\le V_f/2+A_f$, the second inequality yields $V_f\le 2\widehat V_f+(10/3)A_f$ and $\widehat V_f\le(3/2)V_f+(5/3)A_f$. Substitution and the inequality $\sqrt{a+b}\le\sqrt a+\sqrt b$ prove
\[
 |\bar W_f-\mu_f|\le c_f,\qquad
 c_f\le 16(\sqrt{V_f A_f}+A_f).
\tag{17}
\]
The constants are independent of dimension and alphabet. A union bound over all levels/voters uses the weights $(l+1)^{-2}$: the total conditional failure probability is at most
\[
 \sum_{l\ge1} B(4e^{-z_{l,j}})+4e^{-z_u}
 =\frac{\delta_n}{64}\left(\sum_{l\ge1}(l+1)^{-2}+1\right)
 <\delta_n/4.
\tag{18}
\]
All listed candidates are independent of validation data conditionally on the training data.

Select the candidate minimizing $\bar W_f+c_f$, i.e., its upper confidence bound for the relative loss to the common reference. This is a finite list; tie-break arbitrarily. On (17)–(18), for the selected candidate $\widehat h$ and **every** oracle candidate $f$,
\[
 L_P(\widehat h)-L_P(r)
 \le\bar W_{\widehat h}+c_{\widehat h}
 \le\bar W_f+c_f
 \le L_P(f)-L_P(r)+2c_f .
\tag{19}
\]
In particular the learner is no worse than the reference on this event. Importantly the charged radius is that of the oracle $f$, not the possibly much higher variance of the selected candidate. No knowledge of the conditional label distribution or the good-voter set enters the rule (9), (16), (19).

### 6.4. Nonasymptotic amplification bound and all-confidence asymptotic

Equations (11), (14)–(19) give the following concrete oracle bound on Bayes-realizable $P$, for any fixed dyadic $\tau_l\le1/2$ in the actual grid, except with probability less than $\delta_n$:
\[
 Z_n(P)\le (2/\tau_l+1)t_{\tau_l}
       +C\sqrt{(\tau_l+t_{\tau_l})\,z_{l,j}/n_v}
       +Cz_{l,j}/n_v.
\tag{20}
\]
Here $t_\tau$ is the analytical cutoff (10), $\mu$ is the base algorithm's expected nonnegative excess, and $C$ is an absolute constant; the algorithm never needs $\mu$ or $\tau_l$ as inputs. If that fixed threshold is below the grid because $B$ is small, every point is in its high region and (19) with the reference gives the first term alone. This is a nonasymptotic way to convert a sufficiently small mean excess into a high-confidence bound even with infinitely many labels, using a single bank of $O(\log(1/\delta_n))$ base fits.

Set $a_n=\sqrt{\lambda_n/n}$. Then $\mu=o_P(m^{-1/2})=o_P(a_n)$, so for each fixed $\tau_l$ also $t_{\tau_l}=o_P(a_n)$. Since $B\le C'\lambda_n$ eventually and $\lambda_n\ge\log32$, for every level $l$,
\[
 z_{l,j}/\lambda_n\le C''(1+\log(l+1)).
\]
For each fixed $l$ we have $z_{l,j}/n_v=o(a_n)$, since $\lambda_n/n\to0$. Divide (20) by $a_n$, use (15)–(17) and take $\limsup_{n\to\infty}$ of the $\delta_n$-quantile ratio, treating missing-grid indices via the reference-only bound. This gives
\[
 \limsup_{n\to\infty} q_{\delta_n}(n,P)/a_n
 \le C'''\sqrt{\tau_l(1+\log(l+1))}.
\]
The same learner, not a new learner for each $l$, includes every available level in validation and satisfies this inequality for every fixed $l$. Let $l\to\infty$. This proves (1) with arbitrary countably many labels, including Bayes ties and bounded or unbounded subsequences of the confidence logarithm.

If $P$ is misspecified, the independent dense-list candidate $u$ beats $L_H$ by a fixed positive gap $\gamma_P$ except with probability $e^{-c_P n}$ eventually. Its validation radius is $c_u=O(\sqrt{\lambda_n/n}+\lambda_n/n)=o(1)$ on (17), since $V_u\le1$. Equation (19) with $u$ therefore assures $L_P(\widehat h)\le L_H(P)$ on that event for large enough $n$. The total failure is below $\delta_n$ eventually, since $\lambda_n=o(n)$ and (18) holds. This completes the all-confidence upper on the misspecified side without treating signed excess as nonnegative or forcing a plurality guarantee against a non-Bayes comparator.

The key is the common-reference variance and the nested hybrid family: neither plain confidence boosting by testing independent predictors, nor taking a plurality when labels are unlimited gives the alphabet-independent little-o confidence scale. No label count enters (11)–(20). Combining with (8) gives the exact super-root quantile frontier for every prescribed subexponential confidence schedule for arbitrary countable alphabets. The argument does not assert an efficient black-box optimizer or any measured performance.

## Reproduction and limitations

The accompanying standard-library Python fixture checks literal finite partial-agreement incompatibilities and total covers, exact candidate selection, Bayes-gap and literal alphabet-independent hybrid plurality/individual oracle and relative variance inequality, finite IID noisy-tree likelihood products and probability lower inequalities, finite pseudo-cubes and conditional unseen-coordinate fibers, fixed-law prefix domination, actual randomized path ambiguity, and tail/sample budget arithmetic. The infinite results follow from the proofs above, not finite tests. Run bash replay.sh after verifying SHA256SUMS. No sampling implementation/service, real learner performance, architecture, GPU acceleration or hardware result is implied.
