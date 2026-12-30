# Complete faster-than-linear universal proper agnostic learning frontier on countable spaces

Candidate theorem, December 30, 2026. Pure abstract statistical learning with total classifiers, discrete countable domains and labels, and 0–1 loss. No concrete model, optimizer, or performance claim.

## 1. Statement

Let $X,Y$ be nonempty countable discrete spaces and $H\ne\varnothing$ be an arbitrary class of total $Y$-valued classifiers on $X$ (the class itself need not be countable). A proper learner returns a member of $H$, possibly randomized. For a distribution $P$ on $X\times Y$ define expected excess risk
\[
 R_n(P)=\mathbb E[\operatorname{err}_P(\widehat h_n)]-\inf_{h\in H}\operatorname{err}_P(h).
\]
Universal rates are distribution-dependent: the learner is not given $P$ and is the same for every $P$. Here a faster-than-linear rate means a single fixed function $s(n)=o(1/n)$ for which a learner guarantees $R_n(P)\le C_P s(c_P n)$ for every $P$ (with integer arguments rounded and bounded below by one). It does not mean merely an unspecified distribution-dependent $o_P(1/n)$ bound. We do not exclude the latter in the uncountable-maximal regime.

Identify a hypothesis with its agreement graph $\Gamma_h=\{(x,h(x)):x\in X\}$. Define
\[
 K=\overline{\{\Gamma_h:h\in H\}}\subseteq\{0,1\}^{X\times Y},
 \qquad M=\mathrm{Max}_{\subseteq}(K).
\tag{1}
\]
The product closure is compact metrizable. Its elements are partial-function graphs (an instance may have no label), not new allowed outputs. Maximality means inclusion of positive agreements. For $g\in K$, define
\[
 \kappa_H(g)=\inf_{\pi\text{ finite probability mixture on }H}\ 
      \sup_{(x,y)\in g}\Pr_{h\sim\pi}[h(x)\ne y],
\tag{2}
\]
where the supremum of an empty set is zero. A positive eluder chain is a sequence $(x_i,y_i)$ with total-hypothesis witnesses $h_i\in H$ such that $h_i(x_j)=y_j$ for $j<i$ but $h_i(x_i)\ne y_i$. This ensures distinct $x_i$.

**Theorem.** A fixed faster-than-linear profile is universally achievable by a proper agnostic learner if and only if both
\[
 |M|\le\aleph_0,\qquad \kappa_H(g)=0\quad(g\in M).
\tag{3}
\]
More precisely:

* If (3) holds and no infinite positive eluder chain exists, all ERM tie-breakings achieve a distribution-dependent exponential rate. For a nontrivial class (two distinct total classifiers) no algorithm has faster than exponential rate.
* If (3) holds and there is an infinite positive eluder chain, for each function $\psi(n)\ge0$ with $\psi(n)=o(n)$ there is a proper learner with $R_n(P)=O_P(e^{-\psi(n)})$ for all distributions $P$. No learner (even improper) achieves distribution-dependent exponential bounds on every $P$. For every learner there is a fixed distribution and a function $\psi(n)=o(n)$ with $R_n(P)\ge e^{-\psi(n)}$ infinitely often. This is the exact near-exponential regime, with the same per-profile quantifiers as the prior optimal improper theory.
* If $M$ is countable but $\kappa_H(g)>0$ for some maximal $g$, proper learning has the exact linear rate: one deterministic proper learner attains $O_P(1/n)$ on every agnostic distribution, and every randomized proper learner has a fixed distribution of deterministic labels with $\inf_H\operatorname{err}=0$ and $R_n(P)\ge c_H/n$ infinitely often.
* If $M$ is uncountable, for every randomized proper learner and every nonnegative $s(n)=o(1/n)$ there exists a fixed distribution of deterministic labels with $\inf_H\operatorname{err}=0$ such that $R_n(P)\ge s(n)$ for infinitely many $n$. We do **not** claim a matching linear upper in this case, or classify the slower regimes.

The first two alternatives are all possible faster-than-linear proper universal regimes. The lower also rules out bounds $C_P s(c_P n)$ with distribution-dependent positive constants and $s=o(1/n)$, as shown below. For binary $Y$ on countable $X$, $K=M$ consists entirely of total functions and is countable exactly when $H$ has no infinite Littlestone tree; consequently the theorem completely splits the entire fast side of the known optimal **improper** binary agnostic universal theory into near-exponential and a genuinely new linear proper regime (and finite classes exponential). For countable multiclass labels the maximal agreement family may be countable even when the agreement closure is uncountable. No hypothesis about uncountable label spaces is used.

**Prior gap.** Hanneke and Xu, [Universal Rates of ERM for Agnostic Learning](https://arxiv.org/abs/2506.14110), v2, COLT 2025, pp.12–13 §6, explicitly propose optimal proper universal learning as a next direction and point out that the binary singleton class admits a proper near-exponential learner despite worst-ERM super-root rates. Their Theorem 5 is a worst-ERM characterization, not the proper optimal one. The direct binary optimal improper theorem [A Theory of Universal Agnostic Learning](https://arxiv.org/abs/2601.20961), current primary PDF, Theorems 1, 19, 22 and 3, gives the near-exponential/super-root/arbitrarily-slow frontier for infinite classes and proves the eluder likelihood lower in the binary setting. The argument in §5 below explicitly adapts that lower to a countable-label centered positive chain, rather than treating it as new binary machinery. The novelty is the proper fast-side criterion, including the maximal-agreement incompatibility tree and uniform fractional obstruction, and the sharp linear regime. [Universal Rates for Multiclass Learning](https://arxiv.org/abs/2307.02066), COLT 2023, concerns optimal realizable unrestricted learning. [Algorithmic Principles For Multiclass Learning Are Hard To Come By](https://arxiv.org/abs/2608.26516), August 2026, concerns uniform learnability, training-error obstruction and regularization, not fixed-distribution universal optimal proper rates. [Understanding Aggregations of Proper Learners in Multiclass Classification](https://proceedings.mlr.press/v272/asilis25a.html), ALT 2025, likewise addresses properness/aggregation under uniform multiclass learning. Current targeted arXiv/GitHub/2025–26 searches found no equal-scope proper universal faster-than-linear characterization. We neither attribute the known binary improper lower to this work nor claim the whole slower-side proper theory.

## 2. Compact positive agreements and population maxima

A limit of agreement graphs has at most one label per $x$: simultaneous membership of two distinct $(x,y)$ and $(x,y')$ is a clopen constraint impossible in the original total graphs. A graph may be undefined at certain points if its labels escape. For $g\in K$, any finite subset $B\subseteq g$ is literally contained in some $\Gamma_h$, by product closure. This is the only extension property used in constructing proper outputs. Do not treat a partial graph as a classifier output.

For any $P$, the agreement functional
\[
 F_P(g)=P(g)=\sum_{(x,y)\in X\times Y}P(x,y)1_{(x,y)\in g}
\tag{4}
\]
is continuous on $K$: it is uniformly approximated by finite coordinate sums. Thus its maximum on $K$ equals the supremum on $H$. Every $g\in K$ extends to a maximal member of $K$. Start with the nonempty compact fiber of graphs containing $g$ and enumerate all possible labeled pairs. At each step impose the next positive coordinate if its clopen cylinder has nonempty intersection with the current compact fiber; otherwise skip. The nested compact intersections are nonempty. Every positive coordinate not selected was excluded already by an earlier constraint. Any limit graph in the intersection is maximal, since a strict extension in $K$ would contain some excluded positive coordinate while satisfying all earlier selected ones. In particular every maximum of (4) has a maximal extension with the same score. Equivalently a countable cofinal family of partial extensions in $K$ exists if and only if $M$ is countable (each maximal graph must itself occur in any cofinal family).

For later use the empirical score process has exponentially small fixed-deviation tails under each fixed $P$. The supremum over all labeled sets of $|\widehat P(g)-P(g)|$ is bounded by the total variation of empirical and population measures, which converges to zero in expectation on a countable discrete domain: truncate to a finite set of mass $1-\eta$ and take $n\to\infty$ then $\eta\to0$. The supremum over any particular family is a function of the finite sample with bounded differences $1/n$; the family can be arbitrary, since the finite sample domain is countable. McDiarmid gives an exponentially small upper-tail probability for any fixed positive deviation once its expectation is sufficiently small.

## 3. Countable maximal family: construct proper learners

Suppose $M$ is countable. Enumerate it as $g_1,g_2,\ldots$ (if finite, terminate the prefix at its size). By §2, for every $P$ there is some member attaining $F^*=\sup_H F_P(h)$; let the first such member have fixed index $i_P$.

Given $\psi(n)=o(n)$, nonnegative, set
\[
 m_n=n,\qquad t_n=\sqrt{\frac{8(\psi(n)+\log(2n)+1)}{n}}\longrightarrow0.
\tag{5}
\]
Use the first $m_n$ maximal agreements as a finite list (or all if fewer) and choose the first whose empirical score is within $t_n$ of the list's maximum. Hoeffding and the union bound show
\[
 \Pr\bigl(\max_{i\le m_n}|\widehat F(g_i)-F_P(g_i)|>t_n/2\bigr)
 \le 2n e^{-nt_n^2/2}\le e^{-\psi(n)}.
\tag{6}
\]
On that event's complement for sufficiently large $n$, $g_{i_P}$ is in the list and is empirically within $t_n$ of the maximum, so the chosen index is at most $i_P$. All earlier members have a fixed strictly positive gap (if any exist); once $2t_n$ is smaller than the minimum such gap, they cannot be within $t_n$ of the empirical score of $g_{i_P}$. Thus the selected $g$ actually attains the population maximum, except on probability $e^{-\psi(n)}$. This is a decision on a countable list, not the learner's final output.

Enumerate instances $x_1,x_2,\ldots$ (truncate if finite), and let $J_n$ be the maximum index of an observed instance. Choose an actual $h\in H$ agreeing with the selected partial $g$ on every defined coordinate in the prefix $x_1,\ldots,x_{J_n}$. This is possible by §2 and is a proper deterministic choice (fix choices for all countably many finite constraints). Outside the domain of $g$, any further agreements by $h$ can only help. Pointwise in the sample,
\[
 F_P(g)-F_P(h)\le P_X\{x_k:k>J_n\}.
\tag{7}
\]
For an independent test instance $X_{n+1}$, the expected right-hand side equals the probability that its index is strictly larger than all $n$ training indices. Exchangeability makes this at most $1/(n+1)$: the $n+1$ events of being the unique maximum are disjoint. No independence of the selected $g$ and $J_n$ is required. Taking $\psi(n)=2\log(n+1)$ in (5) proves the deterministic proper universal linear upper $R_n(P)\le1/(n+1)+(n+1)^{-2}$ for sufficiently large $n$ (the onset depends on $P$).

If $\kappa_H(g)=0$ for every maximal $g$, instead for the selected $g$ draw a member of a finite mixture $\pi_{g,n}$ witnessing disagreement at most $e^{-\psi(n)}$ on every defined coordinate of $g$. Such a mixture exists from (2) (choose one for each $g,n$). This randomized learner's output is one actual total member of $H$, not the mixture predictor. Its conditional expected loss of agreements from $g$ is at most $e^{-\psi(n)}$ for every $P$, and (6) bounds selection failure by the same quantity eventually. Hence $R_n(P)\le2e^{-\psi(n)}$ eventually. This holds for each chosen sublinear $\psi$, with learners depending on the prescribed profile but not on the unknown distribution.

## 4. Necessity of both fast-side conditions

We give one fixed-distribution diagonal lemma for arbitrary randomized proper learners. Fix a labeled point $z_0$ and an inductively chosen consistent union of finite positive sets, each finite union supported in a member of $K$. At stage $\ell$, choose an integer $n_\ell$ larger than $2n_{\ell-1}$, and put $p_\ell=1/(16n_\ell)$ (initially $n_1\ge1$). Given previously chosen finite-support probability laws $Q_1,\ldots,Q_{\ell-1}$ over admissible labeled points, consider conceptually the learner trained on
\[
 P_{<\ell}=(1-\sum_{u<\ell}p_u)\delta_{z_0}+\sum_{u<\ell}p_u Q_u.
\tag{8}
\]
Its integrated output law is a distribution over actual members of $H$ (training randomness and internal randomness). We require only existence of the expected error probabilities at countably many labeled pairs. Find a finitely supported law $Q_\ell$ on an allowable next set of positive labels, with average error probability at least $b_\ell>0$ for that integrated learner. Make that choice and continue.

In the final fixed distribution
\[
 P=(1-\sum_\ell p_\ell)\delta_{z_0}+\sum_\ell p_\ell Q_\ell,
\]
each finite subset of its positive-mass labeled support is consistent with $H$ by the construction. Thus labels are deterministic on the support and $\inf_H\operatorname{err}_P=0$: match any chosen finite subset with a proper hypothesis and let its probability mass tend to one. The infimum need not be attained.

At stage $\ell$ only the residual mass at $z_0$ decreases, by $\tau_\ell=\sum_{u\ge\ell}p_u\le 1/(8n_\ell)$. Since the former residual is at least $7/8$, at every atom
\[
 P(z)\ge(1-2\tau_\ell)P_{<\ell}(z).
\]
The IID training law therefore dominates pointwise by $(1-2\tau_\ell)^{n_\ell}\ge1-2n_\ell\tau_\ell\ge3/4$, using Bernoulli's inequality. This exact domination permits any sample-dependent selection, not just a coupling event independent of the learner. The final test law contains $p_\ell Q_\ell$ as submeasure, even if some atoms occur in several stages. Hence
\[
 R_{n_\ell}(P)=\mathbb E\operatorname{err}_P(\widehat h_{n_\ell})
 \ge\frac34p_\ell b_\ell=\frac{3b_\ell}{64n_\ell}.
\tag{9}
\]

### 4.1. A single uniform-mixture obstruction when maxima are countable

Suppose $M$ is countable and $g\in M$ with $\kappa_H(g)=\eta>0$. Choose $z_0\in g$ (its set of defined labels is nonempty). Every total hypothesis is itself maximal (a total graph has no strict extension), so $H$ is countable. Any integrated output distribution over this countable set can be truncated and renormalized on a finite set with arbitrarily small total variation, and thus uniform approximation of all violation probabilities. Therefore an arbitrary integrated law must have supremum violation at least $\eta$ by (2). For each simulated output law in (8) choose $z_\ell=(x_\ell,y_\ell)\in g$ with probability of misclassifying it at least $\eta/2$. Let $Q_\ell=\delta_{z_\ell}$ and take $b_\ell=\eta/2$; repeated points are allowed. Every finite chosen set lies inside the single $g$. Equation (9) yields $R_{n_\ell}(P)\ge3\eta/(128n_\ell)$ infinitely often. This proves sharpness of the linear upper in §3. We do not apply the finite-mixture truncation argument to an arbitrary law on an uncountable class.

### 4.2. Uncountably many maximal partial agreements

Suppose $M$ is uncountable. Some positive cylinder $U_{z_0}=\{g:z_0\in g\}$ contains uncountably many members of $M$: otherwise the countable union of those fibers plus the single empty graph would be countable. Work initially with that uncountable family, so the base label will remain consistent along all chosen branches.

We recursively construct a binary tree of finite positive witness sets. At a node retain an uncountable family of maximal agreements containing all labels chosen along its path. Every uncountable subset of a second-countable space has uncountably many of its own condensation members: points with some neighborhood meeting the subset countably belong to a countable union of countable base neighborhoods. Choose two distinct condensation members $g_0,g_1$ of this uncountable family. No graph of $K$ can contain $g_0\cup g_1$, for otherwise the two distinct maximal members would both have to equal it. Compactness of $K$ and the clopen positive-coordinate cylinders imply there are finite nonempty positive sets
\[
 B_0\subseteq g_0,\qquad B_1\subseteq g_1
 \quad\text{such that no graph of }K\text{ contains }B_0\cup B_1.
\tag{10}
\]
Indeed otherwise all finite cylinder intersections for the union would be nonempty, implying a common extension. Each child's family, those node members containing $B_i$, is uncountable because this is an open neighborhood of its condensation member. Both families retain all previous constraints. Every finite root-to-node collection of chosen labels is consistent with a maximal agreement, hence with some total $h$; an infinite path likewise gives a consistent countable set by compactness, though its graph need not be total.

Now let an arbitrary randomized proper learner and desired $s(n)=o(1/n)$ be given. At each node the two finite incompatible witness sets are already determined. Put $D_\ell=\max(1,|B_0|,|B_1|)$. Every actual proper hypothesis fails at least one of the labels in their union, so if $U_i$ is uniform on $B_i$,
\[
 \operatorname{err}_{U_0}(h)+\operatorname{err}_{U_1}(h)\ge1/D_\ell.
\tag{11}
\]
The inequality holds for the integrated output law on (8) by linearity, even if that law assigns mass diffusely to uncountably many hypotheses. Choose $n_\ell$ arbitrarily large before simulating that law, such that $n_\ell s(n_\ell)\le3/(128D_\ell)$ and the geometric growth constraint holds. One of the two branches gives average learner error at least $b_\ell=1/(2D_\ell)$. Choose it, set $Q_\ell=U_i$, and descend to its child. The eventual fixed distribution is deterministic-label and inf-risk-zero as in §4. Equation (9) gives
\[
 R_{n_\ell}(P)\ge 3/(128D_\ell n_\ell)\ge s(n_\ell)
\]
for infinitely many $n_\ell$, although $D_\ell$ may grow in an arbitrary way.

For a proposed universal bound $C_P s(c_P n)$ with $s=o(1/n)$, replace $s$ by the nonincreasing upper envelope $\tilde s(n)=\sup_{m\ge n}s(m)$, which still satisfies $n\tilde s(n)\to0$. There is an increasing sequence $k(n)\to\infty$ so slowly that $n k(n)\tilde s(\max(1,\lfloor n/k(n)\rfloor))\to0$ (for each fixed integer $k$ this limit is zero; diagonalize). Apply the lower to this new profile so that it exceeds each fixed rescaled bound eventually along the subsequence (if the envelope is zero, (9) is strictly positive anyway). This validates the criterion under conventional distribution-dependent rescaling.

## 5. Separate the exponential and near-exponential proper regimes

We first show that no infinite positive eluder chain implies a strictly positive population gap for each distribution $P$ between $F^*$ and any strictly smaller score on $H$. If not, let $\Gamma_{h_n}$ have strictly suboptimal scores tending to $F^*$, and by compact metrizability pass to a subsequence converging to some $g\in K$. Continuity gives $F_P(g)=F^*$. Put $B=\{z:z\in g,\ P(z)>0\}$. All sufficiently late $\Gamma_{h_n}$ contain $B$: otherwise recursively choose one of the infinitely many graphs omitting a point of $B$ and such an omitted point $z_1$, then another graph later that agrees on $z_1$ by coordinate convergence but omits another $z_2$, and so on. Each chosen graph contains all previous chosen points, and misses the new one, producing an infinite positive eluder chain. Eventual containment gives $F_P(h_n)\ge P(B)=F_P(g)=F^*$, contradicting strict suboptimality. The uniform fixed-deviation bound of §2 implies exponential decay for all proper empirical minimizers, and the gap forces attainment.

No infinite positive chain also implies (3). For any $g\in K$, take a sequence of total graphs converging to it and apply the same omission argument to all defined labels of $g$ (no distribution needed). Some graph contains $g$; every maximal member is therefore itself a total hypothesis and has $\kappa_H=0$. If $M$ were uncountable, the same countable-base and incompatible-cylinder argument in §4.2 yields an infinite positive chain: at each current node, pick a member of the first child's family; it misses some label of the second child's finite witness set since (10) holds. Choose this missing label and retain the second child's uncountable family; every member of it contains the new label. The first member contains all earlier retained labels; choose a proper witness satisfying these and missing the new label by the clopen approximation property. Continue recursively in the second child's family. Thus there is an infinite positive eluder chain, contradiction.

Conversely, suppose an infinite positive chain $(x_i,y_i)$ has actual witnesses $h_i$ and put $z_i=h_i(x_i)\ne y_i$. For a lower valid even for an improper learner, adapt the likelihood method of Theorem 19 in [arXiv:2601.20961](https://arxiv.org/abs/2601.20961). Give these distinct instances mass $p_i=(1-a)a^{i-1}$ with $a=1/100$. Baseline law $P^0$ gives label $y_i$ with probability $9/10$ and $z_i$ with probability $1/10$ conditionally at $x_i$. The infimum over $H$ equals the Bayes risk $1/10$: witnesses of later indices match all finite prefixes. Alternative $P^i$ interchanges those probabilities only at $x_i$. Its Bayes risk is also $1/10$ and $h_i$ has excess over Bayes at most $\sum_{j>i}p_j=p_i/99$, since it is Bayes-optimal through $i$ and arbitrary thereafter.

Any learner failing agnostic consistency on one of these alternatives already has a positive excess lower along a subsequence. Otherwise under $P^i$ its expected excess over Bayes is at most $p_i/99+o(1)$ as $n\to\infty$, for fixed $i$. A non-$z_i$ output at $x_i$ costs at least $(4/5)p_i$ relative to Bayes. Thus for sufficiently large $n$ under $P^i$ the probability of predicting $z_i$ there is at least $9/10$. Markov bounds the probability of observing more than $4np_i$ instances of $x_i$ by $1/4$. On the intersection event the likelihood ratio of training data under $P^i$ relative to $P^0$ is at most $9^{4np_i}$; the learner's output randomization is identical conditionally on the data. Therefore under the **single fixed** baseline
\[
 R_n(P^0)\ge (4/5)p_i(9/10-1/4)\exp(-4np_i\log9)
          \ge (1/2)p_i\exp(-4np_i\log9)
\tag{12}
\]
for every fixed $i$ and sufficiently large $n$. Since $p_i\to0$, this rules out every distribution-dependent exponential rate on $P^0$, choosing $i$ after the proposed exponent. By fixing a growing sequence of suitable $n_i$ beyond the stage thresholds and with $\log(1/p_i)/n_i\to0$, (12) also supplies a function $\psi(n)=o(n)$ for the near-exponential lower along that subsequence. Define it at these indices by the negative logarithm of the right-hand side, and arbitrarily as zero elsewhere. We do not claim a lower for every prescribed $\psi$ against the learner specifically constructed for that profile in §3.

Finally a nontrivial class has at least two different possible labels at one instance. The two distributions on that single instance with label probabilities $3/4,1/4$ interchanged have positive loss gap $(1/2)$ from predicting the nonoptimal label. The all-same-label training event has probabilities at least $4^{-n}$ under both; the learner's conditional output law cannot favor both labels. Thus one fixed distribution gives excess at least $(1/4)4^{-n}$ on infinitely many $n$. A singleton class is learned with exactly zero excess.

## 6. Binary fast-side equivalence and concrete examples

When $Y=\{0,1\}$, any graph in the product closure has exactly one label at each point, since that condition is clopen for two labels. So no two distinct closure graphs extend each other. If $K$ is uncountable, choose two distinct condensation members in each uncountable node family. They differ at some coordinate, and the two corresponding ordinary label cylinders retain uncountably many members. Recursion gives an infinite ordinary Littlestone tree; every finite path of its labels is realized by $H$ by product closure. Conversely each infinite path in an infinite Littlestone tree extends to a graph in $K$ by compactness of the clopen path cylinders, and different paths give different total classifiers. There are continuum many paths, so $K$ is uncountable. Also every infinite binary class has an infinite positive eluder chain by keeping infinitely many witnesses in a nontrivial label split, as in the direct prior.

* **Exact linear proper regime:** on $X=\mathbb N$, the binary tails $h_m(x)=1_{\{x>m\}}$ for $m\ge1$ have closure consisting of those tails plus the all-zero classifier $g$ (any sequence of unbounded cutoffs converges pointwise to zero). Any finite mixture of tails has disagreement one with $g$ at an instance larger than all its cutoffs. Hence $\kappa_H(g)=1$, giving exact linear proper learning, though the binary improper theory admits near-exponential rates.
* **Near-exponential proper regime:** the binary singleton class $h_m(x)=1_{\{x=m\}}$ has closure the class plus all-zero. Uniform mixtures of $L$ distinct singletons have maximal disagreement $1/L$ with zero, so every closure member meets (2). The infinite class has a positive chain. The theorem recovers the proper near-exponential behavior already mentioned by Hanneke–Xu for this class, and gives a general structural criterion.
* **Countably many maximal graphs, uncountable partial closure:** for every finite subset $S\subset\mathbb N$ make $h_S$ predict one common label $*$ on $S$, and its own distinct private label outside $S$. Also include the all-common classifier. This is a countable variant of the classical multiclass Cantor construction. The closure contains the partial all-common agreements of every infinite subset, by taking increasing finite subsets with distinct private labels, so it is uncountable. But a closure graph containing any private label belongs to its unique originating total hypothesis, because the corresponding cylinder intersected with $H$ is a singleton. All other closure graphs extend to the all-common classifier. Thus all maxima are actual total hypotheses and countable; (2) vanishes. The class has an infinite positive chain (finite prefixes of the all-common label). It lies in the near-exponential optimal proper regime. This illustrates why the criterion cannot replace $M$ by $K$ or merely use the graph dimension.

The theorem is a complete *fast-side* classification. In the uncountable maximal regime, it establishes the impossibility of any faster-than-linear proper universal learning without asserting that linear learning is always possible. The class and learner may be noncomputable; no actual training or finite-resource implementation is asserted.

## Reproduction

The bundled deterministic Python standard-library fixture checks finite agreement closures and maximal extensions, literal incompatible witness-cylinder splits, finite-prefix near-optimal decisions, actual proper agreement-prefix extension, the exchangeable unique-maximum tail identity, finite-mixture obstruction and approximation examples, actual pointwise prefix domination and randomized-output error charges, and finite-label likelihood-ratio lower controls, using rational arithmetic. Finite tests are not a proof of the infinite theorem. Run bash replay.sh after verifying SHA256SUMS; all controls are exact.
