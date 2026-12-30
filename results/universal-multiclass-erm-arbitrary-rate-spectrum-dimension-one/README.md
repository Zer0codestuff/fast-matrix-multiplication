# Arbitrary universal agnostic ERM rate spectra at multiclass dimension one

Candidate theorem (December 30, 2026). This is a purely statistical construction for countable discrete spaces and 0–1 classification loss, not an actual optimizer, empirical model, or hardware benchmark.

## 1. Main theorem and precise prior gap

Let $r:\mathbb N_{\ge1}\to(0,1]$ be any profile with
\[
 r(n)\downarrow0,\qquad nr(n)^2\ \text{nondecreasing}.
\tag{1}
\]
There exist countably infinite discrete instance and label spaces, and a countable class $H$ of total classifiers, such that:

* The usual multiclass Littlestone, Natarajan and Daniely–Shalev-Shwartz dimensions of $H$ are all one, while its graph dimension is infinite.
* For every fixed distribution $P$ on the labeled domain, every sequence of exact empirical risk minimizers, with arbitrary tie-breaking, has expected excess risk $o_P(r(n))$. In fact the expectation of the largest excess risk among empirical minimizers is $o_P(r(n))$.
* For every nonnegative $s(n)=o(r(n))$, there is one fixed deterministic-label distribution $P$ on this same domain and one explicitly specified ERM tie-breaking rule (the same rule for all such distributions) whose expected excess risk exceeds $s(n)$ for infinitely many $n$. More strongly, it exceeds $\ell s(n)$ along a subsequence indexed by $\ell\to\infty$ when $s(n)>0$. The best in-class risk is positive and attained.

Thus every admissible profile is an exact little-o worst-ERM universal rate, in the sense of the direct small-o quantifiers of Hanneke–Xu's Definition 3. In particular every power $r(n)=n^{-\theta}$, $0<\theta\le1/2$, and infinitely many logarithmic and slower monotone profiles occur. This is a continuum spectrum, not a finite trichotomy. The construction also has infinite graph dimension even for fixed profiles with universal rates polynomially faster than arbitrary slow rates. Neither finite graph dimension nor infinite graph dimension determines these universal ERM rates. This statement concerns worst-tie **proper ERM**, not optimal improper learning or uniform PAC rates; it does not assert that every possible class belongs to the family or classify rates outside (1).

**Direct comparison.** Steve Hanneke and Mingyue Xu, [Universal Rates of ERM for Agnostic Learning](https://arxiv.org/abs/2506.14110), arXiv:2506.14110v2 (July 2025), final COLT 2025, [PMLR 291:2666–2703](https://proceedings.mlr.press/v291/hanneke25b.html), Theorem 5 proves the binary exponential / super-root / arbitrarily-slow trichotomy; Definition 3 uses the all-distributions upper and the every-faster-profile single-distribution lower quantifiers. Section 6, pp.12–13 of the arXiv PDF, explicitly leaves infinite-label multiclass universal ERM rates as a future direction and notes that applying the binary loss-class characterization is not valid. Their two-point example is not an intermediate-rate hierarchy. The earlier [Universal Rates of Empirical Risk Minimization](https://arxiv.org/abs/2412.02810), NeurIPS 2024, concerns the binary realizable model. [Universal Rates for Multiclass Learning](https://arxiv.org/abs/2307.02066), COLT 2023, concerns the best attainable realizable rate, not worst-tie agnostic ERM. The countable-label full-algorithm agnostic universal problem is also different because a learner need not be a proper ERM. The 2026 optimistic uniform multiclass PAC rates, [arXiv:2608.10869](https://arxiv.org/abs/2608.10869), are uniform distribution guarantees for optimal learning and do not give this fixed-distribution worst-ERM spectrum. Classical multiclass Cantor examples and the graph/DS distinction are not new here; the novel replicated-anchor burden ties every useful rich-label gain to many disjoint unavoidable debits without ever giving a second shared label at a point. A current targeted arXiv/GitHub/2025–26 primary search found no equal-scope arbitrary universal rate spectrum for worst-tie multiclass agnostic ERM.

## 2. A total multiclass class with a partial agreement limit

Use an integer index $j\ge1$ and integers $q_j=4^j$. Dropping a finite initial segment if needed, define
\[
 M_j=\lceil 1/r(q_j)\rceil,\qquad K_j=\lfloor q_j r(q_j)\rfloor\ge2.
\tag{2}
\]
We have $q_j r(q_j)^2\ge r(1)^2>0$, so $K_j\to\infty$, and
\[
 1/M_j\le r(q_j),\quad K_j/M_j\le q_jr(q_j)^2,\quad
 K_jM_j\ge q_j/2,\quad M_j\le 2/r(q_j).
\tag{3}
\]
Let $A_j=\{a_{ji}:1\le i\le M_j\}$ be disjoint anchor banks, and $B_j=\{b_{jk}:1\le k\le K_j\}$ be disjoint rich banks. Together with a common point $a_0$, these exhaust the countable instance space. Labels are $0,1$, and a distinct private symbol $\lambda_{j,i,S}$ for every $j$, $i\in[M_j]$ and $S\subseteq B_j$.

The total classifier $h=h_{j,i,S}$ predicts:
* label 0 on $a_0$ and every anchor except $a_{ji}$;
* label 1 on every point of $S$;
* its own private symbol $\lambda_h$ everywhere else, including $a_{ji}$, every other rich bank, and $B_j\setminus S$.

In particular the private labels are genuine classifier outputs, not abstentions or missing labels. Each hypothesis is a total function. At each point there is at most one label that is shared between distinct hypotheses; every other possible output uniquely identifies a hypothesis. The common point has only label 0.

For Littlestone dimension, a depth-two tree would require each of the two distinct labels at its root to be consistent with two hypotheses differing at the next node. At least one of the labels is private, impossible. For Natarajan dimension, two-coordinate shattering would similarly require two hypotheses with each fixed root label; impossible. For DS dimension, in any two-or-more-coordinate pseudo-cube, every vertex must have a distinct neighbor differing only in each coordinate. A private label in one of its coordinates precludes any distinct neighbor at a different coordinate. Thus all pseudo-cube vertices would have to use only common labels at every coordinate, so be identical, also impossible. All three dimensions are at least one since the class contains distinct classifiers at an anchor or rich point. But all subsets of the labeled set $\{(x,1):x\in B_j\}$ are literal agreement traces of $h_{j,i,S}$ for a fixed $i$. Hence the graph dimension is at least $K_j$ for every $j$ and infinite.

This use of private labels is essential; if all the missing rich labels were a second common symbol, one could use them to pay off the anchor burden with an opposing label at the same rich bank. The partial agreement limit does not have to be a total classifier or a proper prediction, and we never use it as one.

## 3. Upper bound for all distributions and all exact empirical ties

For a fixed arbitrary distribution $P$, write
\[
 A=P((a_0,0)\text{ or an anchor with label }0),\quad
 a_{ji}=P(a_{ji},0),\quad U_j=\sum_i a_{ji},
\quad w_{jk}=P(b_{jk},1),\quad W_j=\sum_k w_{jk}.
\tag{4}
\]
The same letter $a_{ji}$ denotes the point or its mass only in (4) and formulas with probabilities; the meaning is unambiguous. For each hypothesis $h=h_{j,i,S}$ let $C_h$ be the set of labeled examples on which it predicts its private symbol and that symbol is the true label, and let $c_h=P(C_h)$. These sets $C_h$ are pairwise disjoint. The sets of anchor atoms and rich atoms in (4) are also disjoint. Put $w(S)=\sum_{b_{jk}\in S}w_{jk}$. The exact agreement probability is
\[
 F(h)=A-a_{ji}+w(S)+c_h.
\tag{5}
\]
There is the identical decomposition for every empirical measure (a hat on each mass). In particular $|\!F(h)-A\!|\le U_j+W_j+\sum_{h'\text{ of index }j}c_{h'}\to0$ uniformly within bank $j$, since the three masses are summable over $j$. For any sample there exists a sufficiently late bank with no observed anchor or rich example and a hypothesis whose private label was not observed. It achieves exactly $\widehat A$. The empirical maximizers exist because empirical scores lie in $\{0,1/n,\ldots,1\}$.

Let $F^*=\sup_h F(h)\ge A$. The empirical agreement process uniformly converges to $F(h)$ with exponentially small fixed-deviation tails under any fixed $P$: on the countable labeled domain, choose a finite set of atoms of mass at least $1-\eta$, then bound the total variation error by the sum of absolute empirical atom errors on it plus the two tail masses. The expected total variation goes to zero by letting first $n$ and then the finite set grow. Changing a single observation changes the supremum of absolute agreement deviations by at most $1/n$, so McDiarmid's inequality gives $\Pr(\sup_h|\widehat F(h)-F(h)|>\eta)\le\exp(-c_\eta n)$ for all sufficiently large $n$. This directly applies to the countable class without measurability assumptions beyond the discrete structure.

If $F^*>A$, the score convergence in (5) ensures all near-optimal hypotheses lie in finitely many finite banks. The supremum is attained and there is a strictly positive gap from it to every strictly suboptimal score. The fixed-deviation bound therefore excludes all suboptimal ERM outputs with probability $1-\exp(-c_P n)$ for sufficiently large $n$. This case is exponentially fast.

Suppose now that $F^*=A$. For every anchor index $i$, the full-positive hypothesis $h_{j,i,B_j}$ has score at most $A$, hence
\[
 W_j+c_{h_{j,i,B_j}}\le a_{ji},
 \qquad M_jW_j\le U_j.
\tag{6}
\]
This replicated-anchor inequality is the main accounting constraint. It applies for arbitrary stochastic labels and private-symbol masses, not only the eventual lower distribution.

Any empirical maximizer $h_{j,i,S}$ satisfies $\widehat F(h)\ge\widehat A$. Its nonnegative excess risk $e(h)=A-F(h)$ satisfies
\[
 \begin{aligned}
 e(h)&=a_{ji}-w(S)-c_h\\
 &\le |a_{ji}-\widehat a_{ji}|
     +|\widehat c_h-c_h|
     +\sum_{k=1}^{K_j}|\widehat w_{jk}-w_{jk}|.
 \end{aligned}
\tag{7}
\]
The right-hand side can be bounded independently of the selected empirical maximizer.

Fix $J$ and consider only banks $j\ge J$. Write
\[
 u_J=\sum_{j\ge J} U_j,\qquad
 v_J=\sum_{h\text{ of index }j\ge J} c_h.
\]
Both go to zero as $J\to\infty$. Since $\mathrm{Var}(\widehat p)\le p/n$ for any event of probability $p$, the expected supremum of the first deviations in (7) for $j\ge J$ is at most $\sqrt{u_J/n}$: the pointwise squared maximum is bounded by the sum of the squares, and Jensen's inequality applies to the square root. Similarly the expected supremum of private deviations is at most $\sqrt{v_J/n}$ by the disjointness of $C_h$.

For the rich term define $Z_j=\sum_{k=1}^{K_j}|\widehat w_{jk}-w_{jk}|$. The elementary estimates
\[
 \mathbb E Z_j^2\le K_j\sum_k\mathrm{Var}(\widehat w_{jk})
        \le K_j W_j/n,\qquad
 \mathbb E Z_j\le2W_j
\tag{8}
\]
are just Cauchy–Schwarz and nonnegativity. Split the indices at $q_j\le n$. For the early part within the tail $j\ge J$, use (3), (6), and (1) to obtain
\[
 \begin{aligned}
 \mathbb E\sup_{\substack{j\ge J\\ q_j\le n}} Z_j
 &\le\sqrt{\sum_{\substack{j\ge J\\ q_j\le n}} K_j W_j/n}\\
 &\le r(n)\sqrt{u_J}.
 \end{aligned}
\tag{9}
\]
For the later part, (3), (6), and monotonicity of $r$ give
\[
 \mathbb E\sup_{\substack{j\ge J\\q_j>n}} Z_j
 \le 2\sum_{\substack{j\ge J\\q_j>n}}W_j
 \le 2r(n)u_J.
\tag{10}
\]
These estimates avoid a union-bound logarithm or a summation of fractional powers of the bank masses.

Every fixed finite prefix $j<J$ contains finitely many hypotheses. If a positive-excess hypothesis from this prefix exists, let its smallest positive gap be $\Delta_J>0$. Any hypothesis with score within $\Delta_J/3$ of $F^*$, which exists by the definition of the supremum even if it is not attained, strictly outranks every such prefix hypothesis empirically whenever the uniform deviation is less than $\Delta_J/3$. Thus the probability that a positive-excess prefix term is any ERM is $\exp(-c_{P,J}n)$ eventually. Zero-excess prefix terms have nothing to bound. If no positive gap exists in the prefix the contribution is identically zero.

Combining (7)–(10) and the prefix event, the expected supremum of excess risks over every (possibly infinite) set of ERM outputs is at most
\[
 \exp(-c_{P,J}n)+\frac{\sqrt{u_J}+\sqrt{v_J}}{\sqrt n}
  +r(n)(\sqrt{u_J}+2u_J).
\tag{11}
\]
The empty-prefix or empty-tail supremum is zero. Since $r(n)\sqrt n\ge r(1)>0$, dividing by $r(n)$ and taking $\limsup_{n\to\infty}$ then $J\to\infty$ proves the claimed $o_P(r(n))$ upper, uniformly over all tie-breakers. The argument includes the root-scale endpoint and requires neither a margin assumption nor finite graph dimension.

## 4. Lower bound: fix a single distribution for each faster target

Let $s(n)=o(r(n))$ be any nonnegative target, writing $\rho(n)=s(n)/r(n)\to0$. We will select a sparse increasing sequence $j_\ell$ of active banks, leaving infinitely many others inactive. For bank $\ell$, choose a positive total mass budget $\beta_\ell$, with $\beta_1=1/64$. Write $M=M_{j_\ell}$, $K=K_{j_\ell}$ and $\epsilon=K^{-2}$. Its rich mass, anchor masses, and sample size are defined by
\[
 W_\ell=\frac{\beta_\ell}{1+M(1+\epsilon)},\quad
 P(b_{j_\ell k},1)=W_\ell/K,\quad
 P(a_{j_\ell i},0)=(1+\epsilon)W_\ell,\qquad
 n_\ell=\left\lfloor\frac{K}{8W_\ell}\right\rfloor.
\tag{12}
\]
Thus all anchor replicas have the same weight, and the total bank mass is exactly $\beta_\ell$. Put no mass on private-label examples or on inactive banks. The left-over mass $1-\sum_\ell\beta_\ell$ is put at $(a_0,0)$. This is a deterministic-label probability distribution.

The following choices make the induction noncircular. After $j_\ell$ and $n_\ell$ have been chosen, choose
\[
 0<\beta_{\ell+1}\le\min(\beta_\ell/2,\ 1/(128 n_\ell)).
\tag{13}
\]
For fixed $\beta_\ell>0$, we may take $j_\ell$ as large as needed. Indeed $K\to\infty$ and by (3), (12),
\[
 n_\ell\ge q_{j_\ell}/(16\beta_\ell)-1\ge q_{j_\ell}
 \quad\text{for sufficiently large }j_\ell,\qquad
 W_\ell\ge \beta_\ell/(3M)\ge\beta_\ell r(q_{j_\ell})/6
          \ge\beta_\ell r(n_\ell)/6.
\tag{14}
\]
Require $j_\ell>j_{\ell-1}+1$, $n_\ell>n_{\ell-1}$, and $\rho(n_\ell)\le\beta_\ell/(128\ell)$, which are all attainable since $n_\ell\to\infty$ along candidate large indices. Also require the finite earlier-bank exclusion bound below, and $K$ larger than an absolute constant from the probability estimates. Equation (13) gives $\sum_{u>\ell}\beta_u\le 1/(64n_\ell)$, while $\sum_\ell\beta_\ell\le1/32$. Future choices cannot change the masses of earlier blocks.

For this distribution $F^*=A$, attained at every inactive-bank hypothesis (infinite many). Indeed in active bank $\ell$ the full-positive score is $A-\epsilon W_\ell$, and all others in that bank have no greater score. Also $1-A=\sum_\ell W_\ell>0$; the in-class risk is strictly positive even though the labels are deterministic.

Fix $\ell$ and draw $n=n_\ell$ examples. Let $N_{B_u}$ denote the count in active rich bank $u$ (all have label 1), and $N_{a_{ui}}$ the count at its $i$-th anchor. Up to the common empirical baseline count, the maximal empirical agreement count in bank $u$ is exactly
\[
 N_{B_u}-\min_i N_{a_{ui}}.
\tag{15}
\]
For fixed earlier $u<\ell$, each difference $N_{B_u}-N_{a_{ui}}$ is a sum of IID variables in $[-1,1]$ with negative mean $-\epsilon_u W_u$. Hoeffding bounds its nonnegative probability by $\exp(-n(\epsilon_u W_u)^2/2)$. There are finitely many earlier replicas: choose $j_\ell$ in the induction so the union bound is at most $1/32$. By (13), the probability of observing anything in a future active bank is at most $1/64$. Inactive banks have identically zero gain. Thus those banks cannot match a strictly positive present-bank maximum except on events of total probability at most $3/64$.

We next show a uniform positive probability that the present bank itself has a strictly positive empirical gain and at most $K/2$ rich observations. Write $N_B=N_{B_\ell}$ and $N_a=N_{a_{\ell,1}}$. The two relevant categories have probabilities $W_\ell,(1+\epsilon)W_\ell$. In a comparison experiment both are replaced by their average $(1+\epsilon/2)W_\ell$, leaving the aggregate probability and all other categories unchanged. For one sample the total variation cost is at most $\epsilon W_\ell/2$, so for $n$ samples it is at most $n\epsilon W_\ell/2\le1/(16K)$. In the comparison experiment the counts are exchangeable. Conditional on $L=N_B+N_a$, $N_B\sim\operatorname{Binomial}(L,1/2)$. The mean of $L$ is $(2+\epsilon)nW_\ell=\Theta(K)$ uniformly for large $K$, since $K/8-W_\ell\le nW_\ell\le K/8$ and $W_\ell\le1$. Its variance is at most its mean. Chebyshev and the central-binomial bound $\Pr(\operatorname{Binomial}(L,1/2)=L/2)\le C/\sqrt{L+1}$ show that $\Pr(N_B=N_a)\to0$ uniformly as $K\to\infty$ in the comparison experiment. By symmetry and the coupling cost, for all sufficiently large $K$, the true probability $\Pr(N_B>N_a)\ge 7/16$.

Also $\mathbb E N_B=nW_\ell\le K/8$, so $\Pr(N_B>K/2)\le1/4$. Consequently the simultaneous event
\[
 N_B>N_a,\quad N_B\le K/2,\quad
 \text{no earlier bank has nonnegative gain and no future bank is observed}
\tag{16}
\]
has probability at least $7/16-1/4-3/64=9/64>1/8$; no independence between these events is needed.

Define one fixed ERM tie-breaking rule, valid on all finite samples (integer empirical scores guarantee attainment): choose the smallest bank $j$ among empirical maximizers, then smallest anchor index $i$, then smallest subset cardinality $|S|$, then a fixed lexicographic subset order. This depends on the class but not on the unknown distribution. On (16), bank $j_\ell$ has strictly positive gain and every other bank has at most zero gain, so the chosen bank is exactly $j_\ell$. For every minimizing anchor index, all literal empirical maximizers there accept every distinct observed rich point; conversely any superset of those points has the same agreement count because all other observed labels are 0 on anchors, 1 on rich points, never private. Consequently the smallest-cardinality subset is exactly the observed rich set; this has cardinality at most $N_B\le K/2$. By (5), (12), its excess risk is
\[
 (1+\epsilon)W_\ell-\frac{|S|}{K}W_\ell\ge W_\ell/2.
\tag{17}
\]
The expected excess risk is therefore at least $W_\ell/16\ge\beta_\ell r(n_\ell)/96\ge\ell s(n_\ell)$ (by (14) and the chosen $\rho$ bound) along the infinite subsequence. If the target is zero at some indices the strictly positive lower still applies. The theorem follows in the exact little-o quantifiers of the prior work.

## 5. Scope and implications

The mechanism realizes arbitrary monotone rate profiles subject to (1), including every intermediate inverse power strictly slower than the root rate, even with Natarajan/DS/Littlestone dimension one and countably many hypotheses. These rates are genuinely different: for two distinct powers in $(0,1/2]$, the faster upper is a little-o of the slower target; the latter's lower prohibits that same faster universal guarantee. Exactly the same argument separates any pair of profiles with a little-o relation. This settles a qualitative question about the multiclass extension of the binary theory: no finite menu of the binary type can characterize all agnostic universal ERM rates, and a finite fixed set of polynomial exponents cannot suffice either.

The construction uses distribution-dependent learning curves, not a uniform PAC estimate. It is an abstract impossibility/rate-spectrum theorem for the ERM principle, not a statement that all tie-breakers are equally bad, not an algorithmic lower bound for minimizing a concrete objective, and not a GPU, LLM or measured runtime claim. An arbitrary chosen rate profile may itself be noncomputable; the existence statement is mathematical. For computable profiles with effectively determined sizes (2), such as the explicit rational-power examples, the countable class is obtained by an ordinary integer enumeration.

## Reproduction

The bundled deterministic Python standard-library fixture evaluates literal total classifiers on finite anchor/rich banks, including private-output columns, and checks their actual agreement-score decomposition, single-common-label property, physical graph shattering, all finite empirical maximizing ties, inactive baseline witnesses, exact replicated-anchor inequalities, squared/first-moment rich ledgers under finite discrete distributions, and exact count-comparison/occupancy probability controls. Finite tests are useful independent arithmetic checks, not a proof of the asymptotic theorem. Run `bash replay.sh` after verifying `SHA256SUMS`; all outputs are exact rational/integer.
