# Sharp dense approximate order-statistic selection with persistent comparison faults

Research checkpoint, 2026-12-30. Abstract opaque-key comparison complexity, homogeneous known fixed error probability, not a physical sorting kernel, not measured GPU/LLM performance.

## 1. Theorem and prior gate

There are n distinct elements. The unknown total order is fixed, each unordered pair has an independent Bernoulli(p) reversal bit for fixed known 0<p<1/2, and all calls to the same pair give its fixed noisy answer. We require success on every total order. Let the query budget be worst-input expected number of noisy calls; repetitions do not give new information.

**Theorem.** For sufficiently large fixed C_p, uniformly over integer

    C_p log n <= r <= k/8,       k <= n/2,
    A = k log n / r^2 >= 1,

the optimal expected query complexity of outputting a rank in [k-r,k+r] with probability at least 1-1/n is
    
    Theta_p(n (1+log A)).

The new upper bound is actually a deterministic comparison cap (allowing the stated failure probability); the lower applies even to expected query counts. This resolves the entire dense high-probability strict-interior rank regime of the persistent model, including near-tail k=Theta(log n) (when the parameter window is nonempty), and all intermediate additive tolerances. The genuine lower bound is the previously independently checked and published resampling theorem in result sharp-noisy-approximate-order-statistics, public main 0758a410 (source 99d0b6e8), transferred by memoizing the first response of each unordered pair. This checkpoint contributes the matching persistent-specific upper. We also prove the information-theoretic necessity of the radius order r=Omega_p(log(1/delta)) for any persistent rank window with failure delta, regardless of query count (Section 6); the logarithmic high-probability feasibility scale is sharp up to p-dependent constants. We do not claim the entire SUBLINEAR regime or a sharp feasible-radius constant.

Direct current priors:
* Liu, Fan, Chang, Information and Computation 313 (December 2026), 105509, DOI 10.1016/j.ic.2026.105509, https://www.sciencedirect.com/science/article/pii/S0890540126001069 . Their optimal APX-MIN algorithm handles ranks O(log n) near the minimum; Future Directions explicitly asks about k-th order statistics at logarithmic tolerance with high probability. Their filter and Trial use fresh pairs; we credit the central reference/filter idea. Our method estimates retained prefix counts after arbitrary many filters and treats the central region with narrow proxy banks and affine de-biasing; it is not their minimum algorithm.
* Huang, Liu, Rutschmann, JCSS 155 (February 2026), DOI 10.1016/j.jcss.2025.103699, https://www.sciencedirect.com/science/article/pii/S0022000025000819 : Theorems 2, 6, 7 explicitly use independent *repetitions* and leave the dense gap. Neither their multiset purification with resampling nor our earlier resampling theorem is a persistent upper.
* Braverman–Mossel, Noisy sorting without resampling, arXiv:0707.1051v1, https://arxiv.org/pdf/0707.1051 . Theorems 3–5 give O_p(m log m) distinct comparisons at failure O(m^{-beta}) for each fixed beta, max dislocation O_{p,beta}(log m); Corollaries 12–13 and Lemma 14 give the more explicit any-optimum bound O_p(log m+log(1/epsilon)) with failure <=2epsilon. We use these established query results on *fresh* banks, not claim their comparison bound is new. The recent linearithmic computational sorting frontier, including Geissmann et al. arXiv:2508.19785v1, and the repository's authorized public all-p persistent sorting results 861df7de/3bb96373, is stronger in computational time but still sorts everything at n log n queries. The present theorem saves asymptotically many queries when A=n^{o(1)}, not just a case already following this sorting bound.
* Hexagon 2612.09453v1 (December 22), https://hexagonmath.org/pdf/2612.09453v1, treats exact multiselection with independent repeated comparisons, not this model/proximity task. Current Dec30 searches concerning persistent approximate median/k-th selection, sublinear, Quickselect, all-p and high probability found no equal dense theorem.

All constants below can be increased depending only on p. For sufficiently small n a constant threshold may render the stated range empty; standard asymptotic constants cover any remaining finite cases.

## 2. Clean banks and established sorting primitive

Write H=ln n; for convenience n is large. All retained subsets in the algorithm are **clean**: conditional on the entire previous history, all unordered pairs INTERNAL to the retained subset have never been queried; they carry their original independent reversal bits. This is automatic initially. A step samples a reference set P from the current clean subset, possibly queries inside P, and uses only edges from P to its complement. EVER queried edges in this step touch P. Discarding all P before retaining any complement subset reestablishes cleanliness, even when retention depends on the cross comparisons. A direct adaptive conditional independence argument proves the assertion: once previous queried identities, outcomes and all private coins are fixed, the likelihood factors constrain exactly queried reversal bits; no unqueried ones. Intra-reference comparison outcomes determining which proxies to use are conditionally independent of all cross bits.

We will use two BM consequences with global confidence n^{-4}. For any clean bank of size b>=n^{1/3}, take fixed beta sufficiently large (e.g. 18 with constants absorbed). Its query-bounded algorithm gives a permutation all of whose positions differ from true positions by at most D_p H, with probability 1-O(n^{-5}), using O_p(b H) calls. Truncate at a sufficiently large known constant times b H calls and call a truncation failure; BM Theorem 5 and its Lemmas 17–18 give the same guarantees if the budget is stated with a high-probability sampling cap. Cache repeated pairs. All assertions are conditional on any incoming clean bank/history. This is just the fixed-beta theorem; no variable-beta strengthening is required.

For a final clean bank of size b<n^{1/2}, query ALL its pairs (<=n/2 calls), then compute an optimal maximum agreement permutation by arbitrary computation. Corollaries 12–13 and Lemma 14 of BM with epsilon=n^{-6} imply maximum dislocation D_p H with probability >=1-2 n^{-6}, also valid when D_p H>=b (trivial bound). For b>=n^{1/2} use the first primitive. Thus a final sort of b costs O_p(bH+n) calls with confidence 1-O(n^{-5}); if b>=n^{1/2} the actual bound is O_p(bH). Only comparison counts are asserted.

Standard concentration facts used below: sampling B elements uniformly without replacement from a finite ordered population produces hypergeometric prefix counts, with multiplicative Chernoff bounds for counts in fixed intervals and additive Hoeffding bounds 2 exp(-2 a^2/B) for deviations a in each fixed prefix. The corresponding binomial mgf upper holds for the number of sampled elements belonging to an arbitrary fixed subset (sampling without replacement is negatively dependent). Independent bounded Bernoulli variables obey Hoeffding and maximal Bernstein/Freedman; we can condition on all prior queried edges and use these inequalities at clean steps.

## 3. Tail filtering without multiplicity or replacement

We first reduce the problem to a clean subset of size m<=8k while retaining an accurate rank map of the ORIGINAL target. This phase is skipped when n<=8k. All choices of sample and majority count described here depend only on public parameters and observed states, not true ranks.

For stage i=0,1,..., while m>8k, take an odd d_i so that its independent-majority error eta_i satisfies
    
    eta_i <= c_p' min{1,1/A}/(i+1)^2,      eta_i <= .001,
    d_i = O_p(1+log A+log(i+2)),                                      (1)

with c_p'>0 sufficiently small chosen below. Such d_i follows from Hoeffding; eta_i is its actual known binomial error. Draw a uniform reference sample P_i of size B=ceil(K_p H), with K_p sufficiently large. Constants can ensure B<.01m since k>=8r and r>=C_p H, by choosing C_p after K_p. Query all pairs inside P_i, use their noisy comparison scores to estimate each reference's position in the SAMPLE (affine expectation given p). Choose d_i references closest to middle estimated sample rank, breaking ties arbitrarily. Since i=O(log n) on any continuing path and A<=nH, d_i<=c B for sufficiently large K_p. All remaining sample members are also discarded.

With conditional failure <=n^{-5}, every selected reference has true rank in [.30m,.70m] in current subset. Here are details. A sample rank in [.40B,.60B] has population rank in [.30m,.70m] if the number of sample points among first .30m is <.40B and among first .70m is >.60B (hypergeometric Chernoff). For each sample vertex, its number of noisy wins has expectation affine in true sample rank, slope of magnitude 1-2p; Hoeffding and a union over B points show all estimated sample ranks are within .01B of true sample ranks with probability 1-n^{-6}, by increasing K_p. There are >.1B actual sample nodes with ranks in [.45B,.55B]; choosing the d_i closest estimated positions to midpoint then selects only ranks [.40B,.60B] (take d_i<.05B). Subtle dependence between score rows is irrelevant to the union bound. Call this reference quality event G_i. It depends only on sample identities and intra-sample noise, not comparisons to the complement.

Compare every element of the complement to all d_i proxies, once each, and keep it iff the majority says it is below the proxies. Discard the whole sample, including nonproxies. On G_i every element of ORIGINAL rank at most k+r still present lies strictly below all proxies (the original prefix contains at most k+r<.15m current elements). Their keep decisions are therefore independent Bernoulli(1-eta_i) conditional on all reference information. Elements above .70m all have keep probability eta_i; those below .30m all have keep probability 1-eta_i. The remaining elements may have arbitrary inhomogeneous keep probabilities, but their labels are independent because disjoint cross edges are used for distinct elements. Hoeffding gives .20m<=m'<=.80m except with probability e^{-c m}<=n^{-5}, using B<=.01m and eta_i<=.001. Explicitly enforce these size guards; if either fails, report failure and stop. All paths thus have at most O(log n) stages, and a union bound charges o(1/n) failure for bad references/size guards. No computation tries to test G_i.

**Prefix accounting with random stopping.** For either u=k-r or u=k+r, let Y_i(u) count original ranks <=u in the active set before stage i. Set alpha_i=prod_{j<i}(1-eta_j), alpha_0=1. By (1), alpha_i>=.99 for sufficiently small c_p'. The algorithm can compute the values alpha_i exactly from the known p and d_i. Let D_i(u) count these prefix elements in the discarded sample P_i. Conditional on the previous history, its mean is <=B u / m_i. All paths up to termination satisfy

    sum_{i active} u/m_i <= (u/m_last) sum_{j>=0} .8^j = O(1),       (2)

because m_i>8k while active and m_{i+1}<=.8m_i whenever continuing. This also applies if a stage aborts. The hypergeometric mgf inequality for D_i and the exponential supermartingale, with the pathwise upper bound on the cumulative conditional means (2), give Pr(sum_i D_i>C1 B+C2 H)<=n^{-6}. For example the mgf at parameter 1 has compensator (e-1) B u/m_i, so Markov at C1 B+6H suffices. This argument uses the sample's actual physical deletion, including all nonproxy members.

After reference sampling and selection, on G_i define E_i=Y_{i+1}(u)-(1-eta_i)(Y_i(u)-D_i(u)), the sum of centered independent retention bits on that original prefix. The exact telescoping identity is

    Y_J(u)/alpha_J = u - sum_{i<J} D_i(u)/alpha_i
                      + sum_{i<J} E_i/alpha_{i+1}.                 (3)

For a formal martingale, expose samples and their intra-sample outcomes first; stop on the first failure of G_i BEFORE reading its prefix-majority labels (failure need not be detectable by algorithm). On every nonstopped step expose prefix labels one at a time; each centered contribution divided by alpha_{i+1} has conditional mean zero, absolute value <=2, and conditional variance <=4 eta_i. The sum of conditional variances is <=4(k+r) sum eta_i <=C c_p' r^2/H, since A=kH/r^2>=1. Size-guard failure can stop only after that step's prefix labels, exposing other cross labels afterward. No conditioning on successful size-guard outcomes is used to establish a martingale. Stopping times are bounded by O(log n); if necessary fill the rest of the increments with zeros. Freedman at final absolute deviation r/100 gives probability <=2 exp(-c min{r^2/(c_p' r^2/H),r})<=n^{-6} by choosing first c_p' small and then C_p large so r>=C_p H. The sample term in (3) is <=2(C1 B+6H)<=r/100 under the same large radius constant. Apply both bounds to the two prefixes. Thus except with o(1/n), at normal exit J,

    |Y_J(u)/alpha_J-u| <= r/50        (u=k-r,k+r).                   (4)

No claim is made that individual retained ranks or the proxy ranks are known or that every good input element survives. The cumulative debiasing is what avoids a logarithmic loss from repeatedly thinning the same target prefix.

At the tail exit compute x=clip_{[1,m]}(alpha_J k), s=r/2. If the phase was skipped use x=k,s=r/2 as well. On (4), alpha_J k is already in [1,m], and Y_J(k-r)<x-s, Y_J(k+r)>x+s by alpha_J>=.99. Therefore every retained answer with rank within s of x is acceptable in the original problem (in fact it avoids the lower boundary). The new set is clean. In every continuing outcome m<=8k and x<=k; if a guard failed, report failure rather than continue.

**Work.** Tail reference comparisons cost O_p(H^2) per stage. Every other element is queried against d_i proxies, hence total cross comparisons are bounded by sum_i .8^i n O_p(1+log A+log(i+2))=O_p(n(1+log A)). The additive O_p(H^3) reference cost is O(n) for sufficiently large n. This bound holds even on bad paths subject to the actual size guards.

## 4. Finish easy dense regimes by fresh sorting

If k<=n/H, or A>=n^{1/10}, sort the clean tail-exit subset and output position nearest to x. By Section 2 it has actual rank within D_p H+1 of x with failure O(n^{-5}). Choose C_p so s=r/2>=D_p H+1. If its size b>=n^{1/2}, query cost O_p(bH)<=O_p(n) in the first case since b<=8k, or <=O_p(n log A) in the second. If b<n^{1/2}, all-pairs cost <=n. Thus the desired bound holds for every k<=n/H, including k of logarithmic or polylogarithmic size; this is not obtained by sorting the original whole set.

The only remaining regime has k>n/H, A<n^{1/10}, and dense A>=1. It implies

    n^{.45}<r<=sqrt(n H),          s_initial=r/2.                    (5)

We next shrink the clean subset until m<=n/H. At that point Section 2 again supplies a final dislocation O_p(H) within the maintained s and query cost O_p(n).

## 5. Narrow proxy partitioning for the remaining central regime

Maintain current rank center x in [1,m] and real tolerance s, initialized as above. Every step enforces valid subset nonempty, .20m<=m'<=.80m (abort on violation); thus until the stop m<=n/H there are at most O(log H) steps. Each accepted retention takes s'=.85s. On EVERY path in this phase while m>n/H, (5) gives

    s >= n^{.45}/H^{C3},      s<=sqrt(n H),      m<=n,
    s/m=o(1),       s/H -> infinity,       s^3/(m H^2) -> infinity, (6)

with some fixed absolute C3, for large n. The last three follow from the first bounds and m>n/H. These asymptotic margins are orders of magnitude, not equality conditions. A cap failure at any point is reported as failure.

Put a=s/1000. Choose odd d and eta (its known majority error) with
    
    eta<=min(.01, a^2/(100 m H)),
    d=O_p(1+log_+(m H/s^2)).                                         (7)

This uses a/H->infinity from (6). Draw a uniform sample P of b=ceil(K_p m H/s) elements without replacement, f=b/m. By (6), f=o(1), so f<=.01. Also b>=n^{1/3} for sufficiently large n (m>n/H and s<=sqrt(nH)), b=O_p(m H/s). Sort P by the fixed-beta BM query primitive of Section 2. Take its d middle-position sample elements as proxies, and choose one of those as representative t (unknown true current rank, but identity known). All these choices depend on P-internal information only.

We require three high-probability reference and sample properties:
(i) the proxies are inside [.30m,.70m] and have common true-rank span at most a;
(ii) for every current prefix u, |S(u)-fu|<=a where S(u) counts sampled ranks <=u;
(iii) BM max displacement <=D_p H in sample.
Here is a direct proof. BM supplies (iii). By (7), d=O_p(H), so proxy true SAMPLE positions are within O_p(H) of b/2. Hypergeometric lower/upper quartile concentration ensures these positions belong in population [.30m,.70m] (b>>H). To get span, use every integer interval of length floor(a/2) in the current population: its expected number of sample points is >=c K_p H (by b=ceil(K_p m H/s), a=s/1000). Taking K_p large, multiplicative Chernoff and union over <=m such intervals give, except with O(n^{-5}), more sample points in each than the whole O_p(H) width of proxy sample positions. Two proxies separated by >a would enclose such an interval, contradiction. For (ii), union additive Hoeffding over m+1 prefixes gives 2(m+1)exp(-2a^2/b)=O(n^{-5}), because
    
    a^2/b=Omega_p(s^3/(mH)) >> H

by (6). This full-prefix deletion estimate is for analysis only. The algorithm never knows the true ranks.

For each remaining element query once against each of the d proxies, label 'low' if majority says below, and let Z count low labels. Define
    
    t_hat=1+(Z-eta(m-b))/((1-2eta)(1-f)).                             (8)

To analyze the observed majority bits, condition on P and all its internal history. For each complement element, the d cross reversal bits are independent of this history and of reversal bits for every other complement element. Define a hypothetical ideal majority label by using those SAME reversal bits on comparisons in which every proxy has the true rank of the representative t. These labels are therefore independent with error eta. This is solely a coupling of abstract proof variables; the algorithm never resamples or changes observations. Outside the physical interval spanned by proxies, observed and ideal labels are identical. Inside it, at most a complement elements can differ on any outcomes, so actual and ideal counts of low or high in EVERY true prefix differ by at most a. By (7), maximal Bernstein with conditional total ideal-label variance <=m eta and a>>H implies all centered ideal prefix deviations <=a, except with O(n^{-5}) (choose the numeric constant in (7) smaller if desired; the exponent is at least 20H for large n).

Together with the deletion estimate (ii), this gives:
* |t_hat-t|<=4a, since ideal expected total low count is eta(m-b)+(1-2eta)(t-1-S(t-1)), and |S(t-1)-f(t-1)|<=a; actual total differs by <=2a from ideal expectation. Denominator in (8) >=.97.
* After retaining low or high, every needed original-current prefix u on the appropriate true side has actual retained count C(u) differing by <=5a from the affine function
     
      low,  u<t:    g(u)=(1-eta)(1-f)u;
      high, u>=t:   g(u)=(1-f)[eta(t-1)+(1-eta)(u-t)].              (9)
     
  Indeed in the low case ideal mean is (1-eta)(u-S(u)), and in high case it is eta(t-1-S(t-1))+(1-eta)(u-t-[S(u)-S(t)]); use S(t)=S(t-1)+1 since t belongs to sample, and |S(u)-fu|<=a. The latter expression differs from (9) by <=3a (allowing an extra 1<a when replacing the at-most-one rank endpoint); ideal-label deviation <=a and ambiguity <=a yield the stated 5a. The same <=5a bound holds for the TOTAL retained count against its ideal affine endpoint (use the low-side piecewise expression at u=m, whose coefficients similarly give bounded deletion error; for high side (9) holds). More precisely g(x) for x on the chosen true side lies between zero and the expected retained ideal total up to <=3a, by monotonicity of the piecewise-linear expected count and deletion error. This is enough for clipping below.

**Actual continuation.** If |t_hat-x|<=.98s, return representative t (even though it was a proxy, this is a final output). The true rank then differs by <=.984s from x. Else choose low if t_hat>x, high otherwise. Require .29m<=t_hat<=.71m and the size guard .20m<=m'<=.80m, aborting on a violation. On the good events above these hold: t is central, a=o(m), f<=.01, eta<=.01, proxy ambiguity at most a=o(m); hence the expected retained counts for either side are between .28m and .71m and actual error o(m). Put

      low:    x'_0=(1-eta)(1-f)x;
      high:   x'_0=(1-f)[eta(t_hat-1)+(1-eta)(x-t_hat)].

Clip x'_0 to [1,m'] to obtain x', discard ALL sample elements, retain the indicated complement subset, and set s'=.85s. The new subset is clean by Section 2.

**Rank transfer, including rounding/clipping.** On the good events and nonreturn, the true pivot lies outside [x-.976s,x+.976s] on the estimated side. Thus the entire subinterval [x-.95s,x+.95s], intersect current valid rank range, lies on the kept side. Extend (9) affinely to x. Both slopes are (1-eta)(1-f)>=.9801. The estimate substituted for t in x'_0 changes g(x) by <=4a. The chosen true-side g(x) lies in [0,m'+5a] up to an endpoint error <=1 (as explained above). Clipping then gives |x'-g(x)|<=13a+1: distance of x'_0 to [1,m'] <=9a+1. If a surviving element has previous current rank ell<x-s, use u=floor(x-.95s)>=ell; its retained rank j<=C(u)<=g(x)-.95*.9801s+5a. If ell>x+s, use u=floor(x+.95s)<ell; j>=C(u)+1>=g(x)+.9801(.95s-1)-5a+1. When a boundary is outside the physical range the corresponding bad ell cannot exist. These inequalities imply |j-x'|>.85s in either case, since .95*.9801-.85>.08, and (18a+2)/s=.018+o(1). Thus all outputs within s' of x' in the retained subset satisfy the preceding tolerance. This is a deterministic implication on the good deviation events, not an independence assumption about the later output. The true pivot's presence in the discarded sample is fully accounted for by S(t).

**Cost/confidence.** Per nonterminal step the fresh sample sort costs O_p(b H)=O_p(m H^2/s), and cross majority costs O_p(m(1+log_+(mH/s^2))). All paths obey m_j<=.8^j m_0, s_j=.85^j s_0, where m_0<=8k and s_0=r/2. Thus log_+(m_jH/s_j^2)<=log_+ A+O(1+j), even though .8/.85^2>1; geometric summation gives O_p(n(1+log A)). The sample sums satisfy sum_j m_jH^2/s_j<=O(nH^2/r) by .8/.85<1, which is o(n) under (5). Total initial sample comparisons, possible capped BM failures and actual size-guard failures are within these deterministic upper bounds. The union of the O(log H) step failures above is o(1/n). At terminal m<=n/H, retained s remains >>H by (6) (including one last .85 factor); fresh BM or all-pairs final sort as in Section 2 succeeds at position nearest to x, costs O_p(n), and is within s. Consecutive rank-transfer implications and (4) yield original rank tolerance r.

## 6. Matching lower and scope

The published 99d0b6e8/0758a410 independent-resampling bound is Omega_p(n min{A,1+log_+ A+H/r}) for H=ln(1/delta), 1<=r<=k/8, k<=n/2, delta<=1/4. It applies to every persistent algorithm by simulating that algorithm with a resampling oracle and memoizing the first response to each pair. For H=ln n, A>=1 and r>=C_p H, min{A,1+log A+H/r}=Theta(1+log A) (use ln A<=A-1; H/r bounded). Sections 2–5 give the matching upper with failure at most 1/n for large n, since all conditional failure and martingale bounds sum to o(1/n). No full-sort baseline can match this when A is close to 1, but the result is purely comparison-query theory and uses BM potentially high polynomial or exhaustive computation in small terminal banks. No claim is made for optimal runtime, arbitrary confidence outside this high-probability range, narrower radii, sublinear A, or adversarial corruptions.

**Feasibility of persistent rank windows, independent of query count.** For any non-full consecutive rank interval I=[a,b] of width w=b-a+1 with b<n, write R=(1-p)/p>1. A pointwise failure guarantee delta must satisfy

    delta >= 1/(1+w R^w).                                            (10)

To see this, grant the algorithm the full persistent noisy tournament for free. (An algorithm with fewer observations can be simulated from it and its private coins.) For every true order pi and every object v whose true rank j lies in I, define pi' by moving v to position b+1 and shifting the intervening objects one rank lower. Only the b+1-j<=w pair truths involving v and the crossed elements change. Hence, for every complete noisy tournament, the likelihood under pi' is at least R^{-w} times the likelihood under pi. The output event for v therefore obeys P_pi'(out=v)>=R^{-w}P_pi(out=v), including arbitrary private randomization. For each image pair (pi',v), necessarily v has rank b+1, and its preimages number at most w, one inverse move for each j in I. Sum the displayed inequality over all pi and v in I(pi), or equivalently average under the uniform prior on orders. Pointwise correctness gives n! (1-delta) for the left success sum; the image sum is at most w R^w n! delta because outputting rank b+1 is a failure under each pi'. Rearrangement gives (10). If b=n and a>1 use the mirror move to a-1. Thus for w=2r+1 and delta=1/n, H<=log(1+wR^w)=O_p(r+1), proving r=Omega_p(log n) even with unlimited persistent observations. This is the general consecutive-window version of the logarithmic obstruction also seen for the approximate minimum in Liu–Fan–Chang Theorem 20; we do not claim their minimum bound is new. It is included to delimit the feasible-radius scale of our matching dense theorem.

## 7. Exact replay

Check SHA256SUMS, then run python3 -B verify.py > replay.json and compare with evidence.json. Replay tests actual disjoint physical proxy/candidate banks, majority correction outside the proxy span using the same literal edge reversal bits, deleted-sample prefix identities incl rank of the removed representative, cumulative prefix survival identity with rational products/deletions/conditional errors, clipping and actual rank-transfer over retained candidates, multi-step transitive original ranks, and literal rank-moving observation likelihood ratios and preimage multiplicities for (10). Finite exact controls support the algebra and physical invariants; probabilistic and asymptotic statements are proved above, not inferred from simulations.
