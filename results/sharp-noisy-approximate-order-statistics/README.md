# The sharp comparison-complexity frontier of approximate order statistics under independent comparison noise

Research checkpoint, 2026-12-30. Abstract comparisons only; no physical sorting, numerical implementation, or measured hardware claim.

## 1. Statement and direct prior gate

There are n distinct opaque elements in an arbitrary unknown total order. A query to any pair returns the correct relative order with probability 1-p, for a fixed known 0<p<1/2. Every call, including repetitions, uses independent noise. The algorithm may randomize and adapt, and success is required on every input. Let C_p(n,k,r,delta) be the infimum of worst-input expected query count for returning an element of true rank in [k-r,k+r], with failure at most delta.

**Theorem.** Uniformly for integer 1<=r<=k/8, k<=n/2, and 0<delta<=1/4, with H=ln(1/delta), A=k H/r^2 and log_+ x=max(0,ln x),
    
    C_p(n,k,r,delta) = Theta_p(n min{ A, 1+log_+ A+H/r }).

A complementary near-endpoint convention or r=0 is not part of this theorem. The same lower bound holds with persistent independent pair errors (simulate those by memoizing the first answer from the more powerful resampling oracle); the new upper bound uses resampling and is not asserted for persistent errors. Constants may depend on p. We measure comparisons, not machine time.

The strongest directly matching source found is Huang, Liu and Rutschmann (HLR), JCSS 155 (February 2026), article 103699, DOI 10.1016/j.jcss.2025.103699, https://www.sciencedirect.com/science/article/pii/S0022000025000819 . Their rank window is (k-n epsilon,k+n epsilon]. Theorem 2 gives expected O((k/n) epsilon^{-2} log(1/Q)); Theorem 6 gives the corresponding lower capped at n; Section 7, Theorem 7 explicitly leaves the dense-regime gap between O(n log(k/Q)) and Omega(max{n,epsilon^{-1} log(k/Q)}) when (k/n)epsilon^{-2}log(1/Q)=omega(n). Their Theorem 1 (citing the earlier exact-selection theorem) supplies O(n log(k/Q)) exact selection. We use these established bounds, not claim them as new. Using epsilon=r/n for a sufficient upper window and epsilon=(r+1)/n for a necessary lower window changes the parameters only by constant factors and keeps n epsilon<k in our range. For approximate minimum we use Leucci and Liu, Algorithmica 84 (2022), DOI 10.1007/s00453-021-00880-1, https://link.springer.com/article/10.1007/s00453-021-00880-1, expected O(n log(1/Q)/d) for returning one of the first d elements.

The new theorem fills the ENTIRE strict-interior dense window, not merely a special tolerance. In particular with k=n^{Theta(1)}, r=Theta(log n), delta=1/n, it is Theta_p(n log n); even independent resampling cannot give linear expected comparisons, answering the question raised in the December 2026 Information and Computation article 105509, DOI 10.1016/j.ic.2026.105509, Future Directions, https://www.sciencedirect.com/science/article/pii/S0890540126001069 . Its actual new algorithm concerns persistent approximate MINIMUM; we are not replacing that result. Hexagon 2612.09453v1 (December 22, 2026), https://hexagonmath.org/pdf/2612.09453v1, gives sharp noisy EXACT multiselection; it does not address approximate rank windows. Searches through Dec30 for noisy approximate kth/median, dense gap, logarithmic rank tolerance, Quickselect, lower bound and current arXiv/GitHub/2025–26 found no equal-scope frontier. Novel components here are a rank-local debiased approximate partition recursion and an adaptive-transcript posterior independence lower bound. No claim about adversarial noise or persistent computational upper bounds.

## 2. A majority-bank uniform prefix lemma

Consider M independent Bernoulli labels with true (noise-free) bits arbitrary. Each is flipped with the same probability eta<=.01. For ordered prefixes, let Z_j be the observed sum and z_j=E Z_j. All centered increments have absolute value <=1 and variance <=eta. For any a>=1, h>=1, there exists an odd majority repetition count

    O_p(1+log_+(M h/a^2)+h/a)                                      (2)

such that Pr(max_{j<=M}|Z_j-z_j|>a)<=2 exp(-h). The same event controls complementary labels. To prove this, if a>=8h, choose eta<=min(.01,a^2/(16 M h)). The exponential supermartingale maximal Bernstein inequality gives 2 exp(-a^2/[2(M eta+a/3)])<=2 exp(-h). If a<8h, require M eta<= (a/(4e)) exp(-4h/a) and eta<=.01. The absolute centered prefix error never exceeds the total number E of flips plus M eta. The binomial Chernoff bound Pr(E>=a/2)<=(2e M eta/a)^(a/2)<=exp(-2h) gives the result. For feasibility, odd majority has eta<=exp(-c_p d) after d independent calls by Hoeffding; taking logarithms of the requested thresholds gives (2) (in the second case log(M/a)<=log_+(M h/a^2)+log 8). The actual eta is the known binomial majority error, not merely its upper bound. Multiple requests can be met by using the largest required odd repetition count. The order used to state a prefix guarantee can be the unknown true order; the algorithm does not have to know it.

## 3. Upper bound: debiased approximate partitioning

We prove a new expected query upper O_p(n[1+log_+ A+H/r]). The HLR upper then supplies the minimum with nA.

Maintain a physically retained subset of m elements, a real target x in [1,m], and a positive tolerance s. Initially (m,x,s)=(n,k,r). The invariant on good events is that every answer within s of rank x in this subset is acceptable in the original problem; one step proves precisely that implication for its next state. No rank sorting or actual true-order prefix access occurs. Stage i uses s_i=(.85)^i r, delta_i=delta/(16(i+1)^2) (i starts at 0). Pick J_i=ceil(30 log(1/delta_i)), h_i=ln(16 J_i/delta_i). At most J_i independent fresh attempts are allowed; if exhausted return an arbitrary element (counted as failure).

**Stopping.** If s<=1000 or m<=1000, exact selection at the nearest in-range integer to x, reflected if needed, succeeds within s with failure delta_i. Here s>=1: either r>=1 initially, or any recursion came from s>1000. Use HLR Theorem 1 at expected O_p(m(log(min(m,k+1))+h_i)) queries, since on EVERY path x<=k, established below. If instead s>=m/100 (and s,m>1000), use HLR Theorem 2 at tolerance floor(s/4) after integer rounding and reflection (choose nearest rank <=floor(m/2) in the appropriate orientation, adding at most 1 to the center distance). If this tolerance is at least the smaller target rank, use the approximate-minimum result at that tolerance; if s>=m just return any element. Both give a sufficient answer and expected O_p(h_i) queries since m/s<=100. These are terminal calls only.

**Nonterminal stages.** We have s>1000, s<m/100. Draw a uniformly random pivot. Let t denote its unknown true rank among m. Label each other element 'low' when its noisy majority comparison says it is below the pivot, and let Z count low labels. Write

    t_hat=1+(Z-eta(m-1))/(1-2eta).                                (3)

This is the unbiased rank estimate conditional on pivot. The following two cases specify how accurately the same bank must be sampled.

* Tail case x+s<=m/4: request from (2) coarse deviation a_c=m/1000 for all m-1 labels (in true rank order omitting pivot); also fine deviation a=s/1000 for the first M=min(m-1,ceil(x+s)) labels in that order. On every attempt accept only if .39m<=t_hat<=.61m and the low-labelled subset is nonempty and of size <=.67m. If accepted, always retain low, and put x'_0=(1-eta)x.
* Central case x+s>m/4: request fine deviation a=s/1000 for all m-1 labels. If |t_hat-x|<=.98s, immediately return the pivot. Otherwise accept only if .39m<=t_hat<=.61m and the retained subset specified next is nonempty and of size <=.67m. If t_hat>x retain low and put x'_0=(1-eta)x. If t_hat<x retain high and put x'_0=eta(t_hat-1)+(1-eta)(x-t_hat).

In both retention cases, clip x'_0 to [1,m'] to obtain x', where m' is the actual retained size, and take s'=.85s. Attempt rejection makes no change to the state and uses a fresh uniformly sampled pivot and fresh independent oracle calls. The majority count depend only on m,x,s,h_i and the known p; it can be chosen for both requested deviation bounds in advance. If all allowed attempts reject report failure. On a returned pivot no subset update is needed.

**Physical correctness on the good deviation event.** In the central case (3) and fine total deviation give |t_hat-t|<=a/(1-2eta)<2a. A returned pivot is within .982s<s of x. Otherwise t lies strictly outside [x-.978s,x+.978s] on the estimated side. In the tail case the coarse event and acceptance give t> .39m-.002m > x+s, as well as coarse total control. Thus the relevant central interval [x-.95s,x+.95s] is on the kept true side in both cases (intersect it with [1,m] where necessary).

For any integer original current rank u, let C(u) count retained physical elements of current rank at most u. Before conditioning on the label outcomes its conditional-on-pivot expectation g(u) on the kept side equals

    low,  u<t:  g(u)=(1-eta)u;
    high, u>=t: g(u)=eta(t-1)+(1-eta)(u-t).                       (4)

Extend the appropriate expression affinely to real x. In the tail case all required u are within the requested fine prefix, because u<=x+.95s<=x+s<t. In the central case the whole bank is controlled. In either case |C(u)-g(u)|<=a at the needed u. The high-case formula evaluated at t_hat rather than t changes by at most 2a; low-case has no change. At x, g(x) lies between zero and the expected retained total. The actual retained count differs from this expectation by <=a in the central case, hence clipping gives |x'-g(x)|<=5a+1 (distance of x'_0 to [1,m'] at most 3a+1). For the tail case finer argument: floor(x) is a controlled prefix, and g(x)<=C(floor(x))+a+1<=m'+a+1; g(x)>0. Thus clipping moves g(x) by at most a+1, in particular the same 5a+1 bound holds without a fine total estimate.

If a retained element has prior rank ell<x-s, then u=floor(x-.95s) is at least ell and lies on kept side. Its retained rank j<=C(u)<=g(x)-.95(1-eta)s+a. If ell>x+s, take u=floor(x+.95s)<ell, also on kept side; j>=C(u)+1>=g(x)+(1-eta)(.95s-1)-a+1. If either integer boundary is outside the physical range then the corresponding bad ell cannot exist. The formulas also cover u=t for the high side, as the pivot itself is not retained. Thus using eta<=.01, a=s/1000, and s>1000, in both cases |j-x'|>.85s. This proves that ALL retained answers within s' of x' satisfy the previous tolerance; no independence or concentration about a future recursive output is needed. It also makes clipping and noninteger centers harmless.

**Progress and confidence.** On EVERY accepted retention (including a rare bad event) m'<=.67m, x' in [1,m'], and x'<=x: in the high case x'_0=(1-eta)x-(1-2eta)t_hat-eta<=x by the actual positive acceptance threshold, and the low case is immediate; clipping to a nonempty interval cannot increase above x>=1. Therefore no later parameter blowup even on bad paths.

Conditional on any previous history, the random pivot has true rank in [.42m,.58m] with probability >=.15 (m>1000). On such a pivot and the requested good events, (3) differs from t by at most .002m, so passes the central estimate guard. Every retained side has expected size <=.59m and >=.4m; deviations <=m/1000 ensure nonempty and size <=.67m. Thus this attempt either returns or retains, with conditional probability >=.1 even after earlier bad histories. The probability of cap failure is <=(.9)^J_i<=delta_i/4. The union of the (at most two) requested deviation failures per attempt is <=4 exp(-h_i)=delta_i/(4J_i). Hence the probability of any stage error on any adaptive reached path, including a terminal subroutine, summed over i, is <=sum_i delta_i<delta. The number of attempts actually made conditional on reaching any stage has expected value <=10, even on bad incoming states.

**Work accounting.** In the tail case the fine prefix length is <=ceil(x+s)<=k+r+1=O(k); coarse prefix cost obeys (2) with a_c=m/1000. In the central case m<4(x+s)<=4(k+r)=O(k). Consequently using (2) at every reached nonterminal stage costs in expectation

    O_p( m_i[1+log_+(k h_i/s_i^2)+h_i/s_i] + h_i ).              (5)

Here the coarse full-prefix log term was bounded using m log_+(h_i/m)<=h_i; constant rescalings are absorbed. This upper holds for the actual m_i, not just good paths. The physical guards give m_i<=.67^i n and x_i<=k always. Since s_i=.85^i r and h_i=O(H+log(i+2)), the logarithm in (5) is <=log_+ A+O(i+log(i+2)+1). Summing those terms geometrically gives O_p(n(1+log_+ A)). The h_i/s_i term sums to O_p(nH/r) by .67/.85<1. The additive h_i terms also sum to O(nH/r): by the ratio m_i/s_i<=(n/r)(.67/.85)^i, all paths terminate within O(1+log(n/r)) stages, and (1+log z)(1+log(2+log z))=O(z) for z=n/r>=1.

For terminal exact-selection when s_i<=1000, its m_i(log(k+1)+h_i) cost has the same bound as (5), using s_i<=1000, h_i>=1 and constants. When m_i<=1000 but s_i>1000, use the trivial all-ranks answer, since s_i>=m_i (or exact selection for that constant size, costing O(h_i)); this is covered by the additive term. The large-relative-tolerance terminal bound O(h_i) is also covered. This proves the claimed upper. The summation uses the unconditional geometric size guard; there is no hidden high-confidence worst-case cost on rejected or bad branches.

## 4. Lower bound: hidden bits survive all adaptive transcripts

We independently prove that, for H<=k/200 and

    B=k/max{r+1,(r+1)^2/H}                                         (6)

above a sufficiently large absolute (p-dependent) constant, every algorithm in the model needs worst-input expected Omega_p(n log B) calls. The constant may be enormous; this is an asymptotic theorem.

Create a chain of k known ordered special elements, and m=n-k test elements with independent hidden bits b_v of prior probability pi=k/(2m)<=1/2 for value 1. Put each bit-1 test element below the entire chain and each bit-0 element above it, in fixed identity order within each side. The algorithm may be told this construction, the chain identities/order and the prior. Let L=sum b_v. On the event L in [k/4,3k/4], all ranks in [k-r,k+r] lie inside the chain (k>=8, r<=k/8). A chain element of chain-index j has rank L+j. Hence a successful selection on this event yields an estimator of L to additive r by using k-j; on other outputs take any fixed integer estimate. The event's complement has prior probability <=2 exp(-k/24) by the binomial Chernoff bounds. In the regime of (6) (enlarge the cutoff B if necessary), H<=k/200 makes this <=delta/8.

Condition on all external algorithm coins and one finite terminating transcript tau (queried pairs and answers). Query choices and stopping are determined by past transcript and coins. The posterior likelihood is exactly the product of the independent noisy answer likelihoods; no extra adaptive stopping factor is needed. Write T for the number of calls in this transcript, d=1+floor(4T/m), and R=(1-p)/p>1. At least m/2 test objects have incidence <=d (counting all queries and multiplicity, at most 2T incidences). In the graph on those low-incidence vertices put an edge if a query compared that pair at least once. Greedy independent set I of deterministic transcript-defined size >=m/(2(d+1)) exists, since maximum degree<=d. Reveal to an estimator the true bits outside I (a hypothetical additional genie, not part of the oracle). Even conditional on the resulting outside bits, each transcript factor involves at most one unrevealed bit. Thus the posterior on I is a PRODUCT of independent Bernoulli variables. Their probabilities q_v obey

    pi R^{-d} <= q_v <= 1-pi R^{-d}.                               (7)

Indeed each ratio of answer likelihoods between bit 1 and bit 0 is in [R^{-1},R], and at most d such factors affect v. Multiply with the prior odds pi/(1-pi). Both q_v and 1-q_v are at least pi R^{-d}, using pi<=1/2. This does not assume nonadaptivity, fixed-degree queries, or a posterior independent set chosen from the hidden truth.

Put rho=2pi R^{-d}. Each q_v in (7) can be produced by an independent mixture: activate with probability rho and use a fair coin, otherwise use Bernoulli((q_v-rho/2)/(1-rho)); if rho=1 use a fair coin directly. Reveal activation flags and all unactivated bits to a second genie. The residual count F of fair bits is Binomial(|I|,rho) with mean

    mu=|I|rho >= k R^{-d}/[2(d+1)].                                (8)

Their sum conditional on this extra information is a translate of Binomial(F,1/2), regardless of the possibly adaptive estimator. Revealing this information can only help.

Two elementary bounds will be useful. First, for the original independent posterior sum with variance V>=mu/4, maximum atom <=C/sqrt(V): the characteristic function has modulus <=exp(-2 V sin^2(t/2)), and Fourier inversion on [-pi,pi] with sin(|t|/2)>=|t|/pi proves this. An interval of at most 2r+1 integer points therefore has mass <=C'(r+1)/sqrt(mu). Second, for F>=max(64,16(r+2)), EVERY interval of 2r+1 consecutive integers misses binomial mass at least

    c0 exp(-C0 (r+1)^2/F).                                         (9)

For completeness, write b=floor(sqrt F), c=floor(F/2). Chebyshev and unimodality give central atom >=1/(4 sqrt F). For any integer |j|<=F/4, the ratio of the atom at c+j to the central atom is >=exp(-C (|j|+1)^2/F): multiply successive adjacent binomial coefficient ratios; each denominator/numerator ratio has log <=C(l+1)/F at distance l<=F/4. For j=r+2,...,r+1+b, these distances are <=F/4 by the conditions. At least one of c+j,c-j is outside any interval of width 2r; sum the b distinct missed lower bounds, use b>=sqrt F/2 and (r+2+b)^2=O((r+1)^2+F), proving (9). All constants are absolute. This uses actual binomial tails, not merely low Shannon information.

Let M=max{r+1,(r+1)^2/H}. Fix T0=c_p m log B with c_p sufficiently small, say 1/(16 log R). For every transcript T<=T0, d<=1+4c_p log B, so R^d<=R B^{1/4}. Equation (8) gives mu>=c'_p M B^{3/4}/(1+log B). Therefore for any fixed sufficiently large L0 we can ensure mu>=L0 M for all short transcripts by setting the fixed cutoff on B sufficiently large.

We claim even after the first genie every interval estimate then fails with posterior probability >=3 delta. For delta in a fixed range [delta_*,1/4], the first atom bound gives success <=C' sqrt(log(1/delta_*)/L0)<=1/4 by choosing L0 large, hence failure>=3/4. For smaller delta, Pr(F>=mu/2)>=1-4/mu>=3/4 by Chebyshev. On this event take L0 large so (9) applies, giving conditional missed mass at least c0 exp(-2 C0 (r+1)^2/mu)>=c0 exp(-2 C0 H/L0). Choose L0>=8C0; the unconditional failure is >=(3/4)c0 delta^{1/4}>=3 delta for all delta<=delta_* if delta_*>0 is fixed sufficiently small first. These choices do not depend on n,k,r,delta. The conclusion applies even if the estimate depends on all genie information, hence also to the actual output.

Average the transcript-conditioned bound including external random coins. For the actual rank-selection algorithm, the unconditional failure under this prior is at least 3 delta Pr(T<=T0)-delta/8, subtracting the event that the desired ranks leave the chain. Pointwise correctness bounds this by delta. Thus Pr(T>T0)>=5/8; worst-input expected cost is at least prior expected cost >=(5/8)T0=Omega_p(n log B). Algorithms with infinite expected cost already satisfy the inequality; arbitrary random coins can be integrated, and for finite expected cost transcripts terminate almost surely.

## 5. Combining and exact scope

The published HLR Theorems 6 and 7 give respectively Omega(n min{1,A}) and, in the dense regime A=omega(1), Omega(n max{1,H/r}). In that dense regime:
* If H<=k/200, from (6) we have A within constant factors of B when H<=r+1; otherwise log_+ A<=O(1)+log_+ B+log_+(H/(r+1)). The final term is <=H/r. If B below the fixed cutoff its logarithm is just a constant. Thus the new adaptive lower plus known lower yields Omega_p(n[1+log A+H/r]).
* If H>k/200, log_+ A<=O(1+H/r) since k/r<=200 H/r; the known Theorem 7 alone suffices.
If A is bounded, Theorem 6 supplies the claimed lower, because H/r=A r/k<=A/8 and 1+log_+ A is bounded. The combination is uniform asymptotically: any hypothetical sequence with a vanishing ratio must have A tending to infinity along a subsequence by Theorem 6, where Theorem 7 applies. The two upper algorithms in Sections 1 and 3 give the minimum of the stated expressions. All logs could be changed to another fixed base.

Consequences include: for any fixed 0<alpha<=1, log-scale tolerance and delta=n^{-1}, all k in [n^alpha,n/2] require Theta_{p,alpha}(n log n) (also lower under persistence). At fixed confidence and k=Theta(n), tolerances r=sqrt(n)/polylog(n) need Theta(n log log n), not the n log n exact-selection bound nor the n polylog^2 sublinear formula. The theorem covers arbitrary k down to the strict-interior rank regime even when k=o(n), and arbitrary confidence, with no restriction to a single exponent. It does not claim optimal constants, persistent upper, common error p unknown, or hardware measurements.

## 6. Reproduction

Run python3 -B verify.py > replay.json and compare with evidence.json; check SHA256SUMS first. The exact finite verifier exercises the physical upper-step inequalities (including real rational centers, both retained sides, tail, clipping, pivot return, rejection), adaptive transcript conditioning with multiplicities and transcript-chosen independent sets, fair-coin mixture identities, and paired binomial-tail mass/count controls. Exact controls validate finite algebraic identities and invariants; asymptotic probability inequalities are justified by the proofs above, not inferred from tests.
