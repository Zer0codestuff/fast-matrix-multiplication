# Sharp adaptive versus oracle multitask learning with a common marginal; failure already for every polynomial number of tasks

Independent candidate, 2026-12-30. Abstract statistical classification. No actual model, dataset, training-system, or hardware claim.

## 1. Results and direct prior

Hanneke and Xu, *When More Data Doesn't Help: Limits of Adaptation in Multitask Learning*, ICML 2026, [arXiv:2601.20774v1](https://arxiv.org/html/2601.20774v1), §2, considers multiple source laws with the same optimal hypothesis, common Bernstein parameter β, and transfer exponents to a target. Their §5 nonadaptivity for arbitrary per-task sample size n has a super-exponential number N of tasks (N≥n^{nβ/(1−β)}). Their §6.2 asks explicitly whether a polynomial threshold in N separates possible from impossible adaptation, and contrasts known near-adaptivity for polylogarithmic N with the existing exponential-task lower bounds. Their §6.1 asks for optimal adaptive rates. The prior [Hanneke–Kpotufe 2006.15785](https://arxiv.org/abs/2006.15785) and ICML26 results supply the general known oracle-rate and pooling comparators. Targeted current primary arXiv/GitHub/Zenodo/web searches (including polynomial-task adaptation and ICML26 title/citation) before and after derivation found no same-scope polynomial-task lower or the sharp joint profile below.

Fix β∈(0,1), and write κ=(1−β)/β, γ=β/(2−β)=1/(1+2κ). We prove two theorems.

**A. Complete sharp common-marginal family.** There are N≥1 source tasks, n≥1 labeled observations from each, AND n observations from the target. Exactly t∈{0,...,N} source laws designated fair equal the target; their identities are unknown. All laws have the same marginal on two points, the same optimal binary classifier, and meet the same Bernstein constant 1 and exponent β. The family is specified below. Set

$$L=n(N+1),\quad p_0=L^{-\gamma},\quad
 A=n\max(1,t^2/N),\quad r=n(t+1).$$

Uniformly over all n,N,t, the exact minimax excess risk up to β-dependent constants is

$$ R_{\rm adaptive}\asymp_\beta \min\{p_0,\sqrt{p_0/A}\},\qquad
 R_{\rm oracle}\asymp_\beta \min\{p_0,\sqrt{p_0/r}\}.\tag{1}$$

The oracle knows which t source datasets are fair. Both algorithms can know β,t,n,N, but need not know the common marginal or the biases. Lower bounds hold even with those probabilities supplied, except for the fair identities and the unknown sign. Thus the exact multiplicative price across *all* these parameters is

$$ \asymp_\beta
 \sqrt{\frac{\max(1,rp_0)}{\max(1,Ap_0)}}.$$

This is an actual minimax theorem for a precisely specified subclass, not a general all-transfer-profile characterization.

**B. General-model barrier, every polynomial N.** For every fixed β∈(0,1), all n≥1 and sufficiently large N (threshold β-dependent), there is an exact count t and a fixed multiset of transfer exponents consisting of t ones, N−t copies of 1/β, and target exponent 1, all with transfer constant 2 and Bernstein constant 1. Even with n target observations, the common marginal known, the two types of distributions known up to the shared optimal sign, t known, and all source datasets separately identified, an adaptive learner has excess risk at least a factor

$$c_\beta N^{(1-\beta)^2/(2-\beta)^2} \tag{2}$$

larger than the **general** comparison oracle upper over the entire class admitting these exponents, when the assignment of the transfer exponents to tasks is supplied. More precise exponents in the two regimes are established below. In particular every N=n^a for fixed a>0, not merely sufficiently large polynomial degree, incurs a polynomial-in-n price. Even any number of tasks exceeding every polylogarithm of n incurs a super-polylogarithmic price (relative also to log(nN)). Together with the known pooling upper when N is polylogarithmic, this locates the worst-case threshold for adaptivity **up to unspecified polylog factors**, rather than a positive polynomial threshold. We do not assert that every individual task configuration is difficult or that fixed N permits exact constant adaptation.

## 2. Physical two-point distributions

Domain {x_0,x_1}, labels ±1, two hypotheses h_σ with h_σ(x_0)=+1 and h_σ(x_1)=σ, σ∈{−1,+1}. For p∈(0,1] and u∈[0,1] define P_σ(u) by

$$P(x_1)=p,\quad P(Y=σ\mid x_1)=(1+u)/2,\quad P(Y=+1\mid x_0)=1.$$

All domains have exactly the same marginal. Excess risk of the wrong hypothesis is pu. The Bernstein condition on the hypothesis class is p≤(pu)^β for the wrong hypothesis, equivalent to u≥p^κ; the correct hypothesis has zero discrepancy and zero excess.

The common-marginal family in Theorem A has target P_σ(B), where p^κ≤B≤1, and t designated fair sources identical to that target. The remaining N−t sources may have any biases u_i∈[p^κ,1], which need not equal each other and may even exceed B. For the lower bound they all equal b=p^κ. Such sources have transfer exponent 1/β and constant 2, since their excess is at least p^{1/β}, while target excess pB≤p. Fair sources have exponent 1. All data are independent conditional on the fixed assignment and laws. This setup satisfies the exact favorable assumptions of the cited general model. The learner sees separate labeled source datasets and target data. It is not assumed to be proper: its label prediction at x_1 is an estimator of σ, and the risk gap from a wrong prediction there alone is pu for the target u=B.

## 3. Exact-count overlap second moment, not a binomial task-count approximation

Use a neutral reference experiment Q_0 in which every one of the N source datasets and target dataset has the same p, but on x_1 labels are uniform signs, i.e. u=0. This reference is only for the divergence calculation and need not satisfy the model's Bernstein condition. For one labeled observation and the likelihood ratios of P_σ(u), P_σ(v) relative to this reference,

$$E_0[L_u L_v]=1+p u v.$$

Indeed at x_0 both ratios are 1, and at x_1 the ratio is 1+σuY. For an n-sample the inner product is (1+puv)^n.

Choose a fair-index set S uniformly among all t-subsets of [N], independently of σ (uniform sign), with fair bias B and noisy bias b. For each sign the mixture experiment has a density L̄_σ with respect to the neutral joint law. Target contribution to its second moment is (1+pB²)^n. Let S' be an independent uniform t-subset. If M=|S∩S'|, the exact source contribution is

$$E\left[(1+pB^2)^{nM}
 (1+pBb)^{2n(t-M)}
 (1+pb^2)^{n(N-2t+M)}\right].\tag{3}$$

Put s=npB² and z=nNpb². Since all exponents in (3) are nonnegative, applying 1+x≤e^x gives the source bound

$$\exp\left(2t\sqrt{sz/N}+z\right) E e^{sM}.$$

There is no factor based on a worst-case rare dataset with n informative observations. The hypergeometric factorial moments give, for every j≥0,

$$ E\binom Mj=\binom tj\frac{(t)_j}{(N)_j}
       \le \binom tj (t/N)^j.$$

(The j>t terms are zero.) Therefore, by the binomial expansion,

$$E e^{sM}=E(1+(e^s-1))^M
  \le \left(1+\frac{t}{N}(e^s-1)\right)^t
  \le \exp\left(\frac{t^2}{N}(e^s-1)\right).\tag{4}$$

For 0≤s≤1, e^s−1≤2s. Including the true target observations, the complete bound is

$$1+\chi^2(\bar P_\sigma,Q_0)
 \le \exp\left(s+z+2t\sqrt{sz/N}+2t^2s/N\right).\tag{5}$$

If s,z,t²s/N≤c_*=1/1024, the exponent is at most 6c_*. In particular TV(\bar P_+,\bar P_−)≤√(e^{6c_*}−1)<1/4: use the triangle inequality and TV≤(1/2)√χ² relative to Q_0. Thus the average testing error under the equal-sign prior is at least 3/8, for every randomized estimator. Averaging over the *exact fixed-count* index assignments and two signs, some actual assignment and sign incurs at least that error. This lower holds even if the learner knows n,N,t,p,B,b,β, all allowed probability laws, and all source sample boundaries. No quantifier placing an infimum over learners inside an event conditioned on the hidden set is used.

For Theorem A choose

$$p=(c_*/L)^\gamma,\quad b=p^\kappa,\quad
 B=\min(1,\sqrt{c_*/(A p)}). \tag{6}$$

Since A≤L, Apb²≤Lp^{1+2κ}=c_*, so B≥b (and b≤1). The three conditions of (5) are all satisfied. This gives adaptive excess risk Ω(pB), precisely the first expression in (1), with constants depending on β only. This includes t=0 and t=N.

For the known-ID oracle lower, choose the same p,b but B=min(1,√(c_*/(rp))). Keep any specific index set S fixed and even inform the learner of it. The exact product second moment relative to Q_0 is

$$ (1+pB^2)^r (1+pb^2)^{n(N-t)}
 \le e^{2c_*}.$$

Two-sign testing again gives a constant error, with the second expression in (1). These lower constructions lie in the stated family's genuine probability laws; the neutral reference does not need to lie in the family.

## 4. Matching adaptive and oracle algorithms for the entire common-marginal family

For each observation let Z=Y 1_{X=x_1}. It has signed mean σpu and variance ≤p. Let S_0 be the sum over target observations, and S_all the sum over every source and target sample. Use the sign of a specified weighted sum, with arbitrary ties, as prediction at x_1; always predict +1 at x_0.

We repeatedly use Bernstein for an independent weighted sum T, with positive coefficients ≤2, variance ≤C R p, and signed mean M>0 (we can w.l.o.g. analyze σ=+1). Then

$$P(\operatorname{sign}T\ne σ)\le
 \exp[-c \min\{M^2/(R p),M\}],\tag{7}$$

for a universal c>0. The coefficient bound also bounds centered summands in absolute value by 4, so (7) is the standard Bernstein tail (absorb constants). Define

$$Q=L p^{1+2κ}=(p/p_0)^{1/\gamma}.$$

First, pooling all observations gives total variance≤Lp and mean≥Lp^{1+κ} and ≥n(t+1)p B, with mean ≤Lp. Its sign error is at most

$$\exp[-c(Q+n p(t+1)^2 B^2/(N+1))].\tag{8}$$

Indeed both lower bounds on the squared standardized mean hold, and their sum is at most twice its maximum. The corresponding expected excess ε=pB times (8) is always O_β(p_0), by dropping the second term, bounding ε≤p, and maximizing p e^{-cQ}. If t≥√N, then n(t+1)²/(N+1)≥A/2. Using ε e^{-c A ε²/p}≤C√(p/A) and then maximizing √p e^{-cQ}, (8) also bounds risk by O_β(√(p_0/A)). Hence pooling proves the adaptive upper when t≥√N. When t<√N and np_0≤1, A=n and p_0≤√(p_0/A), so its first bound suffices.

For the remaining case t<√N, np_0>1, use

$$ T=S_0+\sqrt{n/L}\,S_{\rm all}. $$

Every observation weight is at most 2. Although the two sums overlap on target observations, the actual coefficients satisfy sum of squared weights≤4n: for each observation use (a+b)^2≤2a²+2b². Thus variance≤4np. The signed mean is at least npB and at least √(np Q). By (7), the exponent dominates c npB² because npB≤np and B≤1. When p≥p_0, np≥1, so it also dominates c min(Q,√Q): the first term of (7) is at least Q and the second at least √(np Q)≥√Q. Combining the two bounds (halving c), for p≥p_0 the expected target excess is at most

$$ C\sqrt{p/n}\,\exp[-c\min(Q,\sqrt Q)]\le C_\beta\sqrt{p_0/n}.$$

For p<p_0, merely using the npB² term bounds excess by C√(p/n)≤C√(p_0/n). Because p_0>1/n in the present case, this is the desired minimum. The learner chooses its branch from n,N,t,β only, not the unknown p or B.

The oracle upper is identical with the physical S_F sum of the target and the t known fair datasets, and R=r. If rp_0≤1, use pooling (its O(p_0) bound is the desired minimum). Otherwise use

$$T_{\rm oracle}=S_F+\sqrt{r/L}\,S_{\rm all}.$$

Variance≤4rp despite overlap, mean≥rpB and ≥√(rp Q). The same exact argument yields O_β(√(p_0/r)). This proves all of (1). The rates include small n,N up to the same constants. No knowledge of the actual bias of any noisy source is used by these algorithms. The prior-known exponent labels serve only to identify the fair data in the oracle's branch.

## 5. Failure of adaptation against the general oracle benchmark

Theorem A gives the stronger oracle for the restricted common-marginal family. To settle the cited §6 polynomial threshold, we must compare separately against the minimax oracle over the GENERAL model with known transfer assignment, not unfairly compare to that smaller subclass.

In the general two-hypothesis classification problem, suppose the t fair-exponent sources have exponent 1 to the target, with constant Cρ, and all laws have Bernstein parameter Cβ,β. The known-assignment learner simply pools those t sources and the target. For a wrong hypothesis whose target excess is ε, the average excess \bar e in this group is at least ε/Cρ. The average variance of the difference of the two error indicators is at most Cβ \bar e^β, by the Bernstein condition and concavity. Independent Bernstein bounds its selection probability by exp(-c n(t+1) \bar e^{2−β}). Thus the supremum expected target excess is at most

$$ C_{\beta,C_\rho,C_\beta}[n(t+1)]^{-1/(2-\beta)}.\tag{9}$$

This is exactly the comparable general known-oracle upper, including source laws that do not share the specific marginal or coincide with target, and allowing arbitrary fixed assignment. For t=0 it is the ordinary target bound. Choosing the best known prefix can only improve it.

Now take

$$ p=(c_*/L)^\gamma,\quad b=p^\kappa,\quad
 B=\min(1,\sqrt{c_*/(np)}),\quad s=npB²=\min(np,c_*),\quad
 t=\left\lfloor \sqrt{c_*N/s}\right\rfloor. \tag{10}$$

For all sufficiently large N depending only on β, uniformly in n≥1, this defines 1≤t≤N/2 (since N s=min(nNp,N c_*)→∞ uniformly in n, using γ<1). Also t≥(1/2)√(c_*N/s). All conditions of (5) hold by construction, so adaptive risk ≥c pB. All transfer exponents are the fixed constants 1 and 1/β, with the exact t counts and the target. The difference between \bar P_+ and \bar P_− is small even including n target observations.

If np≥c_*, then s=c_* and t≈√N. Since γ=β/(2−β),

$$pB=\sqrt{c_* p/n}
   \asymp_\beta n^{-1/(2-\beta)} N^{-\beta/[2(2-\beta)]}.$$

Dividing by (9) yields a gap Ω_β(N^{(1−β)/[2(2−β)]}). If np<c_*, then B=1, s=np, t≈√(N/(np)), and the gap is

$$\Omega_\beta\left(p(nN/p)^{1/[2(2-\beta)]}\right)
   =\Omega_\beta\left((nN)^{(1-\beta)^2/(2-\beta)^2}\right).$$

The latter equality follows from p≈(nN)^−γ and
−γ+(1+γ)/(2(2−β))=(1−β)^2/(2−β)^2. Both regimes imply (2), and their values agree at the transition up to constants. Constants are independent of n,N. Because the lower bound uses a random exact assignment only to produce a worst-case deterministic member, it rules out a uniformly successful adaptive procedure, not merely an unconditioned mixture predictor.

For context, the known general-model pooling result of ICML26 Lemma 6.1 (with the earlier Hanneke–Kpotufe theorem credited there) gives adaptation up to polylog factors for N=polylog(n). In the two-hypothesis setting the positive statement follows directly: let all transfer exponents be ≥1, let \barρ_t be the mean of the t smallest exponents (including target if appropriate), and let ε be the wrong hypothesis's target excess. The mean excess across all N+1 environments is ≥(t/(N+1))(ε/Cρ)^{\barρ_t}, by transfer and convexity of a^x for 0<a≤1. Its mean variance is ≤Cβ(mean excess)^β. Bernstein on all n(N+1) samples then gives expected excess

$$ C\min_t\left[\frac{1}{nt}\left(\frac{N+1}{t}\right)^{1-\beta}\right]^{1/[(2-\beta)\bar\rho_t]},$$

capped at 1. Relative to the standard oracle prefix rate the ratio is at most (N+1)^{(1−β)/(2−β)} for exponents bounded below by 1. Thus polylogarithmic N gives at most a polylogarithmic uniform adaptation price in this standard regime; prior general finite-VC pooling has the usual VC/log factors. By (2) no super-polylogarithmic N enjoys a uniform polylogarithmic price, even with just two hypotheses, common known marginal, known exact count of fair sources, and n target observations. In particular no positive polynomial threshold for possible near-adaptation exists. The exact general joint transfer-exponent adaptive minimax curve, as opposed to the complete common-marginal family (1), is not claimed.

## 6. Reproduction

The companion finite exact fixture uses only standard-library fractions. It evaluates physical ternary one-observation likelihood products, complete finite source data mixtures with exact t-subset index assignments, the actual hypergeometric overlap moments and factorized second moment, sign-testing variation distance, and rationalized parameter-envelope guards. These controls check the literal finite identities and inequalities underlying the proof; they do not substitute for the asymptotic Bernstein and divergence analysis. See verified.json and replay.sh.