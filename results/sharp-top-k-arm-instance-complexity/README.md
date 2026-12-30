# Exact order-oblivious instance complexity for top-k arm identification

**Theorem.** Consider independent stochastic arms with 1-sub-Gaussian rewards, means in \([0,1]\), and a unique top-\(k\) set, \(1\le k<n\). For any target multiset of means, there is an algorithm tailored to that multiset which is nevertheless \(\delta\)-correct on *every* admissible input, and whose unconditional expected sample count at the target is bounded by an absolute constant times
\[
  \mathcal B(I,\delta)=H(I)\{\log(1/\delta)+\operatorname{Ent}(I)\}
             +C_+(I)+C_-(I).
\]
Here the gap entropy and both cross-profile terms are defined below. For Gaussian unit-variance target arms with means in \([0,1/2]\), and all sufficiently small \(0<\delta<\delta_0\) (absolute), this expression is also a lower bound up to absolute constants on the **order-oblivious instance-wise infimum** of algorithms correct on \([0,1]\). Thus that infimum has a complete constant-factor characterization for every \(n,k\) and every such gap configuration.

The upper bound is for arbitrary independent 1-sub-Gaussian reward laws over the stated mean range. The matching lower bound is specifically for the Gaussian submodel in the stated target range. The algorithm is allowed to be selected separately for each *target profile* but receives no label assignment and must be correct on every actual input, including a different profile. This is **not** a single algorithm attaining the displayed bound without any prior profile information. In particular it does not claim the uniform-algorithm version of a generalized gap-entropy conjecture. This is a sample-complexity theorem for an abstract statistical problem, not an actual model-inference, GPU, clinical, financial, or wall-time benchmark.

## 1. Definitions and direct prior art

Let \(\mu_{[1]}\ge\cdots\ge\mu_{[n]}\) be the ordered means, and let \(g=\mu_{[k]}-\mu_{[k+1]}>0\). For a true top arm \(i\) define \(\Delta_i=\mu_i-\mu_{[k+1]}\); for a true bottom arm define \(\Delta_i=\mu_{[k]}-\mu_i\). All gaps are in \((0,1]\). For integer \(r\ge0\), use \(q_r=2^{-r}\) and groups \(\Delta_i\in(q_r/2,q_r]\), indexed together or separately on the two signs. Write \(n_r^+,n_r^-\) for the corresponding top and bottom group sizes, \(n_r=n_r^++n_r^-\), and \(N_r^\pm=\sum_{s\ge r}n_s^\pm\). Define
\[
 H=\sum_i\Delta_i^{-2},\qquad H_r=\sum_{i:\Delta_i\in(q_r/2,q_r]}\Delta_i^{-2},
 \qquad \operatorname{Ent}(I)=\sum_{r:H_r>0}\frac{H_r}{H}\log\frac{H}{H_r},
\]
\[
 C_+=\sum_r n_r^+\max_{0\le j\le r}4^j\log(1+N_j^-),\qquad
 C_-=\sum_r n_r^-\max_{0\le j\le r}4^j\log(1+N_j^+).
\]
Here and throughout the complexity expression uses natural logarithms. Replacing the logs of the opposite counts by \(\log(1+N_j^\mp)\) rather than \(\log N_j^\mp\) (with zero-count term interpreted as zero) changes the total complexity by at most \(O(H)\).

Chen, Li and Qiao, [Nearly Instance Optimal Sample Complexity Bounds for Top-k Arm Selection](https://proceedings.mlr.press/v54/chen17a.html), AISTATS 2017, Theorems 1.1–1.3, proved the Gaussian order-oblivious lower bound \(H\log(1/\delta)+C_++C_-\) in the target range \([0,1/2]\) and a universal algorithm with a scale-by-scale \(\log\log(1/\Delta_i)\) overhead and cross-profile **sums** rather than maxima (a further \(\log\log n\) loss in their comparison). We use their lower theorem as a black box. The paper's central open issue is a complete instance-wise characterization.

In September 2026, two independent primary manuscripts resolved the \(k=1\) gap-entropy problem in the specified unit-variance Gaussian model: [Yao–Zhao–Zhou, arXiv:2609.13703](https://arxiv.org/abs/2609.13703) (with [formal proof repository](https://github.com/zhouxiangxin1998/GapEntropy)) and [Aronow–Kallus–Lopatto, arXiv:2609.10529](https://arxiv.org/abs/2609.10529). Their results give the exact order-oblivious best-one infimum \(H(\log(1/\delta)+\operatorname{Ent})\) and a separate uniform-algorithm theorem with an additive two-arm term. We invoke only their stated best-one instance-wise lower and matching tailored-instance upper as black boxes, not their proof mechanisms. Simchowitz–Jamieson–Recht, [The Simulator](https://arxiv.org/abs/1702.05186), provide distinct top-k lower bounds and practical near-optimal algorithms. [Fixed-budget universal best-arm identification](https://github.com/andotheror/universal-best-arm-identification) concerns a different error-exponent objective. The current direct arXiv/GitHub/2025–26 search after derivation found no equal-scope top-k characterization.

The new upper below is a target-profile-specific, universally valid procedure. It uses deterministic two-sided dyadic sample clocks, a smoothed confidence distribution, and independent validation; it does not use a previous best-one algorithm for its upper bound. The lower combines the old cross-profile lower with a careful transfer of the published best-one entropy bound.

## 2. A tailored candidate generator with sharp cross-profile maxima

In this section fix the target multiset, but not its arm-label permutation. Its known trial threshold is \(a=(\mu_{[k]}+\mu_{[k+1]})/2\). Define the threshold gaps \(d_i=|\mu_i-a|=\Delta_i-g/2\), so \(\Delta_i/2\le d_i\le\Delta_i\). Initially all group counts, tail counts and integer-weighted complexities in this section refer to \(d_i\), not to \(\Delta_i\).

Let \(\mathcal R\) be the finite set of occupied gap scales, using \(d_i\in(q_j/2,q_j]\). Denote its signed group counts by \(m_j^\pm\), total counts by \(m_j\), and signed tail counts by \(M_j^\pm=\sum_{s\ge j}m_s^\pm\). Define the integer weight \(W_j=4^j m_j\) and \(W=\sum_j W_j\). Smooth the gap weights **towards earlier scales**:
\[
 U_r=\sum_{j\ge r}4^{r-j}W_j=4^r\sum_{j\ge r}m_j,\quad
 Z=\sum_{r\in\mathcal R}U_r,\quad
 \eta_r=\eta U_r/Z,\qquad 0<\eta\le1/128.
\]
We have \(W\le Z\le(4/3)W\) by a geometric series. All \(\eta_r\) are positive and sum to \(\eta\).

For direction \(s\in\{+,-\}\) and \(r\in\mathcal R\), define deterministic cumulative sample requirements
\[
 B_r^s=256\max_{\substack{j\in\mathcal R\\j\le r}}
             4^j\left\lceil\log_2\frac{1+M_j^{-s}}{\eta_j}\right\rceil .
 \tag{1}
\]
They are nondecreasing in \(r\). The dual clocks share **one cumulative sample stream per arm**. At every dyadic cumulative count \(t=1,2,4,\ldots\), for each sign \(s\), if any occupied scale has \(B_r^s\le t\), let \(r_s(t)\) be the largest such scale. Declare sign \(+\) if \(\widehat\mu(t)\ge a+q_{r_+(t)}/4\); declare sign \(-\) if \(\widehat\mu(t)\le a-q_{r_-(t)}/4\). If its clock is not yet available, that direction does not test. These two declarations cannot both be true at the same sample count. Stop that arm on the first declaration. The candidate generator labels all arms independently in this way and reports the declared top set if its size is \(k\); otherwise it reports failure. It may also be stopped by a global sample cap in Section 3.

No unknown target label, gap of a particular observed arm, or actual input information enters (1). The schedules depend only on the chosen target multiset; their sign tests depend on observed sample means. We do **not** claim universal correctness for this generator before independent validation.

### 2.1 Target classification error

For a target negative arm in group \(j\), a false positive at a dyadic count with direction-positive scale \(r\) has probability at most
\[
 \exp[-t(d_i+q_r/4)^2/2].
 \tag{2}
\]
All tests discussed here may be analyzed on a complete independent sample stream even when the algorithm stops before some of them.

For \(x\ge\log 2\), \(\sum_{\ell\ge0}\exp(-2^\ell x)\le2e^{-x}\); this follows by bounding \(2^\ell\ge\ell+1\) and summing a geometric series.

* At a fixed occupied test scale \(r<j\), use the \(q_r/4\) term in (2). Every tested dyadic count is at least \(B_r^+\), so the exponent at its first possible count is at least \(B_r^+/(32\cdot4^r)\ge\log((1+M_r^-)/\eta_r)\). All repeated counts at that scale form a subset of a doubling series. Their total error probability for one arm is at most \(2\eta_r/(1+M_r^-)\). Summing over the at most \(M_r^-\) true negative arms with \(j>r\), and then all \(r\), gives at most \(2\eta\).
* At any positive test scale \(r\ge j\), use \(d_i>q_j/2\). Every such count is at least \(B_j^+\). Summing directly over **all** dyadic counts from the first such possible count, regardless of scale, gives probability at most \(2\eta_j/(1+M_j^-)\), because the exponent begins at \(B_j^+/(8\cdot4^j)\). Summing over the \(m_j^-\le M_j^-\) negatives in group \(j\) and then all \(j\) gives at most \(2\eta\).

The analogous argument for positive arms falsely declared negative contributes another \(4\eta\). Therefore the generator labels all arms correctly with probability at least \(1-8\eta\). Notice the two different unions: close opponents are charged to the **test scale**, whereas far opponents are charged to their **own gap scale**, only once over the entire later dyadic clock. This is why a maximum of sample requirements suffices, not their sum. No error argument conditions on adaptively surviving arms or reuses a conditional confidence bound.

### 2.2 Target sample expectation

If a target positive arm has gap group \(j\), let \(t_0\) be the first dyadic integer at least \(B_j^+\), so \(t_0\le2 B_j^+\). For every tested dyadic count \(t=t_0\,2^\ell\), \(r_+(t)\ge j\); the positive test threshold is at most \(a+q_j/4<a+d_i/2\). Failure to have stopped by that count implies, in particular, failure of this correct-direction test, and has probability at most \(\exp[-tq_j^2/32]\). Thus the expected number of arm samples is bounded by
\[
 t_0+\sum_{\ell\ge0} t_0\,2^\ell
          \exp[-t_0\,2^\ell q_j^2/32]\le 8B_j^+.
\]
For the last inequality, \(t_0q_j^2/32\ge8\), and the elementary inequality \(2^\ell e^{-8\cdot2^\ell}\le2^{-\ell-1}\) follows, for instance, from \(8\cdot2^\ell\ge(2\ell+1)\log 2\). The same bound \(8B_j^-\) holds for a target negative. This is an unconditional expectation: a false opposite declaration can only stop the arm earlier. Consequently
\[
 \mathbb E T_{\rm gen}\le K(\eta):=8\sum_{j\in\mathcal R}
                      (m_j^+B_j^++m_j^-B_j^-).
 \tag{3}
\]
Computational work is not the objective of this pure exploration model; the clocks themselves use only integer budget comparisons and sample mean comparisons.

The same expected cost bound holds if the algorithm uses only the correct-direction clock separately on each target arm, with no opposite test.

### 2.3 Bounding (3): smoothed entropy and cross maxima

For \(r\le j\) occupied,
\[
 \eta_r\ge (3\eta/4)(W_j/W)\,4^{r-j}.
\]
It follows that
\[
 4^r\log(1/\eta_r)
 \le4^j\left[\log(4/(3\eta))+\log(W/W_j)
       +(j-r)4^{-(j-r)}\log4\right]
 \le4^j\left[\log(4/(3\eta))+\log(W/W_j)+1\right].
\]
The ceilings and base-two logs in (1) cost only absolute constants times these expressions. Thus \(K(\eta)\) is at most a constant times
\[
 W\log(1/\eta)+\sum_j W_j\log(W/W_j)
   +\sum_j m_j^+\max_{r\le j}4^r\log(1+M_r^-)
   +\sum_j m_j^-\max_{r\le j}4^r\log(1+M_r^+).
 \tag{4}
\]

Here is the comparison to the declared complexity in Section 1. For a gap in \((q_r/2,q_r]\), its inverse square lies in \([4^r,4^{r+1})\). Replacing all the inverse-square masses by the integer group weights changes total weight and the unnormalized entropy by at most an absolute multiplicative constant plus \(O(H)\): for positive masses with bounded pointwise ratio, compare each \(w\log(W/w)\) to the corresponding \(w'\log(W'/w')\), using \(\log(W'/w')\le\log(W/w)+O(1)\). Also replacing \(\Delta_i\) by \(d_i\in[\Delta_i/2,\Delta_i]\) shifts each dyadic group index by at most one. Split each old group into its two possible destination pieces; by the entropy chain rule this contributes at most \(H\log2\), and weighting those pieces by the new dyadic masses changes each by factors between one and four. Merging destination pieces only decreases entropy. This proves that the entropy main term in (4) is \(O(H\operatorname{Ent}(I)+H)\).

For the cross maxima, a \(d\)-group index \(r\) is either the corresponding \(\Delta\)-group index or one larger. Thus \(M_r^\pm\le N_{\max(r-1,0)}^\pm\). For an arm in \(d\)-group \(j\), every index \(r\le j\) maps to \(\max(r-1,0)\) at most that arm's \(\Delta\)-group index, and \(4^r\le4\cdot4^{\max(r-1,0)}\). Multiplying by the number of arms gives cross terms in (4) bounded by \(4(C_++C_-)\). Consequently \(K(\eta)\le C_0 \mathcal B(I,\eta)\) for an absolute \(C_0\).

## 3. Independent validation makes this universally correct

Fix an arbitrary actual admissible input of \(n\) arms and a proposed \(k\)-set \(S\) from some generator. Condition on the proposed set and its entire preceding history. Using **fresh independent streams**, test each claimed sign (only its claimed-direction clock from (1), with a new confidence parameter \(\eta'\)) relative to the trial threshold \(a\). Accept the set only if every claimed sign is certified; a global cap can abort validation.

If \(S\) is not the true top-\(k\) set, there is a claimed sign which is false or has mean exactly \(a\): take a true larger arm outside \(S\) and a true smaller arm inside \(S\). They cannot respectively be strictly below and strictly above \(a\). Choose one violated sign as a deterministic witness depending only on the actual means and the proposed set. For that arm the wrong-direction deviation is at least \(q_r/4\) at any tested scale \(r\), including at equality. For arbitrary actual means, summing over the doubling sequence of counts at each fixed \(r\), exactly as above, bounds its chance of ever certifying by
\[
 \sum_{r\in\mathcal R}2\eta'_r/(1+M_r^{\rm opposite})\le2\eta'.
\]
The constants and counts in this formula are the preselected **target** quantities, not estimates of actual opposing-arm populations. This upper bound requires no correct prior profile. If every claimed sign is certified then this specific witness is certified; hence conditional probability of accepting an incorrect proposed set is at most \(2\eta'\). No union over the \(n\) claims is needed. This is a verification of a fixed candidate using independent data, not conditioning the generator's confidence statements on its proposed labels.

On the target, if the proposed set is correct, the one-sided expected-cost bound of Section 2.2 gives validation cost at most \(K(\eta')\). It finishes all signs almost surely in that case, since each nonzero target gap has a clock with eventual success probability tending to one.

### Capped attempts and fallback

The algorithm tailored to the target uses the following attempts for integers \(i\ge0\). Use fixed generator parameter \(\eta=1/128\), cap its sample count at \(8K(\eta)\), and require exactly \(k\) positive claims. If it succeeds, validate freshly with \(\eta_i'=\delta/2^{i+5}\), capped at \(8K(\eta_i')\). If validation accepts, output the set. Otherwise begin the next attempt.

In addition, interleave a universally \(\delta/2\)-correct baseline one independent arm sample per attempt sample. This baseline does not use the target profile. For example, take fresh batches of at least \(C4^r\log(n(r+1)^2/\delta)\) samples per arm at stages \(r\), and return the empirical top-\(k\) set when its boundary gap exceeds \(2q_r\) (choose absolute \(C\) so the simultaneous confidence events \(|\widehat\mu_i-\mu_i|\le q_r\) fail with summed probability at most \(\delta/2\)). For a unique actual boundary, this baseline stops almost surely by the summable concentration bounds. If the baseline ever returns, output its answer immediately and stop. If actual arm count or \(k\) differs from those of the tailored profile, use only the baseline. Fresh streams can be implemented by the ordinary i.i.d. observations assigned to the requested arm and phase; no real data/model access is assumed.

Each attempted validation has conditional incorrect-accept probability at most \(2\eta_i'\). The sum over all attempts plus baseline error is at most
\[
 \delta/2+2\sum_{i\ge0}\delta/2^{i+5}<\delta.
\]
If there is no validated return, infinitely many nonempty capped attempts supply infinitely many baseline steps. The baseline then stops almost surely. This proves universal termination and correctness, even on target-mismatched inputs with a different threshold sign count or a mean equal to \(a\).

On the target, the generator's uncapped sign error is at most \(8\eta=1/16\); by Markov, its cap fails with probability at most \(1/8\). Conditional on a correct proposed set, the fresh correct-direction validation cap fails with probability at most \(1/8\). Thus every fresh attempt would succeed with probability greater than \(1/2\), even conditional on preceding unsuccessful attempts. An earlier baseline return can only shorten the actual execution. Equivalently, on independent target streams for all attempts, bound the probability of reaching attempt \(i\) by \(2^{-i}\) using the virtual sequence of attempts without the optional baseline stopping it. This does not require independence conditional on an earlier baseline stopping event.

The entire cost of attempt \(i\), including its baseline samples, is at most \(16[K(\eta)+K(\eta_i')]\), and \(K(\eta_i')\le C_0(\mathcal B(I,\delta)+O((i+1)H))\) by (4). Summing the geometrically weighted attempt caps proves the asserted unconditional expectation \(O(\mathcal B(I,\delta))\). In particular all bad generator, validation, rejection, and baseline trajectories are included in the cost. The baseline can have a much worse instance bound, which is immaterial because it is time-shared only for as long as attempts run.

The algorithm uses the target's **multiset of gaps and threshold**, rather than a fortunate labeling. It is well-defined and correct on *all* inputs for each fixed target multiset. Our sample upper is precisely of the type permitted by an instance-wise infimum.

## 4. Matching lower bound for Gaussian targets in the stated range

For unit-variance Gaussian targets with means in \([0,1/2]\), every rule correct for the full input class here is in particular correct for the class in Chen–Li–Qiao Theorem 1.1. Their theorem gives the lower bound \(c[H\log(1/\delta)+C_++C_-]\) for a fixed sufficiently small absolute confidence range.

We also transfer the published September 2026 best-one entropy lower, without reproducing its lower-bound proof. Fix such a Gaussian target \(I\) and any \(\delta\)-correct top-k algorithm \(A\). Let \(J_-\) be the best-one instance consisting of the kth arm and all \(n-k\) bottom arms. Its best is unique. The other \(k-1\) true top means are known dummy arms for purposes of the following reduction. A best-one algorithm for arbitrary independent unit-variance Gaussian means in \([0,1]\) simulates \(A\) on the real best-one inputs together with those independent dummies, randomly permuting all labels. A requested dummy sample is generated from its fixed known law; a requested real sample is drawn from the corresponding actual arm. Stop simulation after a fixed deterministic cap \(Q\) on the number of simulated samples. If \(A\) returns a set consisting of all dummies and precisely one real arm, return that real arm. Otherwise use a fresh, independently run best-one fallback tailored to \(J_-\), which is nevertheless uniformly correct on the best-one model. The existence of such a fallback with expected target cost at most \(C H_-(1+\operatorname{Ent}_-)\), at a fixed small \(\delta_F>0\), follows from the September best-one **instance-wise upper** (actual attainable infimum up to constants, not the uniform upper with the two-arm term).

The arbitrary simulated union may have a tie at the top-k boundary, so correctness of the reduction cannot merely assume it is admissible. If the best-one answer returned through \(A\) is wrong, the union set output by \(A\) omits its strictly larger unique best real arm in favor of a smaller real arm. Such an output is strictly suboptimal for the top-k problem even if the union boundary ties. For a finite budget \(Q\), probabilities of these measurable transcript events are continuous in the Gaussian means: consider the finite bank of at most \(Q\) independent observations from each arm, whose joint densities vary continuously in total variation with the mean vector; applying the same measurable adaptive algorithm and independent randomization preserves that continuity. Perturb tied means within \([0,1]\) to admissible unique-boundary instances while preserving the strict inequality between the two real arms. The strictly suboptimal proper-return event is still an error on all sufficiently near perturbations, so its probability in the limiting tie instance is at most \(\delta\). This handles the possibly inadmissible simulated union without requiring \(A\) to terminate or behave correctly there outside the finite cap. On an admissible union the same conclusion follows directly. Thus this finite simulation followed by the independent fallback is \(\delta+\delta_F\)-correct on the entire admissible best-one class and terminates almost surely.

On the embedded target \(J_-\) the simulated union has exactly the multiset \(I\), with a uniform label permutation, and is admissible. Every correct return of \(A\) is proper. If \(\mathbb E T_A(I)=\infty\), the lower bound is immediate. Otherwise choose \(Q\) so that \(\Pr[T_A(I)>Q]\le\rho\) for an absolute \(\rho>0\), by Markov; a nonreturn without a proper result is already included in \(A\)'s error probability or in this timeout. The fallback probability is at most \(\delta+\rho\). The expected **real** observations in simulation are at most \(\mathbb E T_A(I)\), by literal simulation on the target and truncation (dummy observations need not be charged to the best-one algorithm). Subsequent fallback uses independent fresh data, so its expected cost on \(J_-\) conditional on triggering is just its target expectation. By the published best-one lower theorem at confidence \(\delta+\delta_F\) bounded above by a fixed small constant,
\[
 c_1 H_-(1+\operatorname{Ent}_-)
 \le \mathbb E T_A(I)+(\delta+\rho)C H_-(1+\operatorname{Ent}_-).
\]
Take \(\rho\) and the upper allowed \(\delta_0\) sufficiently small constants so the last term absorbs at most half the left side. Here \(H_-\) and \(\operatorname{Ent}_-\) are the sum of inverse-square gaps and its gap entropy exactly on the bottom side of \(I\), measured from \(\mu_{[k]}\). The same argument for \(J_+\) consisting of the \(k\) top arms and the \((k+1)\)st arm, with reflected rewards \(1-X\), gives \(c_2 H_+(1+\operatorname{Ent}_+)\). Reflection maps the model \([0,1]\) to itself; no change of Gaussian variances or latent cross-instance construction is used.

The combined gap entropy obeys the elementary entropy chain rule: the entropy of the union's gap-scale distribution is at most the weighted mean of the two side entropies plus the binary entropy of the side weight \(H_+/H\), which is at most \(\log2\). (The chain rule follows by introducing the joint variable of sign and gap group and discarding the sign.) Taking the maximum of the two side lower bounds, then combining with the Chen–Li–Qiao lower by the elementary inequality \(\max(x,y)\ge(x+y)/2\), yields
\[
 \mathbb E T_A(I)\ge c_3[H\{\log(1/\delta)+\operatorname{Ent}(I)\}+C_++C_-].
\]
Taking the infimum over uniformly correct algorithms and using Sections 2–3 proves the theorem.

The statement is intentionally restricted to Gaussian target means in \([0,1/2]\) with rules correct throughout \([0,1]\), so both direct lower comparators apply literally. No lower bound is claimed on each non-Gaussian distribution with the same means. The independent generator/validator upper is general 1-sub-Gaussian and applies on the full \([0,1]\) target range. The remaining major open issue is a single profile-free top-k procedure with an equally sharp guarantee and the correct adaptation surcharge.

## 5. Exact controls and reproducibility

The next files contain deterministic exact-integer/rational controls of (1), the smoothed confidence bank, all sign/gap comparison inequalities, the dyadic clocks and their literal decisions on rational sample streams, the fixed-candidate witness logic (including equality with the trial threshold), and the mixture/sign entropy algebra in discrete log-bound form. They are controls of the mathematical certificates, not empirical estimates of small tail probabilities or a proof by simulation. The proof uses the stated sub-Gaussian tail inequality and the cited prior theorems; no protected data or actual LLM outputs are used.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 530,563 exact controls/counters; these finite checks supplement the proof. For the cited best-one gap-entropy theorem, its scale intervals [2^{-j},2^{-j+1}) and our (2^{-j-1},2^{-j}] agree after shifting the index away from endpoints. At endpoints one can refine each scale into at most two parts; the entropy chain rule changes the unnormalized entropy by at most O(H), absorbed by H log(1/δ). The upper is profile-tailored but universally correct, not a single unknown-profile instance-optimal algorithm.
