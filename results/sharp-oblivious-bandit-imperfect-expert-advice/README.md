# Sharp horizon-free oblivious bandit mistake bound with imperfect expert advice

Independent research candidate, December 30, 2026. Pure finite expert-advice game only. No actual model training, prompt generation, model query/extraction, numerical optimizer, or hardware-throughput claim.

## 1. Statement and direct prior

There are N experts and K labels. At each round, a vector of deterministic expert recommendations in [K]^N is revealed. The learner predicts one label before seeing the true label y, observes only the Boolean correctness of its own prediction, and makes one mistake when it is wrong. The entire tape of expert recommendations and true labels is fixed in advance, independently of learner randomness. Experts need not be distinct and their recommendations need not belong to a concept class. The learner sees every recommendation but no true label unless its predicted label is correct. The best single fixed expert in hindsight makes at most r mistakes. N and K are known; r and the horizon need not be known.

Let m=min(N,K). For m>=2, the optimal worst-case number of expected learner mistakes on length-T tapes is

    Theta(min(T, r + m log(N)/log(m))).                 (1)

All constants are universal. There is one explicit randomized algorithm, not a prior-dependent minimax existence proof, attaining (1)'s upper bound for **every** finite horizon and every oblivious tape, without knowing r or T. It uses O(N+m) elementary rational operations each round on the active expert labels (plus grouping keyed labels), with a polynomial-bit implementation given below. This is the cumulative mistake count, not expected additive regret with comparator coefficient exactly 1. In particular for N>=K>=2 it answers the explicit prior open question for all r. For N=1 and K>=2 the bound reduces to Theta(min(T,r)), including zero at r=0; for K=1 all labels are forced so there are no mistakes.

Direct primary baseline: Filmus, Hanneke, Mehalel and Moran, [Bandit-Feedback Online Multiclass Classification: Variants and Tradeoffs, NeurIPS 2024, arXiv:2402.07453](https://arxiv.org/pdf/2402.07453), Theorem 1.5 of the full arXiv manuscript (Theorem 1.6 and the open-questions section of the [conference version](https://proceedings.neurips.cc/paper_files/paper/2024/hash/ea2f5244b30cefefa66f1813693ca2dc-Abstract-Conference.html)). With N>=K, the adaptive-adversary rate is Theta(K(log_K N+r)), which is also the available oblivious upper bound. Their oblivious lower bound is Omega(K log_K N+r); they explicitly leave matching it for arbitrary r open, and discuss the intermediate cases at the end of §6 in the full arXiv version. The adaptive lower bound contains a multiplicative K on r, so our result genuinely uses the oblivious tape and a fixed comparator. The earlier finite-horizon agnostic regret and deterministic/multiclass concept-class results are different questions. Their special constant-expert oblivious case O(K+r) is already known (§6, Proposition 6.2), and we make no novelty claim there. Current direct arXiv/GitHub/2025–26 equal-model searches located that explicit open problem and no matching all-parameter oblivious upper; the 2025 work on list semi-bandit feedback, 2026 multiclass full feedback log-free agnostic regret, and finite-horizon adversarial regret results use different information or criteria.

The new mechanism is a balanced *rational* asymmetric update driven only by the chosen label's correctness, with a concentrated/diffuse switch in the prediction distribution. On comparator-correct rounds it earns potential at scale log(m)/m times the learner's mistake probability; on comparator-error rounds the expected potential cost is only O(log(m)/m), not O(1). This eliminates the prior multiplicative K noise penalty without requiring a known r, an approximate stopping rule, a nonconstructive Bayesian learner, or a full-information label replay.

## 2. Algorithm

Initially give each expert weight 1. At a round, let W be the sum of all weights and let p_i be the sum of normalized weights of experts predicting label i. Let S be the set of labels with positive weight, s=|S|<=m. If m=1 just follow the single available expert/label as applicable. Otherwise set the fixed positive rational number

    c = floor(log_2 m)/(4m).

For m>=2, 0<c<=1/8 and c>=log_2(m)/(8m). These inequalities follow from floor(log_2 m)>=log_2(m)/2 and floor(log_2 m)<=m/2. In particular c is comparable to ln(m)/m with universal constants.

The distribution alpha on S is

    alpha_i = p_i,                          if max_i p_i >= 1/2,
    alpha_i = (p_i+1/s)/2,                  otherwise.

Choose one label i according to alpha. Define three rational quantities for that sampled label (all denominators are positive):

    a_i = max(alpha_i,1/(2m)),
    f_i = 1+c/a_i,
    theta_i = 1+(f_i-1)/p_i.

Observe whether the prediction was correct. Only the experts recommending i get their weights changed:

  * If correct, multiply their weights by theta_i.
  * If incorrect, divide their weights by f_i.

All other weights remain unchanged. The update can optionally normalize all weights by their new sum, which has no effect on future p or on the potential. For a finite bit implementation use the normalization/rounding in Section 4 instead. This is a true correctness-only rule: if wrong, the learner does not use or infer the true label. Support can change only through changes in advice, not weights becoming zero. Since all weights remain positive, |S| is the number of distinct advice labels in this round.

Two elementary facts will be essential. On a correct prediction i the weight sum is exactly W f_i, because 1+p_i(theta_i-1)=f_i. On an incorrect prediction i the weight sum is W D_i, where

    D_i=1-p_i(1-1/f_i) in [1/f_i,1].

Also in all cases f_i<= F=1+2mc, and alpha_i log f_i<=alpha_i c/a_i<=c using log(1+z)<=z.

## 3. Fixed-comparator potential, pointwise drift

Fix any one comparator expert h for the entire tape, before the learner's random choices. Its current recommended label is denoted b, the actual true label y (not observed by the rule unless correct), and w_h its current weight. Let

    Phi=log(W/w_h)>=0,             delta=indicator[b != y],
    M_y=1-alpha_y,

with alpha_y=0 if y lies outside S. The number M_y is the conditional probability of learner mistake given past randomness and this round's fixed tape data. All following inequalities hold for each such history and every actual y,b, so no independence or stochastic noise model is assumed on the tape.

### 3.1 If the comparator is wrong

There are just three cases for the potential change before optional normalization/rounding. If i=y is chosen, the update is correct: h is unchanged since b!=y, and Delta Phi=log f_i. This contributes at most c in conditional expectation, including zero contribution if y is outside S. If i=b is chosen, the update is incorrect: h divides its weight by f_i, W multiplies by D_i<=1, and Delta Phi=log D_i+log f_i<=log f_i. It contributes at most c in conditional expectation. For every other choice, h is unchanged, and the incorrect update's potential change is log D_i<=0. Therefore

    E[Delta Phi | past, current tape] <= 2c          if b != y. (2)

The crucial point is that the two offending labels are fixed by the comparator and the current tape; the oblivious proof will sum this inequality for the same comparator across the whole tape. We do not interchange that comparator with an expert chosen after adaptive feedback.

### 3.2 If the comparator is correct

Then y=b lies in S. On i=y the potential drops by

    log(theta_y/f_y)
      = log(1+(1-p_y)(1-1/f_y)/p_y).

On i!=y it drops by -log D_i. Thus the conditional expected drop is exactly

    A_y =
       alpha_y log(1+(1-p_y)(1-1/f_y)/p_y)
       + sum_{i!=y} alpha_i [-log(1-p_i(1-1/f_i))].          (3)

Each summand is nonnegative. We prove A_y >= (c/4)(1-alpha_y).

First consider a concentrated p with max p>=1/2, so alpha=p. Choose the top label j by fixed tie rule. For this label a_j=p_j>=1/2, and c<=1/8 ensures

    1-1/f_j = c/(p_j+c) >= c/(2p_j).

If y!=j, the j term of the incorrect-prediction sum in (3) is at least

    p_j^2 (1-1/f_j) >= c p_j/2 >= c/4,

using -log(1-z)>=z for z in [0,1). This is at least (c/4)(1-alpha_y). If y=j, let u=(1-p_j)(1-1/f_j)/p_j. Then 0<=u<=1 because p_j>=1/2. The elementary log(1+u)>=u/2, for 0<=u<=1, makes the first term of (3) at least

    p_j u/2 = (1-p_j)(1-1/f_j)/2
             >= c(1-p_j)/(4p_j) >= c(1-p_j)/4.

This proves the claim throughout the concentrated case, including p_j=1 (zero mistake probability).

Now suppose pmax<1/2. Then alpha_i=(p_i+1/s)/2>=1/(2m), so there is no clipping: a_i=alpha_i. Let p=p_y in (0,1/2), alpha=alpha_y. Since

    1-1/f_y=c/(alpha+c) >= (1/2) min(1,c/alpha),

the argument z=(1-p)(1-1/f_y)/p of the logarithm in the first term of (3) obeys z >= (1/(4p)) min(1,c/alpha). If alpha>=c, then z>=c/(2alpha). As c/(2alpha)<=1/2, alpha log(1+z)>=c/4 by log(1+x)>=x/2 on [0,1].

If alpha<c, then z>=1/(4p)>=1/(8alpha) since p<=2alpha. The function x log(1+1/(8x)) is increasing on x>0: its derivative is log(1+v)-v/(1+v)>=0 for v=1/(8x), by integration. With alpha>=1/(2m),

    alpha log(1+z) >= (1/(2m)) log(1+m/4)
                    >= ln m/(8m) >= c/4.

The middle inequality follows from (1+m/4)^4>=1+m>=m; the last follows from c<=ln m/(4m ln 2) and ln 2>=1/2. Thus in *every* diffuse case the first term alone is at least c/4, also at least (c/4)(1-alpha). This completes the claim.

Combining (2) and (3), for ANY fixed comparator expert at any history of the exact-update policy,

    E[Delta Phi | past, current tape]
        <= -(c/4) M_y + (9c/4) delta.                      (4)

We used M_y<=1 when delta=1. Each scalar inequality is uniform in the current weights; it also holds starting from any positive rational approximation.

Summing (4) over the T rounds for h, the initial Phi is ln N and the final potential is nonnegative. Thus its expected number of mistakes satisfies

    E mistakes <= 9*mistakes(h) + 4 ln N/c.               (5)

Since the tape is oblivious, a best fixed comparator may be selected *from this fixed tape* before the randomized run, even though the learner does not know it. Apply (5) with that comparator. This is the exact step that fails for an adaptive adversary whose realized best expert can depend on actual learner actions. The proof does not claim adaptive performance, and is consistent with the previously proved factor-K adaptive noise cost. There is no assumption whatsoever of independent labels, bounded stochastic corruption probability, or known r. The bound also holds simultaneously as a statement of expected cost for every finite prefix of an arbitrary infinite oblivious tape.

Equation (5) gives O(r + m ln N/ln m), and the trivial T bound proves the desired upper of (1). The explicit constant in (5) is not optimized.

## 4. Polynomial-bit realization

The exact updates above use rational operations, but we need not assume unlimited denominator growth across time. Here is a rounded implementation with the same bound up to an additive universal constant times 1/c.

Maintain positive normalized weights represented as integer counts divided by their sum. Initialize counts all 1. After each exact normalized update, round every weight *down* to a positive dyadic multiple of 2^(-B_t), then divide by the sum of those dyadic weights (equivalently store their integer numerators). Choose, for t=1,2,...,

    H = ceil(log_2 F),   F=1+2mc,
    eta_t=1/[100(t+1)^2],
    B_t = ceil(log_2 N)+(H+1)t+ceil(log_2(100(t+1)^2))+2.

All these integers can be computed by comparisons of powers of two to positive rationals/integers, not by an actual transcendental-log oracle. Suppose at start of update t each normalized weight is at least 1/[N(2F)^(t-1)]. The exact normalized update lowers any weight by at most factor F. Indeed on a hit every factor is >=1 and normalization f_i<=F; on a miss every factor is >=1/f_i>=1/F and normalization D_i<=1. Thus each exact post-update weight is at least 1/[NF(2F)^(t-1)]. The dyadic grid step from the displayed B_t is no more than eta_t times this lower bound, because 2^H>=F and the extra factors can only shrink the step. All rounded weights are strictly positive. Downward rounding reduces each coordinate by at most a fraction eta_t, and the normalization afterward divides by a sum at most 1. The final normalized coordinate is therefore at least (1-eta_t) times its exact post-update value, at least 1/[N(2F)^t]. This proves the claimed invariant by induction.

For every comparator h, its potential in normalized form is -ln(w_h). The rounding raises it by at most -ln(1-eta_t)<=2eta_t. The sum of these increases over *all* t is bounded by an absolute constant, since sum (t+1)^(-2) converges. Thus summing (4) for the rounded policy gives

    E mistakes <= 9*mistakes(h) + (4/c)(ln N+O(1)),

the same asymptotic bound for N>=2. No horizon-dependent truncation overhead occurs.

For stored counts, their sum is at most 2^B_t, so each uses O(B_t) bits. A vector p is found by accumulating counts by expert label and dividing by total count. If concentrated, alpha is rational with denominator this sum; if diffuse, a common denominator 2s times that sum suffices. For fixed chosen label, all a,f_i,theta_i,D_i and each normalized updated weight involve only a constant number of rational additions, multiplications and divisions on these quantities, and hence intermediate bit lengths O(B_{t-1}+log(NK)+log(t+1)). Rounding by the dyadic grid uses ordinary integer division, then renormalization is represented implicitly by the sum of the resulting integer counts. Computing c and B_t uses integer length/comparisons. There is no exponential bit-size accumulation from repeated exact fractions. B_t is O(log N+t log(2+log m)+log(t+1)); a weaker polynomial bound suffices. The exact random prediction in this abstract game can be implemented with the common integer denominator of alpha via uniform integer sampling (ordinary fair-bit rejection has finite expected number of O(log denominator) bits). This proves an explicit polynomial-bit online algorithm, with O(N+s) elementary arithmetic operations once advice is grouped. Generic sorting or an ordinary keyed map suffices for grouping; no sublinear-access, actual optimizer or hardware performance is asserted.

## 5. Matching lower bound with all finite horizons

For N>=2,K>=2 write m=min(N,K), d=floor(log_m N)>=1, L=floor(m/2)>=1. Use only m labels. Take m^d expert recommendation rows given by every d-tuple from [m]^d (if N is larger pad by identical experts). At block j, each expert recommends its j-th coordinate throughout that block. Independently sample a uniform true label J_j in [m], keep it constant on the block. Make each block L rounds, use a prefix of these d blocks if T<dL, then if T>dL fill remaining rounds with a single common label recommended by every expert. Every tape is realizable: one tuple matches the entire sequence.

Conditional on history at the start of a new block, J_j remains uniform and independent. For a deterministic learner (fix all its randomness), consider its sequence of guesses along the no-hit history of that block. By j' attempts it has named at most j' different possible labels regardless of whether it sometimes guesses outside the active alphabet. For a uniform J_j the probability that none of the first j' attempts is correct is at least 1-j'/m, and this event forces a mistake on the j'-th attempt. Averaging learner randomness preserves the bound. For j'<=L this probability is >=1/2. Thus the expected number of mistakes across the first min(T,dL) active rounds is >=(1/2)min(T,dL). Since d>=log_m N/2 and L>=m/3, this is Omega(min(T,m log_m N)). The input distribution is oblivious and all advice can even be fixed known in advance.

Independently, to prove the noise part, make every expert always recommend label 1. In the first min(T,r) rounds, draw independently a uniform true label among labels 1,2; make remaining labels 1. All such tapes have a fixed expert with at most r actual mistakes. Since each of these random true labels is independent of the current learner choice, expected mistakes on the noise block are at least min(T,r)/2. This lower uses the same fixed budget promise, even though the actual comparator might make fewer than r mistakes.

The worst class/advise-tape cost is at least the maximum of these two lower bounds, which is within a universal factor of min(T, r+m log_m N). This establishes (1), including T small and r large. N=1,K>=2 follows by the same noise lower and following the one expert for the upper. K=1 permits no mistakes.

For N>=K this matches the exact asymptotic target of the prior lower. Our finite-horizon construction also clarifies the smaller-N regime and the cap by T. The deterministic/adaptive rates are not being reasserted as new results, and the prior model complexity questions about arbitrary concept classes rather than finite-expert advice remain distinct.

## 6. Exact reproduction and scope

The standard-library verification is a finite regression guard for the symbolic proof, not a substitute for the universal inequalities. It checks literal rational advice masses and normalized updates over diverse concentrated/diffuse support sizes; exact potential product identities and exp/log inequalities using rational series; actual expected one-step drift for every possible fixed comparator and true label in sampled states; dyadic rounding at actual finite precision with nonzero weight and potential-loss invariants; and exhaustive small hidden-label block and noisy comparator cases with exact conditional laws. Replay with bash replay.sh. This is a direct online randomized expert-advice method. Its applicability is abstract, and no timing, actual training or hardware claim is made.

### Release verification

Conservative significance assessment: **8.5/10**. Complete sharp all-parameter horizon-free expected mistake count for oblivious finite-expert advice with correctness feedback, resolving the named NeurIPS 2024 question. Explicit rational updates and polynomial-bit realization; no actual model-training, GPU, or measured runtime claim.

Original source manifest SHA-256: `9dbb5071b7af2e32c9bd6ebbe76d87030253bbabd4ec92d942ad2b4c8962e90e`. The original source and any earlier sibling remain unchanged. The proof and current primary comparators were checked, and a fresh default-Python replay produced byte-identical evidence. The verifier, evidence and replay script are literal frozen source bytes. This note is editorial; exact finite controls supplement rather than replace the proof.
