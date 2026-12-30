# Sharp all-resource-ratio minimax regret for online list classification

Independent research candidate, December 30, 2026. This is an abstract concept-class theorem with full true-label feedback, not a result about model inference, constrained decoding, bandit feedback, actual learning data, or GPU performance.

## 1. Statement

Let H be a nonempty class of maps from X to subsets of labels Y (ordinary single-valued hypotheses are included as singleton-valued maps). Define d=Ldim_k(H) by complete (k+1)-ary shattered trees: outgoing edges at each node have distinct labels, and each path is realized by a hypothesis whose set contains the edge label at that node. k and the learner's list budget L are positive integers with L>=k. On round t the instance x_t is revealed, the learner chooses at most L labels, and the actual true label y_t is revealed. Loss is the indicator that y_t is not in the chosen set. The benchmark is the best fixed h in hindsight with the analogous membership loss. An adaptive adversary may use all previous rounds, but not the learner's current sampled list to choose y_t. Regret is expected loss minus the realized best comparator's loss. The learner is improper; no computational or oracle-access bound is asserted.

For finite d, the worst-class minimax regret is, up to absolute multiplicative constants uniform in all four parameters,

    min(T, d * R(T/d,L/k)),                       (1)

for d>0, with d>=T interpreted as order T, and with value zero for d=0. For n>=1 and q>=1,

    R(n,1) = sqrt(n);
    R(n,q) = log(1+(q-1)*sqrt(n))/(q-1),           1<q<2;
    R(n,q) = 1+log(n)/log(q),                     q>=2.

The upper bound holds for every H with dimension d, even arbitrary alphabets and set-valued hypotheses. For every fixed (d,k), one single countable-alphabet class of ordinary single-valued hypotheses witnesses the lower bound for all L,T; the lower distribution uses an oblivious label sequence with distinct, even fully announced, contexts. In fact Ldim_k(H)<=d forces |h(x)|<=k, since repeating x with k+1 labels of one h shatters arbitrarily deep trees. At d=0 the union of possible labels at any x contains at most k labels, so the learner always covers it. At d>=T the trivial loss bound T suffices. We therefore prove 1<=d<=T. The characterization concerns the worst class given d, not a class-by-class rate; fixed finite label spaces can of course have zero regret once L covers the alphabet.

Prior-art gate (direct primary, rechecked December 30): Moran, Sharon, Tsubari and Yosebashvili, [List Online Classification, COLT 2023, Theorems 5–6](https://proceedings.mlr.press/v195/moran23a/moran23a.pdf), study list rank and agnostic learning over a finite alphabet. Their size-k upper bound includes logarithmic factors; their extra-resource bound is a multiplicative improvement in comparator error plus an additive square-root-times-log term, with constants dependent on the class/label space. The closing question after Theorem 6 asks about class-specific regret at the minimal list size; we do not claim to resolve that stronger class-specific question. Ashkezari and Ben-David, [Optimal Multiclass Online Regret with Arbitrary Label Spaces, arXiv:2610.32339v1](https://arxiv.org/pdf/2610.32339v1), prove the optimal equal-budget k=L=1 rate. Their one-sided weighted cover (Lemma 5.1), finite-expert minimax dual (Section 6) and fractional-cover chaining (Section 7) are explicitly credited below. The new mechanism is the list-budget-induced conditional disagreement variance tied to an actual top-L versus top-k cumulative debit, together with a localized scale and an occupancy lower bound, giving the full resource crossover. Hanneke and Shaeiri, [A Trichotomy for List Transductive Online Learning, ICML 2025](https://proceedings.mlr.press/v267/hanneke25b.html), study announced transductive instances; their setting and its sharper dimensions are not the present claim. Their later [arXiv:2612.00319](https://arxiv.org/abs/2612.00319) also discusses transductive/adversary-directed problems. Current arXiv/GitHub/2025–26 direct-title and equal-budget/extra-resource searches did not locate the joint worst-class rate (1). In particular no novelty is claimed for the k=L=1 theorem.

All logarithms are natural unless noted. Constants C may increase, always universal.

## 2. Rank-drop experts and one-sided fractional coverage

For nonempty version space V, at x let V_y be the hypotheses that include y at x. Predict at most k feasible labels of highest Ldim_k(V_y), with fixed tie rules (choose all if fewer). If a feasible y is missed, Ldim_k(V_y)<Ldim_k(V): otherwise k+1 distinct branches of the same maximal rank attach to x and increase the rank. Every rank is a finite integer. In particular at rank zero no feasible label is missed.

For each subset I of [T] of size at most d, form a dynamic expert e_I. Start V=H, always predict the above k-list, and only on a time t in I at which the expert misses update V to V_{y_t}; for empty V use a fixed fallback. Updates are after the prediction. The family E is finite and depends on T,d,H, not the realized sequence. Write C_t(e) for correctness, F_h(e)=sum 1[C_t(h)=1,C_t(e)=0] for one-sided deficit. Following updates on successive deficit times of h preserves h and reduces rank; there exists a schedule I with F_h(e_I)<=d and thus at most d more losses than h.

We now adapt the weighted cover of Ashkezari–Ben-David Lemma 5.1 to lists, spelling out the exact construction. At s in [d,T] let m=floor(s/d)>=1 and set

    Z = sum_{j=0}^d binom(T,j)m^(-j),
    nu_s(e_I) = m^(-|I|)/Z,
    gamma_s = (2e T/s)^d.

For any fixed h and actual sequence, construct a tree of update schedules. From a schedule I whose last update is i, continue using its version space. If fewer than m later deficits occur, make I a leaf. Otherwise give I exactly m children, appending each of the first m later deficit times as the next update. Each update preserves h and drops rank; depth <=d and there are no further deficits at depth d. A root-to-leaf schedule has at most m deficits per update and fewer than m after its last update if its depth is below d. Thus at every leaf F_h<=dm<=s. The leaf weights m^(-|I|) sum to 1 because every internal node divides its weight among m children; leaves are distinct expert schedules. Finally with a=dm/T<=1,

    Z <= a^(-d)(1+a/m)^T <= (eT/(dm))^d <= gamma_s.

So for every actual sequence and every h,

    nu_s{e: F_h(e)<=s} >= 1/gamma_s.             (2)

The crucial asymmetry: (2) controls missed comparator successes, not arbitrary correctness disagreements. No union bound over H will be used.

## 3. Large extra-list ratio: mix loss can be realized exactly

For q=L/k>1 define eta=log q. Exponential weights on E (uniform initial prior, update weights by exp(-eta loss)) give weighted inclusion probabilities p_y in [0,1] with sum p_y<=k over the finite union of expert lists. Set

    z_y = log(1+(q-1)p_y)/log q.

Then 0<=z_y<=1 and sum z_y<=k(q-1)/log q<=kq=L; the last inequality follows by integrating 1/t>=1/q over [1,q]. These are feasible learner inclusion marginals: concatenate intervals of lengths z_y on [0,L] in a fixed order and take all labels whose interval contains U+j for uniform U in [0,1), j=0,...,L-1. Boundaries of measure zero may be assigned consistently. No label appears twice since interval length <=1, the list has <=L labels, and inclusion probability is z_y. This also proves the full marginal polytope characterization for any finite list bank.

For every y (including labels outside the bank), the conditional learner loss equals

    1-z_y = -(1/eta) log(p_y+(1-p_y)e^(-eta)).

Thus the mix-loss telescoping bound gives regret <=d+(log |E|)/eta <=d+d log(eT/d)/log q. The bound is pathwise for marginal losses against the actual best h, hence against adaptive pre-action labels in expectation. For q>=2 this is the desired bound. When q approaches 1 we need the sharper theorem below, not this crude log(T/d)/(q-1) estimate.

## 4. Finite-bank dual game and the extra-budget variance identity

At a given history and x, let S be the finite union of all E's lists. Restrict the learner to marginals on S with coordinates in [0,1] and sum <=L, which is sufficient for our upper bound. For label law pi, denote by b_j the sum of its top j masses among S (take all if fewer). It is exactly the maximum expected correctness for budget j.

Finite-horizon backward minimax reduces the desired upper bound to the supremum, over stochastic adversarial trees, of

    E max_h W_h,      W_h=sum_t (C_t(h)-b_L(t)),    (3)

where x_t and each finitely supported distribution pi_t are predictable from past labels. Here and below a maximum over H of actual cumulative correctness exists since the numbers of successes are bounded integers. For completeness, if G(y) is the bounded continuation value, the current one-round game with action z is inf_z sup_y [G(y)-z_y], with z_y=0 outside S. This equals sup_pi [E_pi G(Y)-b_L(pi)] over finite-support pi: finite minimax proves it for any finite set of labels; compactness of the marginal polytope and the finite intersection property prove the full equality by testing any value strictly below the infimum. Recursing this equality with the supremum over x gives (3); approximate each desired sup by a finite-support tree, as there are finitely many levels. The minimizing marginal rule depends only on contexts and past labels, and can be chosen to within arbitrary total error in the original sequential game. For any actual path its marginal loss bound holds regardless of how the path was generated; conditional randomized rounding has the same expected loss against any label chosen before the current list draw. Thus the same upper bound also covers adversaries that see earlier sampled actions. These are information-theoretic finite-horizon minimax rules.

Fix one such stochastic tree. At round t choose reference A*_t of the top k labels in S_t. Put C*_t=1[Y_t in A*_t], p_*=b_k(t), p_e=pi_t(A_e), and

    B = sum_t beta_t,              beta_t=b_L(t)-b_k(t)>=0,
    G_e=sum_t(p_*-p_e)>=0,
    M_e=sum_t[(C_t(e)-C*_t)-(p_e-p_*)],
    M_*=sum_t(C*_t-p_*),
    U_h=W_h-M_*.

Then M_e and M_* are centered martingale sums, E M_*=0, and U_e=M_e-G_e-B. Let delta=q-1 in [0,1). When delta>0, for any expert list A_e let v=pi_t(A_e \ A*_t), u=pi_t(A*_t \ A_e). The L-k best extra labels can capture at least the fraction (L-k)/k=delta of v (there are at most k labels in this difference), hence beta_t>=delta*v. Moreover u-v=p_*-p_e. Therefore the conditional second moment of C_t(e)-C*_t is exactly u+v, and

    Var(C_t(e)-C*_t | past) <= (p_*-p_e)+2 beta_t/delta. (4)

It is also <=1, even for delta=0. Relation (4) is the new localization: all lists that can outperform the comparator have low centered variability unless a shared *negative* debit B is large. It avoids replacing the resource advantage by an alphabet-dependent random extra prediction.

For 0<lambda<=1/4, the scalar inequality exp(lambda X)<=1+lambda X+lambda^2 X^2 for |X|<=2 and E[X|past]=0 gives an exponential supermartingale. Thus for fixed e, a>0, with probability at least 1-e^(-a),

    M_e <= lambda G_e + 2lambda B/delta + a/lambda,     (5)

when delta>0. Unconditionally, the variance <=1 also gives M_e<=lambda T+a/lambda with the same probability. And for a fixed ordered pair e,f put D(e,f)=sum(C_t(e)-C_t(f))^2. The elementary exp(x-x^2)<=1+x for |x|<=1/4, applied to x=lambda(C_t(e)-C_t(f)), followed by the conditional centering factor, yields

    M_e-M_f <= lambda D(e,f)+a/lambda                    (6)

with probability at least 1-e^(-a). In detail the conditional expectation of exp(lambda Z-lambda^2 Z^2-lambda E[Z|past]) is <=exp(-lambda E Z)(1+lambda E Z)<=1. Iteration and Markov prove (6). For (5) iterate exp(lambda X-lambda^2 Var(X|past)); the predictable variance bound is (4). These are actual realized D and B, not expected substitutes.

## 5. Simultaneous offset chaining and near-one resource crossover

We give details to ensure the extra-budget gain is uniform even as delta approaches zero. The general strategy of fractional-cover chaining is from the cited October 2026 primary; the variance-debit bands, initial scale, truncation and offset summation below are necessary here.

If delta=0 or x=T delta^2/d<=1, use a single band b=0 with s0=T. Otherwise let B*=d/delta, J_B=ceil(log_2 x). Use band 0 for 0<=B<=B*, with s0=d/delta^2; bands b=1,...,J_B-1 for 2^(b-1)B*<B<=2^b B*, with s0=2^b d/delta^2; the last band b=J_B for B>2^(b-1)B* with s0=T. Every band has d<=s0<=T; in noncapped bands B/delta<=s0, in the capped band use variance T. The last band's s0 is <=2^b d/delta^2. All scale choices are deterministic for the band, not selected from an individual expert or the sequence.

Fix tail parameter tau>=0. In each band take scales s_j=s0*4^(-j), log levels

    a_j=64[d log(2eT/s_j)+tau+b+j+1],
    r_j=sqrt(s0*a_j)+a_j,   R0=r_0.

If R0>=s0 set J=0; otherwise take the largest nonnegative J with s_J>=R0. Then all s_j>=d, s_J<=4R0, and a_j<=C a0(1+j), r_j<=C R0(1+j). Take lambda_j=min(1/4,sqrt(a_j/s0)). On its band, (5) or unconditional variance in the capped band implies

    M_e <= lambda_j G_e + C r_j                           (7)

except on an event of probability <=e^(-a_j) (the exceptional event is intersected with this band). Indeed 2 lambda_j B/delta<=2 lambda_j s0 in noncapped bands; in capped ones use lambda_j T and add the nonnegative lambda_j G_e. If lambda_j is capped, a_j>=s0/16, so 2lambda_j s0+a_j/lambda_j<=12a_j; otherwise it is <=3sqrt(s0 a_j).

For fixed universal sufficiently large K0, let
    K_j=K0(r_j+r_{j-1}+s_j+s_{j-1})   (j>=1),
    lambda'_j=min(1/4,sqrt(a_j/K_j)).
Use these predetermined values in (6). At scale j write gamma_j=gamma_{s_j} and nu_j=nu_{s_j}; set epsilon_j=2^(-j-4). The expected nu_j-mass violating (7) on its band is <=e^(-a_j). Similarly the expected nu_j times nu_{j-1} mass violating the corresponding (6) on its band is <=e^(-a_j). By Markov's inequality, with joint probability at least 1-e^(-tau), on every realized band's path all individual violating masses are <=epsilon_j/gamma_j and pair masses <=epsilon_j/(gamma_j gamma_{j-1}). To check the union, the exponent a_j is larger than tau+2 log gamma_j+(b+j+8)log 2+log(1/epsilon_j), and the sum over b,j of the resulting failure bounds, each repeated at most twice, is less than e^(-tau). Also gamma_{j-1}<=gamma_j. Thus no dependence on the number of hypotheses appears.

On this joint event and any realized path, fix h. Condition nu_j on F_h<=s_j, whose mass is >=1/gamma_j by (2). Independent draws from these conditional priors have probability <=epsilon_j each to violate the individual bound or a given adjacent pair bound, by the product-prior thresholds. The sum of the failure probabilities is less than 1. There exists, for every h on the *same* event, a chain e_0,...,e_J satisfying all deficit and concentration bounds.

Consider h with U_h>=0 (all others already irrelevant for an upper bound on the positive part). The deficit implies

    U_{e_j}>=U_h-s_j>=-s_j.

Since U_e=M_e-G_e-B, (7) gives

    (1-lambda_j)G_{e_j}+B<=s_j+C r_j,
    G_{e_j}<=C'(s_j+r_j),
    M_{e_j}<=C''r_j,

using lambda_j s_j<=lambda_j s0<=4r_j. Actual correctness-disagreement distance to h obeys

    D(e_j,h)=2F_h(e_j)+(U_{e_j}-U_h)<=2s_j+M_{e_j}<=2s_j+C''r_j.

D is Hamming distance between correctness vectors, hence satisfies the triangle inequality. Taking K0 sufficiently large (independent of all parameters), D(e_j,e_{j-1})<=K_j. The good adjacent pair event (6) therefore gives
    M_{e_j}-M_{e_{j-1}} <= C(sqrt(a_j K_j)+a_j).
Together with the last deficit and U_{e_J}<=M_{e_J}-B, telescope:

    U_h <= C r_0 + C sum_{j=1}^J(sqrt(a_j K_j)+a_j) + s_J - B. (8)

We verify the entire sum is O(R0). The s_j,s_{j-1} contribution to the square roots is bounded by

    C sqrt(s0 a0) sum_{j>=1} 2^(-j) sqrt(j+1) <= C R0.

The r_j,r_{j-1} contribution is bounded by C sqrt(a0 R0)(J+1)^2, and the additive sum by C a0(J+1)^2. If J>=1, put u=s0/a0>1. Then J<=C log u, R0>=sqrt(s0 a0), so sqrt(a0/R0)<=u^(-1/4) and a0/R0<=u^(-1/2). Both (1+log u)^2 times these powers are universally bounded. For J=0 the sums are empty. Finally s_J<=4R0. Consequently (8) proves, uniformly on the good event,

    max_h U_h <= max(0,C R0-B).                           (9)

This is the actual offset, not a bound on a possibly different realized comparator.

For the single band s0=T we have a0=O(d+tau+1), R0<=C(1+tau)sqrt(dT) since d<=T. Integration of the exponential tail (valid for every tau>=0) and E M_*=0 give (3)<=C sqrt(dT). This also proves the log-free k=L theorem, independent of k and alphabet size. If delta>0 and x<=1, it has the claimed form since log(1+z) is between z/2 and z for 0<=z<=1.

For x>1, all b<=1+log_2 x and T/s0<=x. Let A=log(e x)+tau/d>=1; then a0<=C d A. In band 0, R0<=C(d/delta)A. In all b>=1, s0<=2^b d/delta^2 and B>=2^(b-1)d/delta. Thus

    C R0-B <= (d/delta)[C sqrt(2^b A)+C A-2^(b-1)]
            <= C'(d/delta)A,

where the last inequality is the elementary quadratic maximum in sqrt(2^b). By (9), integrate the e^(-tau) tail and restore M_* of expectation zero. The resulting bound is C(d/delta) log(e x), which is comparable to (d/delta)log(1+sqrt(x)) for x>1. This completes the upper bound in all regimes with absolute constants.

## 6. One fixed countable hard class and the stage lower bound

Let the label universe contain disjoint known blocks B_j of k labels, j positive integer. Let X=[d] times the positive integers. A hypothesis independently chooses one block per group i, then maps every context (i,t) arbitrarily to a label in that block. It is single-valued. A deterministic realizable k-list learner can miss at most once per group by predicting all k members of the block revealed by its first label; before revelation choose any list. This implies Ldim_k<=d by choosing an outside-list branch in any shattered tree of depth d+1. Conversely at one context per group use k+1 outgoing labels from different blocks. Independent choices realize every path, hence Ldim_k=d.

All lower sequences have distinct contexts inside each group. Consequently the comparator's maximum successes in a group are exactly the largest count of a single block; arbitrary mappings allow membership at every fresh context of that block. The learner receives the group and the full universe/partition and knows the context pool and order. Whenever conditional block law is uniform on M plausible blocks and the label uniform in that block, any randomized list of size L has conditional success at most min(1,q/M).

It is enough to lower bound a single group's n>=1 rounds by c R(n,q). Then partition T among d groups as evenly as possible, using independent distributions. Giving the learner the other groups' observed samples does not improve the conditional success bound for this group. Comparator counts add exactly, and n_i in {floor(T/d),ceil(T/d)} are within factor two of T/d. The displayed R is nondecreasing and has comparable values on arguments within factor two (and >=1). For d>=T use T different groups with a single label each in a huge block bank, comparator perfect and learner success negligible. We now construct three one-group distributions; each is fixed obliviously, before the learner's randomization.

Take integer P=ceil(4q)+1. Let m be maximal with P^m+P^(m-1)+...+1<=n. Draw uniform P^m-subset S0 from a known enormous finite bank, and present its members once in uniform order with independent labels uniform inside the block. At later stages j<=m draw S_j of size P^(m-j) uniformly inside S_{j-1}, and present it once in uniform order. End with a singleton. Fill any unused rounds with distinct blocks from a separate enormous bank, presented in uniform order. Choose both bank sizes >16qn+2n, so total expected successes in the first stage and filler <=1/8. At any later stage, conditional on the preceding choices, the next block is uniform among previous-stage members not yet seen in this stage. Summing successes over that stage is <=q/(P-1)<=1/4, since the initial bank has P times the stage size. The final singleton appears m+1 times, so expected regret >=m+1-m/4-1/8>=3(m+1)/4. Also the next larger geometric sum would exceed n, hence n<2P^(m+1) and m+1>=c(1+log n/log P). For q>=2, log P<=C log q, proving the last regime. For q in [1+delta0,2) with any universal delta0>0, this also proves the middle formula up to a constant depending only on the chosen universal delta0.

## 7. Lower bound as the resource ratio approaches one

Write delta=q-1. Consider two known blocks, independently equiprobable at each fresh context with symbols uniform within the block. The learner has expected success <=q/2 per round. If S_n is the simple fair +/-1 walk then the comparator count is n/2+|S_n|/2. Holder's inequality with E S_n^2=n and E S_n^4=3n^2-2n shows E|S_n|>=sqrt(n/3). Thus expected regret is at least sqrt(n/3)/2-delta n/2, in particular >=sqrt(n)/(4 sqrt(3)) whenever delta sqrt(n)<=1/(2 sqrt(3)). This settles delta=0. For delta>0 smaller than a universal constant, use the same distribution for ell=min(n,floor(1/(12 delta^2))) rounds and fill the remainder with distinct fresh blocks from an independent sufficiently large bank, with at most an arbitrarily small expected additional learner gain. The comparator still gets at least the best prefix block count. This gives Omega(min(sqrt(n),1/delta)), with padding loss made smaller than half the lower bound. It suffices if n delta^2 is at most any fixed universal X0.

It remains to get the logarithmic factor at large n delta^2 with *small* delta. We give the occupancy argument including an elementary binomial lower tail. Fix c=1/16, A=(16/c)^2, and 0<delta0<=1/(100 sqrt(A)). Constants may subsequently enlarge universal X0. For x=n delta^2>=X0 and 0<delta<=delta0, put M=floor(A x/log x). It satisfies 2<=M<=n, and (1/2)log x<=log M<=2 log x when X0 is large. Distribute blocks iid uniformly among these M known blocks and labels uniformly within them. Set mu=n/M. The learner's expected successes are <=q mu. We show E max_i N_i>=mu+a/2 for the multinomial occupancies N_i, where a=c sqrt(mu log M). For suitably large universal X0 the parameters satisfy a>=4 sqrt(mu) and a<=mu/4: the first follows from c^2 log M>=16, the second from mu>=log x/(A delta^2) and the chosen delta0.

Each N_i has binomial law Bin(n,p), p=1/M. Tilt to p'=p+2a/n, whose mean mu+2a<=1.5 mu and variance <=1.5 mu. Chebyshev gives probability >=7/8 of integer K in [mu+a,mu+3a] under the tilted law (failure <=1.5/16<1/8). For K=mu+u in this interval, using log(1+w)<=w and -log(1-w)>=w for admissible w, its original-to-tilted probability ratio obeys

    log(P_p(K)/P_p'(K))
      = -K log(1+2a/mu) -(n-K)log(1-2a/[n(1-p)])
      >= 2a[(n-K)/(n(1-p))-K/mu]
      = -2a u/[mu(1-p)]
      >= -12 a^2/mu.

Thus an individual tail above mu+a has probability >=(7/8) exp(-12 c^2 log M)>=(7/8)M^(-1/2). The distinct tail indicators have nonpositive covariance: conditional on N_i=s, N_j is Bin(n-s,1/(M-1)), whose upper tail decreases with s; the covariance of increasing and decreasing functions of a single variable is nonpositive (use two independent copies and expand the product of differences). Let Z be the number of occupancies >=mu+a. Then E Z>=1 after increasing X0; E Z^2<=(E Z)^2+E Z. Cauchy gives Pr(Z>0)>=1/2. Since max_i N_i>=mu deterministically, E max_i N_i>=mu+a/2 as claimed.

Finally delta mu/a=sqrt(x/M)/(c sqrt(log M))<=2/(c sqrt A)<=1/8 by the floor bound M>= A x/(2 log x) and log M>=log x/2. Therefore expected regret >=3a/8>=c' delta^(-1)log x by mu>=log x/(A delta^2). This matches delta^(-1)log(1+sqrt x) in the remaining regime. Together Sections 6–7 establish the lower bound uniformly. All bank choices, stage permutations, fresh contexts and labels can be sampled before play; the fixed class is independent of every learner's horizon and budget.

## 8. Scope and reproduction

This is a distribution-free minimax dimension envelope for arbitrary alphabets and full observed labels. Its equal-budget k=1 case is already known; the main new result is the complete resource-ratio characterization including the dimension/independent-alphabet square-root-to-logarithmic transition, and a matching single fixed class for each (d,k). No claim of efficient implementation, actual neural model outputs, or GPU/throughput measurements. Exact standard-library checks accompany the symbolic argument: actual finite rank/deficit covers, physical marginal sampling, rational mix-loss telescoping, variance and scalar exponential guards, band selectors and deterministic chain estimates, actual stage counts/conditioning, binomial random-walk moments, multinomial negative pair tail covariance, and rational tilted likelihood identities. They are finite regression checks, not a substitute for the universal proof. Replay with bash replay.sh.
## Independent reproduction and scope note

The original manifest was checked and an independent default Python replay reproduced the recorded evidence byte-for-byte, with 164,046 exact controls. These finite checks supplement the proof. This is the worst-class dimension envelope for full true-label feedback and arbitrary alphabet with L≥k. The upper includes set-valued comparators and pre-action adaptive adversaries. The prior k=L=1 theorem is credited, and the result does not claim each class has that regret rate or an efficient learning implementation.
