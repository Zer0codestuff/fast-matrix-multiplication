# Sharp optimistic sequential-entropy bounds at every exponent for adversarial square loss

Immutable independent mathematical research, 2026-12-30. Abstract scalar prediction game only. No numerical regression solver, training or hardware claim.

## 1. Statement and direct prior

On round t, an arbitrary context x_t is revealed, the learner predicts a scalar in [-1,1], and the adversary reveals y_t in [-1,1]. For a fixed class F of functions X -> [-1,1], put L* = inf_f sum_t (f(x_t)-y_t)^2 and R = L_learner-L*. The context and outcome adversary may adapt to the past and the current prediction (the context precedes that prediction).

For a complete predictable binary context tree x of depth T, N_infty(delta,F,x) is the smallest number of real predictable trees such that for every f and every sign path there is a tree agreeing with f(x_t) to within delta at ALL nodes along that path. The approximant can depend on the path. Write H_T(delta)=sup_x ln N_infty(delta,F,x). The hypotheses below apply uniformly over T; no i.i.d., fixed design, or announced context multiset assumption.

**Theorem A (sharp optimistic rates at every exponent).** Suppose H_T(delta) <= K delta^(-p) for all 0<delta<=1, T>=1, fixed K>=1 and p>0. There are deterministic information-theoretic strategies (given horizon T and entropy constants, but not L*) satisfying simultaneously on every outcome sequence:

* If p>2: R <= C_(p,K) (T^(1-2/p) + sqrt(L* T^(1-2/p))).
* If 0<p<2: R <= C_(p,K) (1+L*)^(p/(p+2)).
* If p=2: writing H=ln(eT), R <= C_K [H + sqrt(L* H ln(e+L*/H))].

For EACH fixed p>0, there exists a single fixed infinite class F_p with H_T(delta) <= K_p delta^(-p) (constant K_p) whose budgeted worst-case minimax regret, even with contexts announced in their actual fixed order in advance, is at least the displayed rate up to constants for every T>=1 and 0<=L<=T, where adversaries are restricted to L*<=L. Predictions can be randomized, and the lower bounds concern expected regret. One may uniformly shrink the amplitude of the witness class to meet any desired positive fixed entropy constant, with corresponding changes to rate constants.

At the critical exponent, the rate interpolates sharply between logarithmic realizable regret, an intermediate square-root law with an additional logarithm of the normalized comparator loss, and sqrt(T) ln(eT) at the dense-loss endpoint. Larger budget up to the physical maximum 4T changes rates only by bounded factors; we use [0,T] to state the minimax comparison.

**Prior gate:** Rakhlin and Sridharan, *Online Non-Parametric Regression*, COLT 2014, official PMLR v35 pp.1232–1264, Theorem 4 / Remark 5 / Lemma 7, https://proceedings.mlr.press/v35/rakhlin14.pdf (paper pages 5,7 and Appendix A). Under this exact sequential uniform entropy hypothesis, Theorem 4 has the p>2 optimistic rate with T^(1-1/(p-1)) ln T in place of T^(1-2/p), and Remark 5 explicitly asks for the rate in Theorem A's first bullet. This resolves that question and provides matching fixed-class examples. Its p<2 upper is of order sqrt(L* ln T)+ln T, rather than the sharp loss-only exponent proved here. Their Theorem 2 gives the ordinary p=2 upper sqrt(T) ln T, which is not claimed new; their optimistic p=2 upper includes additional logarithmic losses. We now determine the exact critical budget-dependent law, including a matching fixed-class multiband lower construction.

The later same-authors *Online Nonparametric Regression with General Loss Functions*, https://arxiv.org/abs/1501.06598 (direct full PDF checked), does not give the optimistic theorem. Jia–Polyanskiy–Rakhlin 2025 contextual probability assignment (https://raw.githubusercontent.com/mlresearch/v291/main/assets/jia25a/jia25a.pdf, Theorem 10) concerns log loss and sequential square-root entropy of probability distributions, not the current square-loss small comparator-loss game. Current direct arXiv/GitHub/2025–26 searches before and after proof, including recent online isotonic, locally adaptive nonparametric work and the Besov-specific wavelet method in *Minimax Adaptive Online Nonparametric Regression* (direct primary https://openreview.net/pdf/e5398a26a0e4e3a36737d0ec91e0eeeb1bc92899.pdf, Section 3.2 and Assumption 1), found no equal-scope general optimistic theorem. Doron-Arad et al., *Online Realizable Regression and Applications for ReLU Networks*, PMLR v336 (2026), https://proceedings.mlr.press/v336/doron-arad26a.html, gives a global sup-metric potential for the realizable model; Attias et al., NeurIPS 2023, https://proceedings.neurips.cc/paper_files/paper/2023/hash/8c22e5e918198702765ecff4b20d0a90-Abstract.html, gives a realizable scaled-online dimension characterization. Neither asserts the present general sequential-entropy law at every comparator loss. We do not claim finite realizable loss itself is new. This is a literature search conclusion, not a proof of absence. We use the established minimax offset reduction of Lemma 7 as a credited black box; our new argument is the shrink-and-allocate offset bound below. No lower bound is claimed for EVERY class satisfying an entropy upper bound.

## 2. Master bound with scale-adaptive variance allocation

Define V_T^alpha as the minimax value of (1-alpha)L_learner-L*, 0<alpha<1. Lemma 7, Eq. (11) in the cited COLT paper gives

    V_T^alpha <= sup_(x,mu,eta) E_eps sup_f sum_t [
        4 eps_t eta_t g_t - g_t^2 - alpha eta_t^2 ],       (1)
    g_t = f(x_t)-mu_t.

Here x is a predictable context tree; mu and eta are predictable scalar trees in [-1,1]; eps_t are independent fair signs. This reduction applies to the actual adversarial game. Clipping learner predictions to [-1,1] cannot worsen loss; the variational game has convex loss in the learner move, so deterministic approximate minimax moves suffice.

For a fixed triple of trees, the class of g trees has pathwise covers of the same sizes as the class of f(x), by subtracting mu from every cover tree. At dyadic scales delta_j=gamma 2^(-j), j=0,...,J, choose covers V_j with cardinalities N_j. Let rho=delta_J. We may choose gamma=2 and take V_0={zero tree}: |g_t|<=2.

Define the soft shrink S_gamma(v)=sign(v) max{|v|-gamma,0}, applied nodewise. For each f and path choose approximants v^j in V_j. On the actual path, from |v^0-g|<=gamma we have

    |S_gamma(v^0)| <= |g|,
    |g-S_gamma(v^0)| <= 2 gamma.                           (2)

The sign of a nonzero shrunken entry agrees with that of g. The shrunken bank Vtilde_0 has size at most N_0 and remains predictable. Hence we can reserve the full comparator quadratic offset for the coarse component alone:

    4 eps eta g-g^2 <=
      4 eps eta vtilde^0-(vtilde^0)^2 + 4 eps eta (g-vtilde^0).

There is NO gamma^2 T additive cost from replacing the coarse offset, because (2) is one-sided.

For any predictable v, conditional on the past, cosh(u)<=exp(u^2/2) gives

    E exp{lambda(4 eps eta v-v^2)} <=
        exp{(8 lambda^2 eta^2-lambda)v^2} <= 1

for lambda=1/8 (|eta|<=1). Multiplication by conditional expectation over all times yields the exponential supermartingale bound. For a finite bank, Jensen applied to log and sum of exponentials therefore gives

    E max_(v in Vtilde_0) sum_t (4 eps_t eta_t v_t - v_t^2)
      <= 8 ln N_0.                                        (3)

No independence across trees is required. The maximum is over a fixed predictable bank, not a path-adaptively chosen stochastic process for which the mgf might fail.

On the path, write g-vtilde^0 as the telescoping sum of v^1-vtilde^0, then v^j-v^(j-1) for j>=2, then g-v^J. The first difference has absolute value at most 2gamma+delta_1; later differences at most delta_(j-1)+delta_j. Globally clip every candidate difference tree nodewise to [-b_j,b_j], b_j=3delta_(j-1). This leaves all selected actual path entries intact, and creates a fixed predictable bank W_j of size at most N_j N_(j-1). Global clipping is essential: two cover choices need not approximate f off the selected path.

For each alpha_j>0, the same exponential argument with lambda_j=alpha_j/(8b_j^2) gives

    E max_(w in W_j) sum_t (4 eps_t eta_t w_t-alpha_j eta_t^2)
        <= 8 b_j^2 ln(N_j N_(j-1))/alpha_j.                (4)

For the final residual, on EVERY path,

    4 sum_t eps_t eta_t(g_t-v^J_t)
        - alpha_res sum_t eta_t^2
      <= 4 rho sqrt(T sum_t eta_t^2)-alpha_res sum_t eta_t^2
      <= 4 T rho^2/alpha_res.                               (5)

Allocate alpha=alpha_res+sum_(j=1)^J alpha_j. Coarse and separate fine maxima dominate the original joint maximum pointwise; add (3)–(5). For nonnegative c_i, inf_{alpha_i>0,sum alpha_i=alpha} sum c_i/alpha_i = (sum sqrt(c_i))^2/alpha, by Cauchy and allocation proportional to sqrt(c_i) (zero terms by a limit). Thus

    V_T^alpha <= 8 H_T(gamma)
       + (1/alpha) [ 2 rho sqrt(T)
            + sqrt(72) sum_(j=1)^J delta_(j-1)
                    sqrt(H_T(delta_j)+H_T(delta_(j-1))) ]^2. (6)

When gamma=2, H_T(2)=0 and the chosen coarse shifted bank is zero. This derivation is valid also for J=0: just the coarse bank and residual bound. If a supremum of covering numbers is not attained across x, the bound is still uniform, using the individual integer cover sizes for each x. An infinite entropy is interpreted as a vacuous bound at that scale. No optimizer computing the minimax strategy efficiently is promised.

## 3. Entropy estimates and unknown comparator loss

For p>2 start at gamma=2 and truncate at a dyadic rho comparable to T^(-1/p), so rho sqrt(T) and the geometric sum in (6) are at most C_(p,K) T^(1/2-1/p). We obtain V_T^alpha <= U/alpha with U=C_(p,K) T^(1-2/p). No log factor is incurred because the variance penalties in (4) are allocated in proportion to the scale costs, rather than uniformly.

For p<2 start at gamma=sqrt(alpha)<=1. The square-root entropy sum is at most C_(p,K) gamma^(1-p/2), uniformly in J, and rho sqrt(T) vanishes as J increases at fixed T. The coarse term has size O(K alpha^(-p/2)). Thus V_T^alpha <= U alpha^(-p/2), U=C_(p,K), independent of T. In particular at L*=0 the regret remains bounded uniformly over all horizons. The elementary fixed-scale master (6) alone gives a weaker critical bound. Section 5 establishes a new predictable-band master bound that improves this to the sharp critical law. All estimates hold for T=1 by harmless constants.

We explain carefully how to adapt to unknown L*. Suppose V_T^alpha <= U alpha^(-r) for a fixed r>0 and all alpha in (0,1), and take U>=4. The alpha-strategy can also be chosen with its guarantee on every prefix of length <=T: extend the context domain by a virtual dummy where all f=0, and imagine padding the prefix by dummy x and y=0 until T. The right-hand side for the extended entropy is unchanged (replace dummy nodes with any ordinary context node when forming an ordinary cover, then set the cover to zero at dummy nodes). The remaining learner penalty is nonnegative, whereas comparator loss has no padding contribution. Use an arbitrary deterministic approximate minimax strategy; an additive 1 slack is absorbed by increasing U. It does not need to see the padding in advance.

Use fresh horizon-T alpha-strategies in epochs j>=0, with Q_j=2^j U and alpha_j=min{1/2,(U/Q_j)^(1/(1+r))}. End epoch j once its total learner loss reaches Q_j, or at the end of the game. A single loss <=4, so L_j<=Q_j+4. The prefix property implies for each epoch and every f,

    L_j - L_(f,j) <= alpha_j L_j + U alpha_j^(-r)
                   <= C_r U^(1/(1+r)) Q_j^(r/(1+r)).       (7)

Sum over epochs against any single f, then take its infimum. If epoch J was activated, either J=0 or Q_(J-1)<=L_learner. Therefore Q_J<=2(L_learner+U). The geometric sum yields R<=C_r U^(1/(1+r))(L_learner+U)^(r/(1+r)). If R<0 the desired upper holds. Otherwise L_learner=L*+R. If R<=L*+U, replace the parenthesis by 2(L*+U); if R>L*+U, replace it by 2R and solve for R<=C'_r U. In both cases,

    R <= C'_r [ U + U^(1/(1+r)) (L*)^(r/(1+r)) ].          (8)

Substitute the two noncritical entropy estimates. These bounds are on regret relative to any fixed comparator; they do not depend on a supplied loss budget. The critical adaptation will be handled in its own section.

## 4. Matching fixed classes (p != 2)

For any p>0 let X consist of positive integers and one dummy point. F_p consists of all assignments f(i)=sigma_i a_i, a_i=c i^(-1/p), sigma_i in {-1,+1}, and f(dummy)=0. Choose a sufficiently small fixed c=c_p in (0,1/4]. A global uniform cover at radius delta is formed by specifying signs only at coordinates with a_i>delta and setting the others to zero (the cover need not be contained in F). Its logarithmic cardinality <= ln(2)(c/delta)^p, hence sequential entropy satisfies the required upper. Conversely, for T large enough at any scale, visiting distinct active coordinates is a fixed context tree and necessitates exponentially many cover strings if a_i>delta; this verifies the order of the entropy growth. The class is fixed, not chosen as a function of T or L.

**p>2:** Visit once each of i=T,...,2T-1. Let b=min{1/2,sqrt(L/T)} and choose independent fair signs sigma_i as outcomes y_i=sigma_i(a_i+b). Labels are in [-1,1]. On each realized path L*=Tb^2<=L, via the sign-matching comparator, which is coordinatewise optimal. Any learner, even randomized and told the exact context order, has expected squared loss at least (a_i+b)^2 on this round by conditional fair symmetry. Subtract the comparator loss. Since all visited amplitudes are bounded below by c(2T)^(-1/p),

    E R >= sum_i (a_i^2 + 2b a_i)
          >= c'_p [ T^(1-2/p)+sqrt(L T^(1-2/p)) ],        (9)

where b>=sqrt(L/T)/2 for 0<=L<=T. This holds under the budget on every outcome path, so also lower-bounds the worst-case expected regret.

**0<p<2:** If L is bounded by an absolute constant, one coordinate i=1 with fair realized labels y=+/-a_1 and the other rounds dummy already forces c^2. Otherwise choose n=floor(L/4) large, m=floor(n^(p/(p+2))), r=floor(n/m). Use m coordinates i=m,...,2m-1, each repeated r times, with independent fair labels +/-1; remaining rounds are dummy y=0. We can assume n large enough (depending on p) that m,r>=1, both floor values within a factor two of their respective powers, and mr<=n<=T. On every path comparator loss is <=4mr<=L. Let S_r be the sum of the r signs in a block. Best sign comparator has block loss r+r a_i^2-2a_i|S_r|. Learner expected loss >=r; E|S_r|>=sqrt(r/3) from E S_r^2=r, E S_r^4=3r^2-2r and Holder (sqrt(r/3) follows from E|S| >= (ES^2)^(3/2)/(ES^4)^(1/2)). Here a_i sqrt(r) is bounded between two strictly positive p-dependent multiples of c. Pick c small enough that a_i sqrt(r)<=1/sqrt(3). Thus expected block regret

    2 a_i E|S_r|-r a_i^2 >= a_i sqrt(r)/sqrt(3) >= c'_p.

Summing m blocks gives Omega_p((1+L)^(p/(p+2))). The fixed class F_p and constants do not depend on T or L. For finitely many small n adjust the positive constant using the one-round realizable example. This proves sharpness.

## 5. Critical upper: predictable-band shrink-and-allocate

At p=2 the fixed geometric chaining penalty unnecessarily allocates variance across all O(log T) scales on every round. The following construction shares each global difference bank across all predictable noise-amplitude bands.

Fix the trees in (1). Set delta_j=2^(-j) for all integers j>=0, J=ceil(log_2(sqrt(T))), and m=ceil(log_2(16/alpha)). At each node of the predictable tree eta, assign the SMALL state if |eta|<=delta_J; otherwise assign j in {0,...,J-1} iff delta_(j+1)<|eta|<=delta_j. These states depend on the past, not on the current sign. If T=1, J=0 and all nodes are SMALL.

For a SMALL node merely complete the square:

    4 eps eta g-g^2-alpha eta^2
       = -(g-2 eps eta)^2+(4-alpha)eta^2 <=4 delta_J^2.

Their total contribution is at most 4, pathwise. For the other nodes, fix covers V_k of g at every global scale k=0,...,J-1+m (if J=0 no banks are needed). Choose one approximant v^k per scale for each f and actual sign path, once and jointly for all nodes. No assumption of coherence off the path is made.

**Coarse bank j:** apply S_(delta_j) to a V_j tree, then multiply nodewise by the indicator that the predictable band equals j. On such nodes its squared entry is <=g^2 on the selected path. With lambda=1/(8delta_j^2) and |eta|<=delta_j, the conditional exponential argument of (3) yields expected maximum coarse contribution <=8delta_j^2 ln |V_j|. This holds also on every inactive node, whose entry is simply zero. Summing over the J banks costs at most 8 K J.

**One shared fine bank per GLOBAL scale k=1,...,J-1+m.** For every candidate pair (v,w) in V_k x V_(k-1), construct the predictable difference tree as follows, nodewise, using that node's band j:

* If j=k-1, use v-S_(delta_(k-1))(w).
* If j<k-1 and k<=j+m, use v-w.
* Else (including SMALL) use zero.

Clip globally to [-b_k,b_k], b_k=3delta_(k-1). The bank contains at most |V_k||V_(k-1)| trees, NOT separate products for each band. On a given selected path, choose the globally fixed pair (v^k,v^(k-1)). On every active node clipping is inactive by the same literal path estimates as in Section 2; by telescoping, all m selected fine differences on a band-j node sum to v^(j+m)-S_(delta_j)(v^j).

Let a=alpha/(2m). In fine bank k use the quadratic noise penalty a eta^2 on its active nodes and zero elsewhere. For each fixed predictable bank tree w_k, the conditional factor for

    lambda_k (4 eps eta w_k - a eta^2 1_active),

with lambda_k=a/(8b_k^2), has expectation <=1: on the active nodes this is (4), and elsewhere the exponent is zero. Therefore the expected bank maximum is at most

    8b_k^2 [H_T(delta_k)+H_T(delta_(k-1))]/a
       <= 720 K m/alpha,

as b_k^2=9delta_(k-1)^2 and delta_k=delta_(k-1)/2. Each large-eta node is in exactly m fine banks, so their total penalty is alpha eta^2/2 on that node. Its remaining residual is bounded pathwise by

    |4 eps eta (g-v^(j+m))| <=4|eta| delta_(j+m)
       <=8 * 2^(-m) eta^2 <= alpha eta^2/2 .

Thus the unused half of the noise penalty absorbs the entire residual. Pointwise domination by separate bank maxima, followed by expectation as before, yields

    V_T^alpha <= 4+8KJ + 720 K m (J+m)/alpha.              (10)

The reduction (1) is uniform over the chosen predictable eta tree. In particular for alpha>=1/(4T), with H=ln(eT), m=O(log(e/alpha)), J=O(H), m=O(H), we get

    V_T^alpha <= U ln(e/alpha)/alpha, U=C K H, U>=4.       (11)

This is the crucial further logarithmic improvement: each variance penalty only covers the consecutive active scales at its own node. The same physical fixed cover-bank pair is shared across all larger-scale bands, and there is no union of different per-band pair choices.

**Adaptation at criticality:** use the prefix extension and epochs of Section 3, with Q_j=2^j U and alpha_j=min{1/2,sqrt(U ln(e+Q_j/U)/Q_j)}. When an epoch is activated, Q_j<=2(L_learner+U); more specifically j>0 implies Q_j<=2L_learner<=8T, so alpha_j>=1/(4T), and j=0 uses 1/2. Hence (11) applies throughout. Since ln(e/alpha_j)<=C ln(e+Q_j/U), the epoch regret is bounded by

    alpha_j(Q_j+4) + U ln(e/alpha_j)/alpha_j
      <= C sqrt(U Q_j ln(e+Q_j/U))                     (12)

for Q_j>=U (if the cap 1/2 binds, Q_j/U is bounded by an absolute constant). The geometric Q_j sum, monotonicity of the logarithm, and Q_J<=2(L_learner+U) give

    R <= C sqrt(U (L_learner+U) ln(e+(L_learner+U)/U)).

If R<=0 we are done. If 0<R<=L*+U, substitute L_learner=L*+R<=2L*+U and bound by C'[U+sqrt(U L* ln(e+L*/U))]. Otherwise R>L*+U and the last bound implies R/U<=C'' ln(e+3R/U), so R/U is bounded by an absolute constant (ln z=o(z)). Thus with U as in (11) we prove the critical bullet of Theorem A for one deterministic unknown-loss-adaptive strategy. The constants may depend on K but not on T or L.

## 6. Sharp critical lower: a fixed union of non-overlapping scale forests

We construct a SINGLE fixed infinite class, with logarithmic sequential entropy O(delta^-2), that can witness all critical comparator-loss budgets. A disjoint family of scale intervals is NOT a family selected separately by the adversary outside the comparator class; every such family was included in the fixed class from the outset.

For each nonnegative integer s, the domain block X_s consists of 4^s roots, each root carrying all infinite words over {0,1,2,3}. The X_s are disjoint, and there is one dummy point. A hypothesis first selects an arbitrary finite collection of pairwise disjoint integer intervals [s,e] in the nonnegative scales. Only their starting blocks X_s are active. For each interval, independently choose a ternary sign at every vertex of each of the 4^s rooted four-ary trees of depth e-s (including the root). At a point x in this X_s let

    f(x) = c sum_(r=s)^e 2^(-r) sign_(its prefix at depth r-s),

with c=1/16. Elsewhere f=0, including the dummy. All functions are bounded by 2c and the zero function is included.

At any global level r, if active there are exactly 4^r sign slots. Truncate at the first J levels r=0,...,J-1. The truncated intervals have at most 3^J patterns (each r starts an interval, continues one, or is empty; adjacency is permitted, and the pattern uniquely determines all truncated intervals). At most sum_(r<J)4^r sign slots remain, each ternary. For every domain point, omitting the higher levels changes f(x) by at most 2c2^(-J), whether or not its own forest starts above the cutoff. Thus the global sup metric log cover size at this radius is O(4^J); choose the least J with 2c2^(-J)<=delta to obtain O(delta^-2) for arbitrary delta. This implies the sequential entropy upper without any logarithmic inflation from combining many blocks. There is also an entropy lower at scale comparable to 2^-r by taking the one-level forest [r,r] and all independent signs, when T>=4^r. This is a fixed worst-case critical class.

A useful literal forest calculation. In interval [s,s+h-1] visit one point extending each leaf prefix, once each, N=4^(s+h-1) points, in fixed announced order. Give independent fair labels +/-b, b in [0,1]. At any level r of the forest there are 4^r disjoint groups of N/4^r labels; choose its signs to match the corresponding group sums. The total expected linear gain over the learner's conditional squared loss baseline b^2 N is at least

    2c b sum_(r=s)^(s+h-1) 2^(-r)4^r E|S_(N/4^r)|
     >= (2c/sqrt(3)) h b sqrt(N).

The comparator's quadratic penalty is uniformly at most

    N c^2 (sum_(r>=s) 2^(-r))^2 <= 4c^2 4^(h-1).       (13)

Consequently, if L_i=b^2 N>=1 and 4^(h-1)<=sqrt(L_i), its expected contribution to regret is >= (c/sqrt(3)) h sqrt(L_i), since c=1/16. All these comparator choices belong to the same fixed class when the used intervals are disjoint. The zero function gives L*<=sum_i L_i pathwise on every tape; the actual best comparator can only lower this further. Dummy rounds do not affect the comparator and never contribute negative learner loss.

Let D=floor(log_4(T/4)) and H_4=1+floor(log_4 T), comparable to ln(eT). To avoid irrelevant floor edge cases, first take T so large that H_4>=64. One nested family of singleton intervals [j,j], j=0,...,D, uses sum_j4^j<=T and independent fair exact labels +/-c 2^(-j), giving L*=0 and learner expected regret at least sum_j 4^j c^2 4^(-j)=c^2(D+1)=Omega(H_4). This covers every budget L<=H_4.

For H_4<L<=sqrt(T), put B=L/H_4>1 and h=max{1,floor(log_4(B)/4)}. Thus h=Theta(ln(e+B)) and 4^(h-1)<=B^(1/4)<=sqrt(B). Set s0=ceil(log_4 L). There are D-s0+1 >= H_4/2-3 available levels from s0 to D, while h<=max{1,H_4/8}; take K=floor((D-s0+1)/h)=Theta(H_4/h) successive disjoint intervals of h levels, starting at s0. (The floor causes only a constant factor.) A forest ending at e uses N_i=4^e points. Their total is <=sum_(e=0)^D4^e<=T. Put L_i=L/K. Since K<=H_4, L_i>=B>1; and N_i>=4^s0>=L>=L_i. Give forest i fair labels of amplitude b_i=sqrt(L_i/N_i)<=1. The budget is certified by zero. By (13) and 4^(h-1)<=sqrt(B)<=sqrt(L_i),

    E R >= c' sum_i h sqrt(L_i)
          = c' h sqrt(L K)
          = Omega(sqrt(L H_4 ln(e+L/H_4))).             (14)

For sqrt(T)<L<=T, let N=4^d be the largest power of 4 not exceeding T and L_0=min(L,N)>=L/4. Use one interval of length h=max{1,floor(log_4 L_0/4)} ending at d, so s=d-h+1>=0; give its N leaves labels +/-sqrt(L_0/N). We have 4^(h-1)<=sqrt(L_0) and h=Theta(H_4), proving Omega(sqrt(L) H_4), which is at least a constant multiple of the target in (14) since ln(e+L/H_4)=O(H_4). For bounded T with H_4<64 the one-round exact-label sign experiment gives a fixed positive lower bound; since T is bounded, shrinking the universal positive constant covers all floors (one may instead directly use (13) on such cases). Together with the realizable lower and max>=half the sum of rates, we obtain the lower matching the critical upper for every T,L. All lower context sequences can be chosen in deterministic fixed order, known to the learner before play.

## 7. Reproduction, novelty and limits

verify.py is a deterministic standard-library exact Fraction/integer fixture: it builds actual predictable trees and both globally appropriate and path-only cover banks, verifies the literal soft-shrink and clipping on every selected path, checks the finite bank moment-max and residual/allocation inequalities against rational upper budgets, and checks distinct-coordinate losses, repeated sign-binomial moments, hierarchical subtree comparator losses, and geometric epoch accounting. New critical tests additionally build actual predictable eta-band masks and globally shared difference trees, check the literal active-count allocation and truncation residual, enumerate actual interval-pattern truncated forests, and check all critical budget packing/count/gain inequalities using integers. replay.sh verifies the generated evidence byte-for-byte. The fixtures are finite controls, not a computer proof of the theorem; the general statements are established analytically above.

This is a nonconstructive minimax strategy result in an abstract scalar loss game, not a claim about runtime, numerical training, actual regressors, LLM or GPU throughput. The order-exponent resolution for p>2, the sharp horizon-independent loss exponent for p<2, and the full exact critical optimistic interpolation for p=2 are the substantive contributions. The critical ordinary worst-case order was known as an upper; no novelty is claimed for that isolated bound.
