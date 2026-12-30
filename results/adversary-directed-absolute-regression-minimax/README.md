# Exact known-multiset adversary-directed absolute regression and its sharp realizable scale-profile frontier

## 1. Model and main theorems

Let H be any nonempty class of scalar functions X -> [0,1]. Before the T-round game the learner is given the entire multiset of T contexts, but not their order or labels. At each step an adversary selects one remaining occurrence, reveals its context, the learner predicts a number in [0,1], and the exact label y in [0,1] is revealed. Loss is absolute error. The adversary may select the order and labels adaptively from the history; the upper bounds below are deterministic and pathwise. In the realizable game all revealed labels agree with one h in H. In the agnostic game regret is against the infimum of total absolute loss over H. Predictors need not belong to H. This is purely an abstract statistical online-learning model, not numerical regression, optimization of data, or a hardware performance claim.

We resolve both versions of this model by exact per-multiset minimax characterizations. We additionally give a sharp uniform worst-case rate for **every** realizable perfect scale-dimension profile, not just finite constant or power-law dimensions.

* The realizable minimax value on a given multiset is exactly the weighted adaptive shattering-tree value in Section 2; randomization cannot improve it.
* The agnostic minimax expected regret on a given multiset (x_i)_{i=1}^T is exactly the unnormalized classical Rademacher average E sup_h sum_i epsilon_i h(x_i). A deterministic learner achieves this against arbitrary adaptive ordering and labels. Thus not knowing the arrival order has zero agnostic minimax cost under scalar absolute loss.
* Define D_gamma(H), for 0<gamma<=1, as the largest depth d of a complete binary **exact-label** tree with outgoing labels separated by at least gamma, shattered by H, using only d contexts. For any nonincreasing dimension envelope D:(0,1]->N union {0,infinity}, write d_T(gamma)=min{D(gamma),T} and

    I_T(D)=integral_0^1 d_T(gamma) log_2(eT/d_T(gamma)) dgamma,

with zero integrand at d_T=0. Over all classes H with D_gamma(H)<=D(gamma), their worst-known-multiset realizable minimax cumulative loss lies between I_T(D)/64 and I_T(D)/2, simultaneously for every T. For the lower bound one and the same explicit product of threshold classes works at all horizons, for any specified envelope. The algorithm underlying the upper is an integrated shatter-count potential, not a choice of one accuracy scale.

In particular for a fixed arbitrary H the realizable adversary-directed model is sublinearly learnable if and only if D_gamma(H)<infinity for every gamma>0. The agnostic model is sublinearly learnable if and only if the ordinary static fat-shattering dimension is finite at every positive scale. The realizable integrated upper is worst-case optimal over each profile envelope, not asserted to be tight for each individual class; the exact per-instance theorem supplies the class-specific value.

## 2. Exact realizable minimax for each known multiset

Repeated occurrences of a context in a realizable sequence have no further prediction cost once its exact label has been seen. Let S be the set of distinct unseen contexts, and V the nonempty version space. An admissible tree for (V,S) is any finite binary tree, possibly of unequal leaf depths, with two children at each internal node. An internal node is labeled by a context in S not repeated along that path and two distinct exact outgoing real labels. Every leaf path must be realized by at least one hypothesis in V. Depth is at most |S|. For a tree T_0 let its weight be the expected sum of half the absolute gap between the two outgoing labels at each internal node visited, with a fair independent coin choosing each of the two branches. Define W(V,S) as the supremum of these weights, including the zero weight of a leaf. It is finite and nonnegative. We use variable-depth trees and the supremum, with no compactness or attainment assumption.

At context x in S let V_y={h in V:h(x)=y} for each feasible real label y, and S'=S minus {x}. First W(V,S)>=W(V_y,S') by inclusion. Second for any two distinct feasible y,z one can attach near-optimal trees for (V_y,S') and (V_z,S') to the two outgoing labels y,z of a new root x. Passing to the supremum gives

    2 W(V,S) >= |y-z| + W(V_y,S') + W(V_z,S').        (1)

Define the nonnegative drops Delta(y)=W(V,S)-W(V_y,S'). Then Delta(y)+Delta(z)>=|y-z| for every pair. Hence the closed intervals [y-Delta(y), y+Delta(y)] pairwise intersect. Since their centers are in the compact interval [0,1], they also pairwise intersect that interval. Explicitly, the supremum of all left endpoints and zero does not exceed the infimum of all right endpoints and one. Choose a prediction inside that intersection. It obeys

    |prediction-y| <= Delta(y)                       (2)

for every feasible true y. On receiving the actual y, update V to V_y and remove x from S; at any subsequent repeat predict the remembered exact y. The drops in (2) telescope on every realizable play, so the total loss is at most W(H,S_0). The rule is deterministic, uses only the known remaining set and the observed labels, and is defined even for infinite classes.

Conversely, for any one admissible tree for (H,S_0), sample its fair path in advance. Present contexts at visited nodes with their sampled exact edge labels. At a visited node, conditional on its history, y,z are equally likely, hence every (possibly randomized) prediction in [0,1] has conditional expected absolute loss at least |y-z|/2 by the triangle inequality. The path ends after finitely many distinct contexts. Pick one realizing h for its leaf, label all the remaining occurrences in the known multiset by that h, and append them in an arbitrary fixed order. The entire law of labeled ordered inputs was fixed independently of the learner and is realizable. Thus the expected cumulative loss is at least the tree weight. Taking the supremum over trees proves equality, even against oblivious distributions over orders and labels. This also establishes the precise sense in which randomization does not improve the minimax value.

This is the known-pool exact analogue of the weighted scaled Littlestone-tree potential in Attias--Hanneke--Kalavasis--Karbasi--Velegkas (NeurIPS 2023, arXiv:2307.03848), which we credit. The known-pool restriction matters in the lower because all unvisited planned contexts can be appended and must be part of the one initially revealed set. The argument proves the exact fair-gap normalization and equality for this model.

## 3. Perfect scale dimensions and the multiscale count potential

For 0<gamma<=1, say a finite set A is perfectly gamma-shattered by V if V realizes a complete binary tree of depth |A| whose instance labels lie in A and whose exact outgoing labels at every internal node are separated by at least gamma. Every path uses every instance in A exactly once: repeated instances cannot branch into two distinct feasible exact labels after their earlier label is fixed. The empty set is perfectly shattered by any nonempty V. Define D_gamma(V) as the maximum such cardinality, with infinity allowed. This combines the exact-label scaled tree convention of Attias et al. with the perfect-tree constraint in Hanneke--Shaeiri (NeurIPS 2026). It is not the margin/threshold fat dimension.

For a finite set S let Sh_gamma(V,S) be the family of its perfectly gamma-shattered subsets, and write

    P_gamma(V,S)=|Sh_gamma(V,S)|, Phi_gamma(V,S)=log_2 P_gamma(V,S).

The count is at least one when V is nonempty and at most 2^{|S|}. These quantities are Borel measurable functions of gamma, since the finite count is nonincreasing as the required gap grows.

Take the same state (V,S), x in S, S'=S minus {x}, and V_y as in Section 2. For each feasible y define

    Delta_gamma(y)=Phi_gamma(V,S)-Phi_gamma(V_y,S') >= 0.

If y,z satisfy |y-z|>=gamma, let A=Sh_gamma(V_y,S') and B=Sh_gamma(V_z,S'). Their union is contained in Sh_gamma(V,S). If C is in their intersection then C union {x} is perfectly gamma-shattered by V: attach the two witnessing perfect trees on C below the root x with distinct labels y,z. These lifted sets are disjoint from A union B, and lifting is injective. Consequently

    P_gamma(V,S) >= |A union B|+|A intersection B| = |A|+|B|.

The arithmetic-geometric mean inequality therefore gives

    Delta_gamma(y)+Delta_gamma(z)
      = log_2(P_gamma(V,S)^2/(|A| |B|)) >= 2.           (3)

The prior one-scale Max-Shatter count inequality appears in Hanneke--Shaeiri Lemma 4.1; the new step is the simultaneous **integrated** prediction constraint below. For every feasible label y set

    R(y) = (1/2) integral_0^1 Delta_gamma(y) dgamma.

For any y,z, integrate (3) over 0<gamma<=|y-z|, using nonnegative drops at other scales. This proves R(y)+R(z)>=|y-z|. The intervals of radii R(y) centered at all feasible labels therefore share a point in [0,1], even if the label set is not closed. Predict that point. On receiving the actual label and doing the exact version update/removal from S, the loss is bounded by the decrease of the single potential

    Psi(V,S) = (1/2) integral_0^1 Phi_gamma(V,S) dgamma.

All scales share this one prediction. The sum telescopes independent of the number of scales or their variation; there is no union of different scale-specific predictors and no discretization of the revealed labels.

Initially at most T distinct contexts are available, and

    P_gamma(H,S_0) <= sum_{j=0}^{min(D_gamma(H),T)} binom(T,j)
                   <= (eT / d_T(gamma))^{d_T(gamma)}

when d_T>0. If d_T=0 the count is one. The standard binomial bound applies also d_T=T; select the actual smaller domain if desired. The function x log_2(eT/x) is nondecreasing for 0<=x<=T. Thus for every dimension envelope D dominating D_gamma(H), the deterministic loss is bounded by

    (1/2) I_T(D).                                      (4)

Equations (3)--(4) hold for arbitrary scale profiles, irrespective of how abruptly dimension changes with scale. If all D_gamma(H) are finite then I_T(D(H))/T tends to zero by dominated convergence (bounded by log_2 e, and the integrand divided by T tends to zero at each positive gamma).

For necessity, if D_gamma(H) is infinite for some gamma>0, for every T there is a gamma-perfect depth T tree on T contexts: start with a larger perfect tree and remove all nodes outside a chosen T-subset by fixing a branch at each such node and retaining both branches at selected nodes. Every remaining path uses all T chosen contexts and the retained split gaps remain at least gamma. Its fair path in the known multiset gives expected loss at least gamma T/2. More generally the per-class lower is (1/2) sup_gamma gamma min{D_gamma(H),T}; pad or repeat contexts after the hard tree. This proves the claimed learnability criterion. No claim is made that this particular per-class lower always matches (4).

## 4. Matching lower bound for every scale-profile envelope

Fix any nonincreasing envelope D:(0,1]->N union {0,infinity}, and define nonincreasing amplitudes

    a_i = sup({gamma in (0,1]: D(gamma)>=i} union {0}),     i=1,2,...

They lie in [0,1]. Up to their countably many possible endpoints, min(D(gamma),T) is the number of a_i>=gamma for 1<=i<=T. This is the usual decreasing-profile inversion; endpoint conventions will not affect the integral. Set f(0)=0, f(j)=j log_2(eT/j) for j=1,...,T. Layer-cake summation gives

    I_T(D)=sum_{i=1}^T a_i [f(i)-f(i-1)]
           <= sum_{i=1}^T a_i log_2(eT/i),                (5)

since f(i)-f(i-1)=log_2(eT/i)+(i-1)log_2((i-1)/i), with the last term interpreted as zero at i=1.

Construct one class H_D on disjoint countably infinite ordered coordinate groups indexed by i with a_i>0. On group i its functions independently range over all thresholds with values 0 or a_i/2 (e.g. cutoffs r_i in the nonnegative integers on positive-integer contexts). The whole class is the product over groups, allowing an arbitrary independent cutoff in each. If there are no positive amplitudes take a singleton zero class. This construction is independent of T.

Its exact perfect scale dimension is the number (possibly infinite) of groups having a_i/2>=gamma. The lower is obtained by taking one context in each such group and all its binary label choices. For the upper, no lower-amplitude group can host a split of gap gamma. If a candidate perfectly shattered set has m_i contexts in group i, the threshold group has at most m_i+1 distinct traces on those contexts. The class product has at most product_i(m_i+1) traces on that finite set. Every path in the perfect tree uses the entire set, and its 2^{sum m_i} leaves have distinct traces. Since m+1<2^m for m>=2, each m_i must be at most one. This proves the asserted exact dimension. Further, gamma<=a_i/2 with a_i>0 implies gamma<a_i; by the supremum definition and monotonicity of D we have D(gamma)>=i. Thus the class's profile is pointwise dominated by D, even at discontinuities.

We now choose a fixed known T-multiset on which H_D is hard. Let A=sum_{i<=T}a_i; if A=0 the claim is trivial. For T=1 query a single threshold context in the first group with fair independent choice of its two values; the expected loss is at least a_1/4, which is larger than I_1(D)/64. Assume T>=2.

Take the positive-amplitude head of the first floor(T/2) groups, of size m>=1, and let A_h=sum_{i<=m} a_i>0. If there were fewer positive amplitudes, m is simply their number. Because a_i is nonincreasing, A_h>=A/3 (if some are omitted, floor(T/2)>=T/3). All omitted positive indices i satisfy i>T/2. Thus (5), using log_2(2e)<3 and log_2 e<2, gives

    I_T(D) <= A_h (B+8),       B=sum_{i<=m} q_i log_2(T/i),
    q_i=a_i/A_h.                                        (6)

Indeed the head contributes A_h(B+log_2 e) and the tail at most 3(A-A_h)<=6A_h.

Choose integers n_i=1+floor(T q_i/2) for the head groups. The sum is at most m+T/2<=T. Put n_i distinct ordered contexts from group i into the known pool. Fill any remaining occurrences by repeats of an existing context (their subsequent labels will be consistent). In group i choose uniformly among 2^{b_i} consecutive threshold cutoffs with

    b_i = floor(log_2(n_i+1)) >= 1.

There are enough n_i query locations to binary-search these cutoffs with b_i balanced comparisons using distinct contexts. Present the median comparison first, then the median of the realized half, and so on. Each realized branch is uniform over its two labels conditional on all earlier labels. The actual order depends only on the sampled cutoff, not on the learner. Present the hard comparisons in each group and append unused contexts with their threshold labels, including fillers. This is a fixed distribution over complete ordered labeled multisets. Every learner, including randomized ones, has expected loss at least a_i/4 per hard comparison, because the two possible labels 0 and a_i/2 are equally likely. Hence

    expected total loss >= (1/4) sum_{i<=m} a_i b_i.      (7)

To lower bound (7), the entropy of q is bounded by comparison with the probability vector proportional to i^{-1/2} (relative entropy is nonnegative):

    H_2(q) <= log_2(sum_{i<=m} i^{-1/2})
                  + (1/2) sum q_i log_2 i
             <= log_2 T + 1 - B/2,                     (8)

using sum_{i<=m} i^{-1/2}<=2 sqrt(T). Moreover b_i>=log_2(T q_i)-2, since n_i+1>=T q_i/2 and flooring a logarithm costs at most one. Thus

    sum_{i<=m} a_i b_i >= A_h [log_2 T - H_2(q)-2]
                        >= A_h (B/2-3).

It is independently at least A_h, since each b_i>=1. For all B>=0,

    max(1,B/2-3) >= (B+8)/16

(as is checked separately B<=8 and B>=8). Combining with (6)--(7) gives expected loss at least I_T(D)/64. This completes the sharp all-profile worst-case theorem. Its lower construction does not use a different class at each horizon; only the number of announced contexts per existing threshold group is chosen using T.

This entropy-allocation step is what allows one lower bound to handle every mixture of scales, rather than a single gamma chosen in hindsight. The factor-constant frontier is meaningful even when the profile grows irregularly near zero or contains arbitrarily many amplitudes.

## 5. Exact agnostic minimax for every multiset, including adaptive ordering

Index the known multiset by [T], keeping repeated occurrences as distinct indices here. For any list of completed rounds, choose a subgradient g_i of the map u -> |u-y_i| at the prediction u_i, and define the score function s(h)=-sum_{completed i} g_i h(x_i). Each g_i lies in [-1,1]. For any remaining index set R define

    P(s,R) = E_{epsilon on R} sup_{h in H}
                    [ s(h) + sum_{i in R} epsilon_i h(x_i) ],

where the signs are independent and uniform. This is a finite expectation of bounded suprema, including when H is not closed. Initially P(0,[T]) is exactly the unnormalized classical Rademacher average. At the end P(s,empty)=sup_h s(h).

Suppose the adversary chooses any remaining occurrence j. Define the convex interpolation function

    F(a) = P(s + a h(x_j), R minus {j}),   -1<=a<=1,

where the score shift means adding the function h -> a h(x_j). We have P(s,R)=(F(1)+F(-1))/2. Since all h values are in [0,1], the difference F(1)-F(-1) is in [0,2]. Predict

    u = [F(1)-F(-1)] / 2 in [0,1].

For g=1 or g=-1 the identity

    g u + F(-g) = (F(1)+F(-1))/2

holds. For intermediate g in [-1,1] the left side is convex in g, so it is at most that same value. After the revealed y choose any actual subgradient g, update s to s-g h(x_j), and remove j. Thus every round satisfies

    g u + P(updated score, updated remaining) <= P(s,R).

Telescoping, then using the elementary convex subgradient inequality, yields the pathwise bound

    sum_i |u_i-y_i| - inf_h sum_i |h(x_i)-y_i|
    <= sum_i g_i u_i + sup_h [-sum_i g_i h(x_i)]
    <= P(0,[T]).

The identity is independent of which remaining occurrence was selected, so the known pool can be revealed in any adaptive order. There is no assumption of independent actual labels or stochastic contexts for this upper.

For the matching lower, pick a fixed arrival order, and pick labels independently, each uniformly from {0,1}. Any [0,1]-valued prediction based on the past has conditional expected error 1/2. On these endpoint labels, |h(x_i)-y_i|=y_i-(2y_i-1)h(x_i). Thus the expected regret of every learner is exactly E sup_h sum_i (2y_i-1)h(x_i), which is P(0,[T]). This lower uses an oblivious law and holds even if the entire order is supplied beforehand. We have therefore proved exact equality of the adaptive-order and announced-order agnostic minimax values for every multiset, with a universal deterministic optimal algorithm.

Taking the supremum over multisets, the usual fixed-sample Rademacher/fat-shattering equivalence yields sublinear agnostic regret exactly when the static fat-shattering dimensions are finite at every positive scale. For completeness, if the gamma-fat dimension is infinite then arbitrarily large gamma-shattered sets yield a Rademacher average at least a constant times gamma T by selecting a hypothesis matching the signs and the shattering thresholds (the thresholds have zero expected signed sum). Conversely, with all scale dimensions finite, for every fixed positive accuracy eps the classical fixed-design covering bound in Raman--Xie--Zhou Theorem 2.6 gives log covering number O_eps(log^2 T); comparing to a finite eps-cover and applying the Rademacher finite-class maximum inequality gives normalized complexity at most eps+O_eps(log T/sqrt(T)). Send T to infinity, then eps to zero. This uses the ordinary fat dimension, not the realizable exact-label profile.

The fixed-order characterization for convex Lipschitz losses in Raman--Xie--Zhou (arXiv:2510.03917, Theorems 3.3 and 3.11) is explicitly credited. The new scalar absolute-loss conclusion here is the exact constant-one value and deterministic order-invariant potential on a multiset, while the independent Section 3--4 result covers realizable labels, a different scale dimension and all-profile optimal rates.

## 6. Direct prior-art and claim limits (29 December 2026)

* Hanneke and Shaeiri, [A Theory of Adversary-Directed Online Learning](https://arxiv.org/pdf/2612.00319), NeurIPS 2026, v1, Section 5 p.10 explicitly lists adversary-directed real-valued regression as open. Their categorical perfect-dimension and one-scale Max-Shatter argument (Lemma 4.1) are inputs to the terminology and local set lifting, not antecedents of the integrated real-label prediction or sharp multiscale theorem.
* Attias, Hanneke, Kalavasis, Karbasi, Velegkas, [Optimal Learners for Realizable Regression: PAC Learning and Online Learning](https://arxiv.org/pdf/2307.03848), NeurIPS 2023, Definition 13 and Theorem 4, unrestricted online realizable scalar loss, scaled exact-label tree dimension and potential. Their standard online learner is not supplied a known multiset, and the perfect-scale profile envelope here can yield sublinear loss on classes of unbounded ordinary online dimension. We explicitly credit the scaled-tree and potential perspective.
* Raman, Xie, Zhou, [Transductive and Learning-Augmented Online Regression](https://arxiv.org/pdf/2510.03917), 2025, Section 2.2 reveals the whole **sequence** (including its order) before play; Theorem 3.3 supplies classical Rademacher upper up to a Lipschitz constant, and Theorem 3.11 the fat-shattering lower. Their fixed-order agnostic result does not state the adaptive-multiset exact minimax equality or the realizable perfect-scale frontier.
* Doron-Arad, Mehalel and Mossel, [Online Realizable Regression and Applications for ReLU Networks](https://proceedings.mlr.press/v336/doron-arad26a.html), COLT 2026, treats adversarial ordinary online realizable regression, with no initially known multiset. The present theorem does not improve its particular proper-learner or network-specific bounds.
* Current direct arXiv/GitHub searches for adversary-directed realization/absolute-loss exact scale profile and adaptive-known-pool minimax found no equal-scope theorem beyond these antecedents. In particular we do not claim new standard online scaled-Littlestone learning or new fixed-order fat learnability. The new results are the known-multiset exact per-instance values and the integrated-shatter/entropy sharp universal profile theorem.

All algorithms in the theorem are information-theoretic and may compute arbitrary suprema or version-space quantities. No efficient black-box optimizer or model-training algorithm, squared-loss regression, or practical speed claim is asserted.

## 7. Exact finite reproduction

`verify.py` checks literal finite exact-label trees and all perfectly shattered sets, the two-label injection and integer product form of the integrated interval inequality, actual telescoping, exact weighted-tree minimax recursion, product-threshold dimension counts, the literal fair binary-search input construction, exact allocation witnesses, and the Rademacher Bellman identity / actual endpoint-label lower against all small orders. All finite comparisons use integer or rational arithmetic (integrated logarithm comparisons are reduced to integer powers). The general proofs establish asymptotic and infinite-class claims. Run `bash replay.sh` for hashes and byte-identical JSON.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 153,210 exact controls/counters; these finite checks supplement the proof. The realizable scale-profile lower is a worst-case over classes satisfying the specified envelope. The per-instance minimax is exact in both regimes. These are abstract scalar absolute-loss results, not numerical regression algorithms.
