# Sharp realizable online set learning under precision/recall feedback

Independent research candidate, December 30, 2026. A complete joint dimension–horizon minimax theorem for the abstract finite-set prediction game. No personal data, recommendation system, model training, hardware benchmark, or sampling implementation is used.

## 1. Statement and direct prior

In the model of Cohen, Mansour, Moran and Shao, [Online Set Learning from Precision and Recall Feedback (NeurIPS 2026), arXiv:2605.09565v1](https://arxiv.org/pdf/2605.09565v1), the available finite set X is known. A class H of candidate subsets is given (a universal class may be restricted to X). One unknown fixed target B is exactly realizable: B is a trace of a member of H on X. At each round, the learner chooses any set S subset X, not necessarily a trace of H. Independently with probability 1/2 each, the learner receives either a uniformly sampled point of B (recall feedback), or a uniformly sampled point of S together with its membership bit in B (precision feedback). A failed recall is a sampled target point outside S; a failed precision is a sampled prediction point outside B. The random feedback type and sample point are fresh, conditional on the target and current prediction. An empty sampling set gives the null observation and the convention from the primary paper (empty recall or precision is perfect). We use the original one-feedback-per-round model, not an algorithm given both observations.

Let d=VCdim(H), and R_T be the cumulative conditional expected shortfall from the perfect realizable reward. Equivalently, if m=|B|>0 and s=|S|>0, the loss from a current S is

    ell_B(S) = (1/2)( |B\S|/m + |S\B|/s ).

An empty S has zero precision error; if B is nonempty its loss is 1/2. If B is empty the null recall identifies it; our algorithm can remain at the empty prediction (one may also use the evident convention when d=0).

The worst-class minimax expected regret, jointly for all d>=1 and T>=1, is

    Theta( min{T, d log(e + T/d)} ).                       (1)

The constants are universal. The upper holds for every H and finite available set X, with an explicit improper rule that needs no target size, no target distribution prior and no computational efficiency assumption about H. The lower holds for finite classes with VC dimension exactly d and finite available sets, even against all randomized adaptive improper learners knowing the class and X. The construction uses the same fixed target throughout play and is realizable.

We additionally give a high-probability upper

    O( min{T, d log(e + T/d) + log(1/delta)} )             (2)

for any 0<delta<1, both for cumulative conditional loss and for the actual cumulative feedback mistakes. Constants are universal. For d=0 there is one trace and zero minimax regret. The lower in (1) is an expected lower; we do not assert a high-probability lower in delta.

The direct comparator 2605.09565v1, Introduction p.3, Section 3.2 and Theorems 2–3, gives the realizable O(d log^2 T) high-confidence bound and Omega(d) lower, and explicitly leaves resolving the logarithmic factor and determining optimal regret open. We credit their minimum-size consistent positive-feedback learner and the model. The two-sided staged correction below learns the current false-negative and false-positive support separately, using the existing minimum-size learner only at a fixed constant conditional accuracy. It yields the full minimax rate; the proof of its matching lower is a multiscale conditional information argument, not an appeal to ordinary adversarial Littlestone learning or to a PAC lower. Our upper does not require the stricter proper constraint. The result does not resolve the separate agnostic T^{3/4} versus sqrt(T) question. Direct arXiv/GitHub/2025–26 and latest NeurIPS26 title/equal-model searches on December 29–30 found the cited original's unresolved realizable gap, not an equal-scope subsequent resolution.

## 2. A constant-accuracy residual-set primitive

Assume d>=1 (use any known integer upper bound for the upper). Work on the finite trace class. Suppose the true subset C is in a family F of VC dimension at most d, where we are given independent uniform positive samples from C. The minimum-cardinality member of F containing all samples exists because the trace family is finite, and has size at most |C|. If there are no samples, the empty set is an admissible improper output of the residual procedure.

For any selected consistent set C_hat with size <= |C|,

    |C_hat triangle C| <= 2|C\C_hat| <= 2|C|.            (3)

For positive samples drawn from nonempty C, the standard one-sided VC consistency bound, by the double-sample/Sauer argument, is

    Pr[ some consistent F in F misses >eta mass ] 
       <= 2 Pi_F(2n) exp(-n eta/4)
       <= 2 (2 e n/d)^d exp(-n eta/4)                    (4)

when n eta is at least 8 and n>=d. Here Pi_F is the trace growth function, and mass is with respect to uniform C. For completeness, if the original sample has a witness F whose missed mass exceeds eta, an independent ghost sample of n points sees at least n eta/2 misses with conditional probability >=1/2 (binomial variance or Chernoff). Pool the 2n observations, uniformly split them into two sets of n indices. For each trace with k>=n eta/2 missed indices, the chance all missed indices go to the ghost sample is at most 2^{-k} <= exp(-n eta/4). Union bound over at most Pi_F(2n) traces. This proves (4) with the displayed exponent -n eta/4.

In particular, choose eta=1/64 and k0=C0 d for universal integer C0=2^20. For n>=C0(d+u) with u>=0, the failure probability in (4) is at most exp(-u), and for n>=k0 it is at most 1/128. For example, n/d>=2^20 implies log(6 n/d) <= n/(512d) by monotonicity of log(6x)/x here and the endpoint bound; thus the log of the bound at eta=1/64 is <= log 2 - n/512. The gap at n>=C0(d+u) proves both probability statements. On the good event, (3) gives error <=|C|/32; on failure error <=2|C|. Hence the expected residual is <=3|C|/64 < |C|/16 whenever n>=k0.

This is the only statistical learning result needed in the upper. It is applied only to genuine independent uniform samples of a fixed set in a fixed epoch, conditionally on the previous history; not to the sequence of adaptive prediction points as if they were iid.

## 3. Two-sided residual correction: expected sharp upper

Start S=empty. Split time into epochs of lengths L0,2L0,4L0,..., where L0=64 k0, truncating the last epoch as needed. If T is smaller than the first epoch, play empty; the trivial loss <=T is always available. Within one complete epoch of length L, freeze S. Write

    A = B\S,  D = S\B,  a=|A|, b=|D|,
    m=|B|, s=|S|, E=|S triangle B|=a+b.

If B is empty the desired empty prediction is maintained (a null recall certifies it). Assume m>0.

Every recall mistake in this epoch supplies a uniformly sampled point of A. Its occurrence probability is a/(2m). Every precision mistake supplies a uniformly sampled point of D, with occurrence probability b/(2s) for s>0; for s=0 there are no such events. Conditional on the respective counts, the recorded samples within each stream are iid uniform on precisely A or D. This follows directly by factoring the probabilities of the independent feedback type and uniform draw, since the prediction is frozen in the epoch. The streams may have dependent counts; no independence between the two streams is needed.

Both genuine residual sets belong to known families of VC dimension <=d:

    F_A = { N\S : N in H },
    F_D = { S\N : N in H }.

Indeed the available traces of H include B, and restriction to disjoint complements and label complementation cannot increase VC dimension. If the count of recall mistakes is at least k0, choose the minimum-cardinality member A_hat in F_A containing all those recorded points, otherwise A_hat=empty. Apply the same rule to the precision mistakes in F_D, giving D_hat. This uses exactly the positive-only minimum-cardinality primitive, now in each of two disjoint residual spaces. In particular |A_hat|<=a and |D_hat|<=b even on a failed statistical event.

For the next epoch set

    S' = (S\D_hat) union A_hat.

Since A_hat is outside S and D_hat is inside it, the two error regions are disjoint and the identity

    |S' triangle B| = |A_hat triangle A| + |D_hat triangle D|       (5)

holds literally. This is the two-sided correction mechanism. It does not merely take a new minimum-size hypothesis on the full domain. S' can be improper.

For the A residual, the count is Bin(L,a/(2m)). If its mean >=2k0, the probability of fewer than k0 samples is <=exp(-k0/4)<=1/128 (a standard binomial Chernoff bound). Given enough samples the expected residual is <a/16 by Section 2; without enough, using empty costs a. Thus its conditional expected residual is <=a/8. If its mean is smaller than 2k0, then a<4k0 m/L and the deterministic residual is <=2a<8 k0 m/L. Combining,

    E[|A_hat triangle A| | S] <= a/8 + 8 k0 m/L .

Likewise (trivially if s=0),

    E[|D_hat triangle D| | S] <= b/8 + 8 k0 s/L .

No target size is used in the algorithm; these are analysis-only quantities. Using s<=m+E in (5) gives

    E[E'/m | S] <= (1/8+8k0/L) E/m +16k0/L
                <= E/(4m)+16k0/L,                           (6)

since L>=64k0.

For any prediction S, ell_B(S)<=2 E/m. For s>=m/2, use b/s<=2b/m. Otherwise a>=m/2 and loss<=1. This includes the empty prediction by convention. Consequently the expected loss of epoch j of length at most L_j is bounded by 2 P_j, where P_j = L_j E[|S_j triangle B|]/m. By (6),

    P_{j+1} <= P_j/2 +32 k0,   and   P_0 = L0=64 k0.

Hence every epoch costs at most 128 k0 expected loss and their number is O(log(e+T/d)); together with the trivial T upper this proves (1)'s upper. There is no assumption comparing the available domain size |X| to T or d.

## 4. High confidence, same joint rate and additive confidence debit

We now refine the upper for a given delta, using the same residual mechanism with a simple permanent size guard. We need only conditional tail estimates and an exponential potential; no per-epoch confidence union bound or extra log log T factor.

Initialize with L_init=ceil(C1(d+log(8/delta))) predictions of the empty set, for a sufficiently large absolute C1 (say 32 C0). If T<L_init use the trivial T bound. With probability at least 1-delta/4 the binomial count of recall samples is >=C0(d+log(8/delta)). Take S_anchor to be a minimum-size trace of H containing those recall points (also take a minimum-cardinality trace if there were no ordinary recall points); this has size q<=m. By (3),(4) and the binomial tail, with probability >=1-delta/2 the anchor satisfies

    q >= (1-eta)m,   |S_anchor triangle B| <= 2 eta m, eta=1/64.      (7)

If B=empty, maintain empty on receiving null recall, as before. Start the remaining doubling epochs at S_anchor (of size <=m), with first length L_init. The same candidate correction S' from Section 3 is computed. If |S'|>2q, use S_anchor in the next epoch instead; otherwise use S'. On the anchor-good event, this guard never increases the error relative to the raw candidate S': indeed |S'|>2q implies |S' triangle B|>=|S'|-m>(1-2eta)m whereas the anchor has error <=2eta m. Hence (5) bounds the guarded error from above, and all predictions satisfy s<=2q<=2m.

For any previous history on an anchor-good path, let L denote the current epoch length, and E,E' the physical symmetric differences of the current/guarded next predictions. Define

    V = (L/m) [ E' - E/32 ]_+ .

Choose C2=16 C0. For a nonnegative u, if L a/m >= C2(d+u), the mean miss count is >= C2(d+u)/2. Chernoff gives at least C0(d+u) recall-miss samples except with probability <=exp(-u). If these are present, the positive-only primitive gives residual <=a/32 except with probability <=exp(-u). If L a/m < C2(d+u), the deterministic residual from (3) is <=2 C2(d+u)m/L. These statements also hold for the D residual, using mean count L b/(2s)>= L b/(4m) thanks to the size guard (and b=0 if s=0). A union bound over just the two residuals within this epoch now gives

    Pr[V > 4 C2(d+u) | previous history] <= 4 exp(-u), u>=0.       (8)

Conditioning on the anchor history and its good event does not change the distribution of subsequent independent feedback draws. The same bound holds for every subsequent history (with the guard), including histories on which earlier corrections failed.

For W=V/(4C2), (8) and the tail integral for its positive part imply

    E[exp(W/2) | history] <= exp(d/2) (1+4) <= exp(C3 d)

for a universal C3 because d>=1. Therefore the sum of W over J complete epochs has exponential moment <=exp(C3 d J), by the conditional tower property. With failure probability at most delta/4 it is O(d J+log(4/delta)). Scaling the deterministic recurrence gives, for actual P_j=L_j |S_j triangle B|/m,

    P_{j+1} <= P_j/16+2 V_j .
    sum_j P_j <= C (P_first + sum_{j complete} V_j).

The last possibly truncated epoch is included in this second sum of P's; the V for its unexecuted update is not needed. P_first<=L_init, so the total pseudo-regret (including initialization) is O(L_init+d J+log(4/delta))=O(d log(e+T/d)+log(1/delta)) on an event of probability >=1-3delta/4. The number of epochs and all constants are deterministic. If T is small use the trivial cap. Notice that (8) was summed by an exponential moment, not a simultaneous good event over all J.

For actual mistakes, write L_t in {0,1} for the current error indicator (zero for a perfect/null channel) and ell_t=E[L_t|past]. The conditional supermartingale

    exp( sum_{r<=t} L_r - (e-1) sum_{r<=t} ell_r )

has expectation <=1, because 1+(e-1)ell_t<=exp((e-1)ell_t). Thus actual cumulative mistakes are at most (e-1) times pseudo-regret +log(4/delta) except with probability delta/4. This proves (2). The rule uses only d and the requested confidence to set epoch lengths and the cap. No extra feedback queries are used. The simpler rule of Section 3 is horizon-free and yields the universal expected rate.

## 5. Matching lower: a Cantor-prefix information budget

We prove a lower against all improper predictions, not just class members. Fix d>=1. For a large integer J let N=3^J. Use d disjoint ordered blocks of length 2N. Independently at each block i and level j=1,...,J draw a fair bit b_{i,j}. The target in block i is its initial prefix of length

    M_i=N+sum_{j=1}^J 2 b_{i,j} N/3^j .

The class is the finite product of these prefix choices. Its VC dimension is exactly d: one varying point in each block is independently labelled, while no two points in one ordered block can be shattered because the later point cannot be included without the earlier one. The total target size m is between dN and 2dN. This is one target sampled at the beginning, not labels chosen adaptively.

For each i,j, given its coarser bits (the levels <j), put a_{i,j}=N+sum_{l<j} 2 b_{i,l} N/3^l and w_j=N/3^j. The middle-third gap

    G_{i,j} = {a_{i,j}+w_j, ..., a_{i,j}+2w_j-1}

has w_j physical integer points; every point is in B iff b_{i,j}=1. Indeed the largest suffix for bit 0 is w_j-1, and the smallest threshold for bit 1 is a_{i,j}+2w_j. The entire uncertain strip of possible threshold-dependent locations given the coarser bits has length at most 3 w_j in each block. This positive gap is why Cantor digits, not adjacent binary endpoint encodings, are used.

For an arbitrary prediction S classify the round as **good size** if dN/2 <= |S| <=4dN, otherwise bad size. This event is defined using fixed known parameters, not the actual unknown size. Every bad-size round incurs actual conditional expected regret at least 1/4: if too small it misses at least half the target, and if too large at least half the predicted set is extraneous. (The latter possibility can be impossible in our finite universe, which only helps.) For good size,

    ell_B(S) >= |S triangle B|/(8dN).

Given the coarser levels, infer b_{i,j} from S by the majority of inclusion in the block's gap G_{i,j} (fixed tie). A wrong inferred bit implies at least w_j/2 symmetric-difference points. These gaps are disjoint over blocks at level j. Consequently for every S, including bad size,

    ell_B(S) >= (w_j/(16dN)) (# wrong inferred level-j bits).      (9)

For bad size this follows even without comparing denominators, since the right side is at most w_j/(16N)<=1/16.

All information quantities below are in bits (base 2). Let B_j be the vector of the d independent fair level-j bits, B_<j the list of coarser vectors. Include the learner's independent random seed in its initial history H_0 so all predictions can be treated as functions of the past. Let H_t be the history including that seed and actual feedback types and samples through round t. Write

    I_j(t) = I(B_j ; H_t | B_<j ).

We bound the amount of information obtained by any strategy, including ones choosing arbitrarily small sets to query specific threshold locations. Fix a history and condition additionally on the coarser bits. The posterior over the finer target bits may be arbitrary. The following bounds are uniform over those conditional posterior laws.

* **Recall:** Given the coarser bits there is a known common superset U of all remaining possible targets, whose size exceeds any such target's size by at most 3 d w_j. Each actual recall sample conditional on target is uniform on the target, so its KL divergence in bits to uniform U is log_2(|U|/m)<=log_2(1+3 w_j/N)<=5*3^{-j}. The mutual information between the entire unknown target and this observation is no larger than the average such KL to any reference law: decompose the average KL into mutual information plus the KL of the mixture to the reference. In particular the information on level j is at most this bound. The recall reward itself is determined by the observed point and S, giving no extra information.
* **Good-size precision:** Its sampled point is uniform on the chosen S, hence independent of the target given the history. Only if the point lands in one of the d uncertain strips (at most 3 d w_j points total) can its bit depend on finer levels. The probability of this is at most 6*3^{-j}, since |S|>=dN/2. The single membership bit carries at most 1 bit of information even there. Thus the precision information on level j is at most 6*3^{-j}.
* **Bad-size precision:** Do not use the preceding small-probability bound. Instead let C_j(t) be the total contribution to I_j(t) from these rounds, i.e. half the sum over r<=t of the conditional level-j precision mutual information given the past and B_<j, times the indicator of bad size; take expectations over the actual histories and conditional coarser vectors. The factor 1/2 is for the independent precision type. At each fixed bad-size history, the precision-sampled point (or null) is independent of every target bit and the only extra data is its one membership bit. The chain rule over all levels therefore bounds the sum of these conditional level-specific information increments by 1. This is an actual chain-rule sum over j (condition on B_<j), not a sum of possibly redundant unconditional information about bits.

The chain rule in time and independence of the feedback type now give, for every t,

    I_j(t) <= 6 t 3^{-j}+C_j(t).                                  (10)

Moreover for any deterministic cutoff times t_j<=T for a selection of levels, summing the bad-size contribution only until each level's cutoff still gives

    sum_j C_j(t_j) <= (1/2) E[number of bad-size rounds through T]. (11)

To see (11) rigorously, interchange the finite sums over time and j. At each past history the cutoff simply removes a subset of nonnegative terms of the full conditional information chain over all levels. The bad-size indicator is a function of that history and the feedback type is independent of the target. Thus its conditional aggregate is at most one bit (and occurs with probability 1/2). No independence of posterior bits after observations is asserted. Conditions on coarser vectors in these identities mean the appropriate conditional averages; the bounds are uniform for every possible law on the finer bits.

We choose t_j=floor(d 3^j/96) and consider j=6,...,J with t_j<=T. Take J as the largest eligible level (the small-horizon case below handles no eligible level); then N=3^J is chosen before the experiment. Also use t_5 with the same formula as the initial left endpoint. For each eligible level, 6 t_j 3^{-j}<=d/16. Call a level costly if C_j(t_j)>=d/16. By (11) and the bad-size loss bound, the expected total cumulative regret is at least d/32 times the number of costly levels.

For every other level, (10) gives I_j(t_j)<=d/8, and for all histories before any round r in (t_{j-1},t_j] the same upper holds for I_j(r-1), by monotonicity. The independent prior fair bits and conditional entropy give a simple bound on the best possible inference of the level vector. For a posterior marginal p_i of bit i, binary Pinsker gives

    |p_i-1/2| <= sqrt( (ln 2)/2 * (1-H_2(p_i)) ).

Taking expectations and Cauchy–Schwarz, and using subadditivity of conditional entropy across the d coordinates, the expected Hamming loss of every estimator based on H_{r-1},B_<j is at least

    d/2 - sqrt( (ln 2)/2 * d I_j(r-1) ) >= d/4.                   (12)

This inference is allowed coarser bits the actual learner need not know. It applies to the specific gap-majority estimate determined by S, and so (9) implies expected regret at least 3^{-j}/64 per round of the level interval. For j>=6, t_j - t_{j-1} >= d 3^j/192: use the exact geometric factor and the floor loss at most 1, with d 3^j/96>=6. These intervals are disjoint, and each noncostly level therefore forces expected regret at least d/12288. Combining this bound with the costly-level bound by taking their maximum proves Omega(d) times the number of eligible levels. This is Omega(d log(e+T/d)) when T/d is sufficiently large, with universal constants.

For completeness, a simple baseline for all T,d is independent of J. On d disjoint pairs, let the target contain exactly one point of each pair, chosen independently fair. The class has VC dimension exactly d, and target size exactly d. Recall reveals the label of one uniformly chosen independent pair (the pair index is independent of the hidden choices). Precision chooses a point independently of target given the past and then reveals its membership bit. Each round therefore reveals at most one bit of conditional mutual information about the entire vector. At each round r with r-1<=d/8, (12) in its unconditioned form gives >=d/4 expected erroneous inferred bits for any estimate from the past. Infer one selected member per pair from the arbitrary S (arbitrary tie for either both or none); every wrong estimate implies at least one mismatched point. Since the universe has only 2d points, conditional regret is >=|S triangle B|/(4d), including empty S by convention. Thus the first min(T,floor(d/8)+1) rounds force Omega(min(T,d)) expected loss. Combining with the Cantor construction covers every ratio T/d and gives the lower in (1). All priors here are finite mixtures of fixed realizable targets, so for each strategy some single fixed target attains the expected lower. The strategy knows the available universe and the full class.

The lower also works if both feedback samples are supplied per round, with a different absolute clock constant in (10),(11); the present theorem uses the original random one-channel feedback and constants above. It is not a reduction that inserts log T extra rounds to simulate channels.

## 6. Reproduction and limits

The exact verifier checks actual finite trace classes and residual VC restriction, cardinality choice, the two-sided error identity and size guard, rational physical loss inequalities and the conditional iid feedback law, recurrence and tail constant inequalities, actual Cantor prefix products/gaps/uncertain strips and lower loss against arbitrary sampled predictions, and physical conditional reference distributions and probability chain-rule telescoping on finite posterior laws (all rational, no numerical entropy approximation). The mathematical proof, not small finite checks alone, establishes the all-parameter theorem. Run bash replay.sh. We claim the full realizable frontier and additive high-confidence upper only; the agnostic minimax rate and computational efficiency remain separate open questions.
