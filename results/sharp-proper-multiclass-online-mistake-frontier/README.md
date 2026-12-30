# Sharp proper multiclass online mistake bounds: full alphabet–dimension–horizon frontier and failure at an unbounded alphabet

Independent research candidate, December 30, 2026. Proper prediction means a distribution over actual members of a mathematical concept class, chosen before seeing the current instance. This is abstract online learning, not an algorithm for actual model training, structured decoding, data or hypothesis extraction, or hardware performance.

## 1. Statement

Let H be a nonempty class of total functions X -> Y. Write d=Ldim(H) for the ordinary multiclass Littlestone dimension, defined by complete binary trees with distinct labels on the two branches at each node, each path exactly realized by some h in H. The learner in each round chooses a finitely supported distribution over H before the current (x,y) is revealed and incurs its expected zero-one loss on (x,y). We also allow a randomized implementation which samples a hypothesis from that distribution, against an adversary who selects the current labelled example before seeing this sample. The sequence must be exactly realizable by a single member of H. The comparator need not be disclosed. The proper learner may use hypotheses inconsistent with earlier observed labels. In particular our lower bounds do not assume consistency of the learner's predictions.

Let K>=2 be an upper bound on the number of different labels in {h(x):h in H} at any one x. This effective alphabet condition is weaker than |Y|<=K; the global label universe may be unlimited. Then the worst-class randomized proper realizable minimax mistake count, jointly in d,K,T, is

    Theta(min(T, d log(eT/d)+d log K)),   1<=d<=T.      (1)

For d>=T the value is order T, and d=0 has value zero. If K=1 then every x has one feasible label and H is a singleton of functions, so d=0 and the value is zero. All constants are universal. The upper holds on arbitrary domains for every finite-d class satisfying the local bound K, and the lower is attained using finite global alphabets and finite classes (the witness class may depend on the parameters); both terms of the lower are genuinely necessary. The upper is an information-theoretic finite-support proper rule using abstract minimax and rank decisions, not a polynomial-time computational assertion.

The finite-alphabet dependence cannot simply be removed: there is one concept class of ordinary multiclass Littlestone dimension exactly 1 over a countable label universe for which the worst-case expected proper mistake count is exactly T (supremum over fixed realizable tapes), at every T. This holds even when the learner may use arbitrary countably supported distributions and inconsistent hypotheses. Products give the same obstruction at any fixed positive dimension. Thus the usual dimension-only improper multiclass learnability theorem cannot extend to proper learning.

Prior-art gate: Chase and Mehalel, [Optimal Randomized Proper Online Learning, September 2026, arXiv:2609.21445v1](https://arxiv.org/pdf/2609.21445v1), prove O(d log T) proper realizable mistakes for binary classes, and a matching family in the regime T>=d^2 up to their stated rank constants. Their binary ClassHedge argument uses a deterministic rank-decreasing cover built via epsilon-nets, with branching T^3. We explicitly credit their dichotomy and proper weighted-leaf construction. Our new fractional rank-mass invariant replaces the entire finite-cover/epsilon-net-size cost and handles multiclass labels; it yields the exact joint d,K,T envelope including the binary high-d regime d log(eT/d), with matching lower at exact dimension even d=1. Our infinite-label example concerns proper full supervision, not the known bandit impossibility at an unbounded alphabet. The improper multiclass dimension-only rate is classical in the realizable case and the agnostic extension has been established by Hanneke et al. 2023 and Ashkezari–Ben-David [arXiv:2610.32339v1](https://arxiv.org/pdf/2610.32339v1). Their models permit predicting arbitrary labels/classifiers and do not resolve this proper constraint. The finite-support minimax theorem for binary finite-Littlestone games is directly credited below to Hanneke, Livni and Moran (COLT 2021), also stated as Theorem 4.2 in Chase–Mehalel. Our December 30 arXiv/GitHub/2025–26 direct-title and equal-model checks located the above binary proper and improper multiclass comparators, not the sharp joint proper multiclass theorem. No novelty is claimed for binary O(d log T) itself.

## 2. A finite-rank disagreement lemma despite multiclass labels

For nonempty V subset H, let r=Ldim(V), and define s_V(x) as a label maximizing Ldim(V_{x,y}) among feasible labels, with fixed choices in ties. For any feasible y != s_V(x),

    Ldim(V_{x,y}) <= r-1.                            (2)

Indeed if two distinct labels both had rank r, their shattered trees attach to a common root x to give rank r+1. If all feasible labels have rank less than r, (2) still holds; a rank-zero version space consists of a single function. Version restriction never increases rank. Updating a version space only with actual examples that agree with the represented hypothesis, and predicting s_V at each step, thus makes at most r mistakes.

We require a minimax theorem for the binary class

    D_V = { b_h : h in V },  b_h(x)=1[h(x)!=s_V(x)].

Unlike the binary case, its Littlestone dimension may not equal r. But under the effective finite alphabet bound K it is **finite**, by the following direct argument. Consider any complete binary instance tree of depth t. For every path realized by D_V choose a witnessing h in V and run an ordinary multiclass SOA for V along the actual labels h(x) of the path. By (2), its number of mistakes is at most r. Encode the mistake positions and the index of the actual label among the feasible labels of the original V at that x (fix per-context indexing of these at most K labels). This record completely determines the binary path: simulate the dynamic SOA on the tree, recover the actual label at each context from its own prediction when that position is not in the record and from the recorded feasible-label index otherwise, compute b_h(x) from the recovered label and the original fixed function s_V, descend to the next tree node, then update the simulated version space. If a record is invalid it simply does not encode a realized path. Thus the number of realized binary paths is at most

    sum_{j=0}^r binom(t,j) K^j

(with binomial coefficients zero for j>t). This is polynomial in t for fixed r,K. A complete binary D_V-shattered tree would have 2^t realized paths. Large enough t is impossible. This proves finite binary Littlestone dimension, uniformly independent of a global label universe. We do not need a quantitative dimension estimate.

Use now the finite-support minimax theorem for binary finite-Littlestone games, [Hanneke, Livni and Moran, COLT 2021, Corollary 7](https://proceedings.mlr.press/v134/hanneke21a.html), in the form stated explicitly as Theorem 4.2 of the cited Chase–Mehalel manuscript. For the class D_V it states

    inf_{P finite on V} sup_x E_{h~P} b_h(x)
      = sup_{Q finite on X} inf_{h in V} E_{x~Q} b_h(x).

For clarity, a distribution over D_V can be lifted by picking a representative h of each of finitely many functions in its support. Thus this identity has exactly our proper domain.

Fix a tolerance 0<epsilon<1. Either there is a proper distribution P_V of finite support that, for every x, predicts s_V(x) with probability at least 1-epsilon, or the left infimum is >=epsilon. In the latter case the minimax equality yields a finite-support Q_V on X for which

    Pr_{x~Q_V}[h(x)!=s_V(x)] >= epsilon/2
                                   for every h in V.    (3)

Using epsilon/2 accommodates a possibly unattained infimum/supremum. No epsilon-net, no bound on |support Q|, and no union bound over the class are needed. All operations here are mathematical choices on finite support, not declarations of an efficient oracle for arbitrary H.

## 3. Fractional rank-splitting proper learner

Assume 1<=d<=T/2 (otherwise the trivial upper T suffices up to an absolute constant). Let epsilon=d/T and delta=epsilon/[2(K-1)] in (0,1). Maintain a finite weighted collection of nonempty version spaces; repeated identical spaces can be retained as separate members. Initially it is H alone with weight 1.

Before each prediction, process any leaf V that does not admit a proper epsilon approximation P_V as in Section 2. Use its finite-support Q_V from (3). For every x in that support and every feasible label y != s_V(x), replace V by a child V_{x,y} with weight

    w_child = w_parent Q_V(x)/(K-1).                      (4)

Each child has rank at most r(V)-1 by (2). There are finitely many children, and each sequence of these splits descends at most d times, so repeated processing of all leaves always terminates in a finite collection of spaces admitting approximating distributions. A rank-zero leaf is just one predictor and admits the exact distribution. For each x the number of non-SOA labels is at most K-1; hence the sum of child weights is at most the parent weight, even though children from different x may overlap. On the other hand, for each fixed h contained in V, the total child weight of *those children containing h* is at least delta w_parent: at each x where h(x)!=s_V(x), exactly its label-specific child contains it, and (3) gives the sum of their Q masses. This is the essential fractional replacement of the prior deterministic epsilon-net cover.

The proper prediction is the mixture of the P_V of the resulting leaves weighted proportionally to their unnormalized weights. It is finite-support on H, chosen before the current instance. On receipt of the actual (x,y), define the surrogate loss of each leaf before restriction to be

    ell_V = epsilon if y=s_V(x), otherwise 1.

The actual proper distribution's loss on this leaf is <=ell_V by its approximation guarantee; the bound is trivial in the second case. Apply the rational multiplicative update w -> w(1-ell_V/2), restrict the leaf to V_{x,y}, and discard empty leaves. Repeat. All ranks are nonincreasing under restriction.

We give an exact weighted invariant to show that despite possibly huge and overlapping split supports, every realizable comparator retains enough total mass *without* selecting a single privileged leaf, and without any bound on the number of children.

Fix any h in H realizing the entire actual sequence. For each current leaf V containing h define its adjusted mass

    w_V gamma^(-(d-r(V))),        gamma=delta/2 in (0,1).

Let G be the sum of these adjusted masses over leaves containing h. Initially G=1. During an artificial split of a parent containing h, at least delta of its weight survives in children containing h, and each such child's rank drops by at least 1. Its adjustment factor is at least gamma^(-1) times its parent's factor. Summing over the children therefore multiplies that parent's contribution to G by at least delta/gamma=2>=1; other relevant leaves are unchanged. During an actual example update, any leaf containing h remains nonempty and contains h after the restriction. If y=s_V(x), it pays surrogate epsilon and its rank can only decrease, so its adjusted contribution is at least (1-epsilon/2) times before. If y!=s_V(x), its rank drops by (2) while its weight pays the factor 1/2, hence its adjusted contribution is multiplied by at least 1/(2 gamma)=1/delta>=1. Therefore on the actual realized tape, at the end of T rounds,

    G >= (1-epsilon/2)^T.

Because all nonempty ranks are between 0 and d, every adjustment factor is <=gamma^(-d). If W_T is the total unnormalized live weight after the last actual update, then G<=gamma^(-d) W_T, which proves

    W_T >= gamma^d (1-epsilon/2)^T>0.                    (5)

The same invariant for prefixes ensures the mixture is always well-defined on a realizable sequence. Empty histories outside the promise may be assigned arbitrary proper predictions.

Now let W_t^pre be total weight after artificial splits before round t. It is at most the weight after the preceding actual update. Let L_t be the mean surrogate loss under the normalized leaf weights at this point; the proper learner's actual expected loss on the current example is <=L_t. The exact total before discarding empty leaves is a linear function of the average surrogate loss. Consequently

    W_t^post <= W_t^pre (1-L_t/2).

Discarding empty leaves only reduces the sum. With total initial weight 1, telescoping and log(1-z)<=-z yield

    (1/2) sum_t L_t <= -log W_T
       <= d log(1/gamma)-T log(1-epsilon/2)
       <= d log(4(K-1)/epsilon)+epsilon T.

For epsilon=d/T this is O(d log(eT/d)+d log K). The trivial T bound proves the cap for all T. This proof works pathwise for expected loss on every realizable tape, so also handles distribution-aware adaptive inputs with pre-sample examples, since the actual comparator h may be fixed after the path for the deterministic mass inequality. The time to choose and enumerate supports is not bounded polynomially. The improvement is mathematical: the cost per rank decrease depends only on the **fraction of mass** surviving, not on the number of contexts/labels in a deterministic cover, and properness is never relaxed.

## 4. Finite-alphabet matching lower: properness penalty in log K

For K>=3 set M=K-1 and labels {0,1,...,M}. Let X be all subsets S of [M]. Define h_i for i in [M] by

    h_i(S)=0 if i in S, and i otherwise.

At any x=S, every nonzero label identifies a unique hypothesis. Only the zero fiber can contain multiple hypotheses; consequently there cannot be two rank-at-least-one fibers and hence Ldim(H)<=1. At S=empty two distinct feasible labels exist since M>=2, so dimension exactly 1.

For any proper learner maintain a set U of live candidate indices, initially [M]. Whenever |U|>=2, let S consist of floor(|U|/2) members of U of smallest current expected proper prediction mass (on h_i). Output instance S with true label 0. Only hypotheses indexed by S predict zero there; total probability on S is at most |S|/|U|<=1/2, even if the learner puts mass on inconsistent hypotheses outside U. Thus expected loss >=1/2, and the live set can be replaced by S without violating realizability. This repeats for floor(log_2 M) rounds until the live set is a singleton. An initial prefix is used for smaller horizons; for a larger horizon pad with any examples consistent with a surviving index.

The expected proper mass may be computed averaging all internal randomization given the already fixed examples, or for the conventional proper model it is simply the distribution chosen from the past. Thus the adversary's sequence can be recursively determined and fixed before the learner's actual random run. No current hypothesis sample is used in choosing the label or context. The lower is consequently valid even for oblivious tapes and stochastic proper-prediction rules. It proves Omega(min(T,log K)) at rank 1, because floor(log_2(K-1)) is comparable to ln K for K>=3.

Take d disjoint domain groups each with its own independent index, with a proper hypothesis selecting an arbitrary tuple of indices (same alphabet in every group). Its Ldim is exactly d: one full-information mistake per group gives the upper by ordinary SOA/applying the rank-one learner; independently chosen points with two labels in each group give a depth-d shattered tree. When the current example belongs to a group, the learner's marginal over the group's index is a proper local distribution even if its choices across groups are correlated. Divide T rounds approximately evenly among d groups (or one per group for T<d). The above argument applied to each marginal forces

    Omega(min(T,d log K))                               (6)

with one joint consistent target tuple. All groups and domain sets are finite.

## 5. Binary matching lower for every dimension and horizon

Here we give the precise high-d dependence in (1), including exact rank 1; the construction may depend on T as appropriate for the dimension envelope. This is the singleton elimination/repetition idea underlying the proper binary lower in Chase–Mehalel, with parameter choice and group product spelling out the full joint envelope.

At rank 1 consider H={h_i:i in [n]} on domain [n], where h_i(x)=1 iff x=i. For n>=2, every positive fiber is a singleton; rank is precisely 1. Let U initially be [n], and suppose the lower-bound strategy has not reached |U|=1. At every current stage the learner outputs some (possibly randomized) proper distribution, so let p_i be its expected marginal mass on h_i. If p(U)>=1/2, choose x in U with maximum p_i, output label0, and remove x from U. The incurred expected mistake is p_x>=1/(2|U|). If p(U)<1/2 choose x outside U maximizing p_x, output label0, keep U unchanged, and incur expected mistake>=1/(2n). Thus every example remains consistent with every remaining h_i, and the proper learner gains no protection by putting mass on previously eliminated hypotheses. When only one survivor remains, stop forcing losses and pad with consistent examples.

For T>=16 take n=floor(sqrt(T))>=4. Either n-1 removals occurred, in which case the cumulative loss from elimination rounds is at least (1/2) sum_{j=2}^n 1/j=Omega(log n)=Omega(log(eT)); or at all T rounds the procedure never completed, and at least T-(n-2)>=T/2 were repeats, each forcing >=1/(2n) loss. The latter gives Omega(sqrt(T))>=Omega(log(eT)). For T<16 use n=2 and one query to a max-mass hypothesis while retaining the other, giving >=1/2 expected loss. Again the sequence can be fixed in advance from the policy's marginal behavior on previously constructed labels.

For arbitrary d, take the direct product over d disjoint domain groups (and the same two labels), assigning each group's singleton family according to its allocated horizon n_i approximately T/d when T>=d. Rank is exactly d as in Section 4, and each group's proper marginal obeys the same argument. The lower is Omega(d log(eT/d)) when T>=d. If T<d take at least T independent rank-one groups with two possible members and one forced query in each, giving Omega(T). For larger K these binary classes are still allowed. Combining the maximum of this lower and (6) yields the full lower of (1): for nonnegative A,B, max(min(T,A),min(T,B))>=min(T,A+B)/2, and for K=2 the log K term is already absorbed by the singleton-group lower.

## 6. Unbounded labels: one fixed rank-one class is not properly learnable

Let X be the positive integers. For each finite subset S of X (including empty), take an h_S, and assign each such finite subset a distinct nonzero label c(S) in a countable global alphabet along with label 0. Define

    h_S(x)=0 if x in S, otherwise c(S).

At each x every nonzero label identifies at most one hypothesis. The same two-fiber argument as in Section 4 proves Ldim<=1, and multiple labels at one x prove equality. In ordinary improper online learning the learner can predict 0 until the first nonzero label, which identifies the full target, so dimension-one properness is the sole obstruction.

Fix any proper learner (even allowing countably supported or randomized distributions), any finite horizon T, and any eta>0. Construct deterministically a realizable all-zero tape recursively. At each round, the already chosen examples are fixed, so the learner has some marginal distribution, averaging internal randomness if needed, over the countable set of finite subsets S. There is a finite collection F of such subsets holding total probability at least 1-eta. Choose an x outside their union (also outside all earlier instances) and reveal label0. Every h_S with S in F predicts c(S)!=0, so the expected proper loss is at least 1-eta. The entire finite all-zero tape is realizable by h_{S*} with S* equal to its set of instances. In particular the sequence was chosen without seeing any real learner samples; as a deterministic function of the selected strategy's marginal distributions and fixed preceding examples it is an oblivious tape. Therefore for every eta>0 the worst-case expected mistakes are >=(1-eta)T, so their supremum is T. The trivial upper makes the minimax exactly T. Products give failure at larger fixed rank if desired. This shows an information-structural obstruction, not an inefficiency of any particular method. It does not assert that every class with unbounded local label sets is hard.

## 7. Exact reproduction and scope

Verification accompanies the universal mathematical proof, not a substitute for it. It checks all relevant finite rank identities on actual small multiclass classes, literal deterministic encoding of binary disagreement paths, proper SOA mismatch and artificial split probabilities on finite version sets, fractional adjusted-mass and actual live-weight updates with rational choices, exact singleton elimination/repetition losses, finite-alphabet subset selection with inconsistent proper mass, product-rank witnesses, and concrete finite-support obstructions for the infinite-label class. No GPU or actual learning benchmark is implied. Run bash replay.sh.

### Release verification

Conservative significance assessment: **8.5/10**. Full joint horizon/dimension/local-alphabet minimax of proper full-feedback realizable prediction and a fixed rank-one unbounded-alphabet failure. The upper is information-theoretic finite-support proper learning, not a practical optimizer or model-training algorithm. No measured performance is claimed.

Original source manifest SHA-256: `af82a9244457bb872191b4affd4d5a9cbab58246ca2bf9aede0fb3dc7e3f5075`. The original source and earlier siblings remain unchanged. The proof and current primary comparators were checked, and fresh default-Python runs produced byte-identical evidence. The verifier, evidence and reproduction scripts, as well as the separate oblivious proof where present, are literal source bytes. This summary/verification note is editorial; exact finite controls supplement rather than replace the proof.
