# The sharp joint finite-alphabet, horizon and Littlestone-rank frontier for transductive online prediction

Fresh pure finite combinatorial theorem, December 31, 2026. This is a minimax **mistake-count** result, for abstract categorical single-label prediction on a fixed sequence of announced instances. No model training, computational efficiency, label encoding implementation, partial/censored feedback, or hardware result is asserted.

## 1. Statement

Let `K>=2`, `d>=1`, `T>=1` be integers. A total concept class `H subset [K]^X` of ordinary multiclass Littlestone dimension exactly `d` is used in the realizable fixed-order transductive online game. The learner is told the whole length-`T` instance sequence before play, then predicts one label at each round, receiving the actual label (which agrees with a single member of `H` throughout). Let `m_det(H,T)` denote the optimal deterministic worst-case number of mistakes. Let `m_rand(H,T)` denote the optimal worst-case expected mistakes of a randomized learner, even against an adversary constrained to fix the realizable labeled sequence before the learner's internal random choices. There is no computational restriction. The domain can be arbitrary.

Define the **smallest**, over all such classes of dimension `d`, achievable mistake budget
[
 b_j(d,K,T)=\inf_{\mathcal H:\operatorname{Ldim}(\mathcal H)=d} m_j(\mathcal H,T),
 \qquad j\in\{\mathrm{det},\mathrm{rand}\}.
]
Here `[K]` is the available label alphabet; a class need not use all its symbols. There are absolute positive constants `c,C` such that, simultaneously for every such triple,
[
 c\min\{\sqrt d,\ 1+d/\log_2 K,\ \log_2(T+1)\}
 \ \le\ b_{\rm rand}(d,K,T)\ \le\ b_{\rm det}(d,K,T)
 \ \le\ C\min\{\sqrt d,\ 1+d/\log_2 K,\ \log_2(T+1)\}. \tag{1}
]
The lower bound holds for **every** class of dimension at least `d`; for randomization it is witnessed by a distribution on fixed realizable labeled tapes with one common predetermined instance sequence. (It follows that, for each learner, some fixed tape witnesses the expected lower bound.) Every class in the upper constructions is finite. The infimum permits the class to depend on `(d,K,T)`: the finite-horizon upper statement does **not** assert there is one class achieving all three terms simultaneously for every horizon. In the unlimited-horizon variant `inf_H sup_T m_j(H,T)`, the sharp value is
[
 \Theta\big(\min\{\sqrt d,1+d/\log_2 K\}\big), \tag{2}
]
and its upper class can be chosen independently of the horizon. Equivalently, if `B(H)` denotes the level-constrained branching dimension (binary splits with distinct multiclass labels and optional unary levels in a fixed instance order), the sharp joint smallest `B` is the deterministic version of (2). The proof below also explains this rank interpretation.

Examples of regimes: fixed finite alphabet gives the quadratic gap (binary case known); `log K ~ d^beta` with `beta>1/2` gives minimum mistake growth `d^(1-beta)`; exponential-size available alphabet gives bounded transductive mistakes despite arbitrarily large ordinary dimension; finite-horizon extremal growth saturates at the logarithm of the announced horizon.

## 2. A two-label cardinality adversary and predetermined sequence

This is a multiclass generalization of the cardinality argument of Chase, Hanneke, Moran and Shafer, *Optimal Mistake Bounds for Transductive Online Learning*, [arXiv:2512.12567v1](https://arxiv.org/html/2512.12567v1), sections 2.2, 6 and 7 (binary). We give a self-contained fixed-sequence construction that handles the new alphabet parameter and a fair two-label adversary; it is important not to charge uncontrolled loss of information at rounds that do not force a mistake.

Choose a depth-`d` complete binary Littlestone tree with arbitrary distinct outgoing labels in `[K]`. Choose one realizing hypothesis per leaf. These `2^d` hypotheses are distinct: two different leaves first disagree on the actual label at the same internal node. Work with these representatives only. Internal tree nodes may carry the same domain instance, but we distinguish their tree occurrences in the construction; when the actual game queries a sequence of nodes it queries their actual instances. Repeated instances cause no difficulty since their labels are consistent.

Fix a positive integer `M` and set
[
 \epsilon=(4d2^M)^{-1}.
]
For a nonempty current version class `F` of leaf representatives and a query node `v`, let the label fibers have sizes `n_y`. Order labels by nonincreasing size, with a fixed tie-breaking order.

* If the largest fiber has size at least `(1-epsilon)|F|`, select its label, independent of the learner's prediction. The unique selected branch retains at least this fraction.
* Otherwise, use only the two largest nonempty fibers. The second-largest has size at least `epsilon |F|/(K-1)`, since all fibers other than the largest together contain more than `epsilon |F|` elements. The first is at least as large. For a deterministic adversary, choose one of these two labels different from the learner's prediction. Such a choice always exists; use the first unless the prediction equals it. A randomized oblivious construction will instead choose the two labels with equal probability. Call either case a **balanced event**. Each of its two possible successors retains a fraction at least `epsilon/(K-1)`.

We first construct a sequence without any reference to the actual learner. Maintain a tree of **simulation histories** as we append node occurrences to a globally shared sequence. Initially the only live state is the full class, with zero balanced events. A state's data consist of the nonempty set of leaf representatives matching all labels selected so far along that history, and its number of balanced events. Terminate it when it reaches `M` balanced events or its set has size one. Terminated states do not subsequently split. At every iteration, if any live state remains, select one (tie-break deterministically). Starting at the root of the Littlestone tree, follow already queried path nodes using their previously selected labels. This path is common to all remaining leaf representatives of that state: each time a previously queried node lies on the path, the state's fixed label at its actual instance determines the same outgoing edge for every remaining representative. As the state contains at least two distinct leaves, not all nodes along this common path can already have been queried. Append its first unqueried node to the global sequence. In **every** live state, process this same appended node by the dominant/ balanced rule above; in a balanced event keep both possible successors, in a dominant event keep the one successor. The selected label at every simulated node is the actual representative's label at the corresponding instance. No node occurrence is appended twice. The construction therefore terminates: there are finitely many occurrences, and if all are queried any state is a singleton.

The history tree has binary branch points only at balanced events, and each path has at most `M` of these; ignoring unary steps it has at most `2^M` terminal histories (leaves). Bound the length `n` of the constructed sequence by charging each appended node to any terminal history extending the particular live state selected to request that node. At the request, the node was a common unresolved path node for that state, so it lies on the prescribed Littlestone path of every representative in the charged terminal history. Along a particular terminal history, charged node occurrences are distinct and there are at most `d` of them. Thus
[
 n\le d2^M. \tag{3}
]
This bound does not count unrelated off-path queries as new progress. It remains valid despite branching caused by those queries in other states.

Any prematurely terminating singleton history that has seen fewer than `M` balanced events retains at least
[
 2^d(1-\epsilon)^n\left(\frac\epsilon{K-1}\right)^M
 \ge\frac34 2^{d-M(M+\log_2(4d(K-1)))}.\tag{4}
]
We used `n epsilon <= 1/4`, Bernoulli's inequality, and the weaker exponent `M` even though fewer balanced events occurred. If the right side exceeds 1, every terminal history must instead reach `M` balanced events. In that case the predetermined sequence forces `M` mistakes on a deterministic learner: simulate its dominant or balanced label choice, then after termination extend with any surviving representative. For randomized learners, instead predetermine a distribution by making fair independent binary choices at balanced events and taking the dominant label at the other events. Once `M` such choices have occurred, extend by a fixed surviving representative. This law on realizable labeled tapes is independent of the learner. Every balanced label is conditionally fair on two different labels, so the learner has expected loss at least 1/2 on that round, even when conditioning on the complete simulated past; there are exactly `M` such rounds on every realization. Consequently the expected loss is at least `M/2`.

## 3. Horizon, compression of the predetermined sequence, and all integer guards

We may discard every index of the constructed sequence at which **no** live simulation state branches. At such an index all still-live states select a label deterministically from the simulated past. The retained indices are globally predetermined and their number is at most `2^M-1`: each retained index corresponds to at least one internal binary branching vertex of the simulation-history tree, which has at most that many such vertices. (Multiple states branching at the same index only improve this count.) On the retained subsequence, replay omitted deterministic selections internally and simulate the two-label choice at retained balanced indices. This is the same essential-index principle used in the binary setting by Chase et al., section 7. A deterministic prediction at a retained index can be treated as the simulated prediction there, and no prediction is needed at an omitted index. If a simulated history reaches `M` balanced events earlier, take its surviving representative's labels on the remaining retained queries. The resulting labels are realizable on the actual retained sequence, and it still contains all `M` forced mistakes. For randomized lower bounds, project the fixed tape distribution of section 2 to the retained sequence. All fair balanced events remain in that sequence. Conditional on the original simulated history, those binary choices are still independent of the learner's internal random choices, which are driven only by the retained context/feedback prefix. Thus the same expected loss `M/2` applies. No feedback label that was needed to make a forced branch choice has been omitted.

Equivalently, the retained sequence admits a realizable level-constrained branching tree of rank at least `M`, permitting a unary (or two identical) outgoing label on dominant rounds: all root-to-leaf paths encounter `M` binary nodes with distinct edge labels. This yields the rank interpretation without a separate assumption about an optimal rank algorithm.

For a concrete lower-bound choice, put `L=ceil(log2 K)` and
[
 M=\min\big\{\lfloor\sqrt d/16\rfloor,\ \lfloor d/(16L)\rfloor,\ \lfloor\log_2(T+1)\rfloor\big\}.
\tag{5}
]
If `M>=1`, then `d>=256`, and `M^2<=d/256`, `M log2(K-1)<=d/16`, and `log2(4d)<=4 sqrt d` for `d>=1`. (For example `log2 d <= 2 sqrt d` follows by elementary calculus, and `2<=2 sqrt d`.) Hence
[
 M(M+\log_2(4d(K-1)))\le (1/256+1/16+1/4)d<d/2.
]
The right side of (4) is strictly greater than 1. Since the retained sequence has length at most `2^M-1<=T`, one may pad it to length `T` by repeating any of its instances after play, with the realizing label. This preserves the lower bound. If `M=0`, a class with `d>=1` has an instance with two different labels attainable, so a one-query tape (padded as desired) forces one deterministic or at least one-half expected randomized mistake.

Write `u=min(sqrt(d), d/log2 K, log2(T+1))`. Since `L<=2 log2 K`, we have `M>=u/32-1`; consequently `max(1,M)>= (1+u)/65` (when `u<64` use the 1; when `u>=64` use `u/64`). The minimum in (1) is at most `1+u`. The bound with an absolute constant follows, e.g. `c=1/140`. Omitting the horizon term in (5) gives (2)'s lower bound for all classes, as the finite required horizon may depend on the class and parameters.

## 4. Matching upper extremal classes

There are three different witnesses. We include all parameter endpoints explicitly.

**Square-root term.** The binary result of Chase et al., Theorem 8.1 of [arXiv:2512.12567v1](https://arxiv.org/html/2512.12567v1), provides, for every integer `d>=43`, a finite binary class of ordinary depth-`d` Littlestone dimension exactly `d` and deterministic fixed-sequence mistake bound at most `48 sqrt(d)` for every horizon. We invoke this published result rather than re-proving its construction. For smaller positive `d`, take the full binary cube on `d` points; its fixed-sequence mistake bound is at most `d<=48 sqrt(d)` by remembering labels. Any binary class is also a class into the available alphabet `[K]`.

**Large-alphabet term.** This is a finite quantitative version of the unlimited-alphabet example of Hanneke, Raman, Shaeiri and Subedi, *Multiclass Transductive Online Learning*, [arXiv:2411.01634v1, Proposition 11](https://arxiv.org/html/2411.01634v1), which exhibits finite level-constrained branching dimension and unbounded ordinary Littlestone dimension. We give an explicit finite class and fixed-sequence guarantee in the relevant parameters.

For integer `q>=1`, take as domain the internal nodes of a depth-`q` complete binary tree. There is one function per leaf. On the internal nodes along that leaf's path, its label is the bit of the prescribed outgoing edge (0 or 1). On every other node, its label is a third category specific to that leaf, distinct from all other leaf-specific categories and from 0,1. This uses at most `2+2^q` labels and exactly `2^q` functions. Its ordinary Littlestone dimension is `q`: the given tree is shattered, and the number of functions gives the upper bound.

For **any fixed query order**, the learner makes at most two mistakes. After observing the first leaf-specific category it knows the function and predicts all labels exactly. Until that occurs, every observed binary label identifies a node on the realized path. If an earlier label at the queried node is known, predict it directly. Otherwise if a previously queried node is a strict descendant of the current node, predict the edge leading to that known path descendant. Otherwise predict the edge leading to the earliest future queried strict descendant, if one exists, or predict binary label 0 if no such descendant exists. The prediction is always binary before the first leaf-specific category. A mistaken binary prediction at a path node `v` cannot be in the first two cases. Once this happens, any path node subsequently queried before the earliest future strict descendant of `v` must be `v` itself or an ancestor of `v` (there are no strict descendants occurring earlier). Its label is determined by the already observed `v`, so no further binary mistake occurs in that interval. If the earliest future strict descendant exists, it is in the wrong predicted child subtree and therefore gives the leaf-specific category when queried, unless one has already been observed. If no such descendant exists, no later path node can be an unknown descendant. Thus at most one mistaken binary prediction and one mistake at the first off-path category occur. Repetitions or an ordering that omits ancestors cause no exception.

For `K>=4`, take `q=floor(log2(K-2))>=1`, and split `d` as a sum of `r=ceil(d/q)` positive integers each at most `q`. Put the above finite classes of these depths on disjoint domains, and take their independent product (one function on each domain chosen freely). The total number of functions is exactly `2^d`; concatenating the component Littlestone trees in adaptive order shows ordinary dimension at least `d`, and cardinality gives exactly `d`. Reuse the same alphabet in all components, which is legitimate since their domains are distinct. Knowing the full sequence, run the finite-block predictor independently on each component's fixed subsequence. Total mistakes are at most `2 ceil(d/q)`. Since `K<2^(q+1)+2<=2^(q+2)` and `q+2<=3q`, this is at most `2+6d/log2 K<=6(1+d/log2 K)`. For `K=2,3`, the square-root witness already bounds the smaller of the first two terms, since `1+d/log2 K >= 1+d/2 >= sqrt(d)`.

**Horizon term.** On an ordered set of `2^d-1` points take the `2^d` initial-segment indicator functions, including the empty and complete segment. The ordinary Littlestone dimension is exactly `d` by recursive median splitting (and the number-of-functions upper bound). On any announced length-`T` sequence their distinct label traces number at most `T+1`. Predict a majority among the remaining distinct consistent traces; a mistake removes at least one half. This is the classical halving argument giving at most `log2(T+1)` mistakes. Repeated instances only reduce the trace count. It uses two labels and therefore works for every `K>=2`.

Taking the best of these different classes at each triple proves (1), e.g. `C=48`; taking the better of the first two horizon-uniform classes gives (2). Randomized learners can use the same deterministic predictors. Notice that the upper use of the already-known binary theorem is explicit: the new content is the two-parameter alphabet/rank transition and its complete joint finite-horizon extremal law, particularly the multiclass lower bound with controlled losses on the predetermined sequence.

## 5. Prior-art gate and scope

Read the direct primary text of Chase et al. [2512.12567v1](https://arxiv.org/html/2512.12567v1), Theorems 6.1, 7.2 and 8.1 and sections 2.2, 6, 7 (binary sharp quadratic and finite-horizon lower). Read Hanneke et al. [2411.01634v1](https://arxiv.org/html/2411.01634v1), definitions 1–3, Proposition 11 and the multiclass transductive trichotomy (unbounded label alphabet, with branching dimension as parameter rather than sharp finite-K tradeoff). The earlier binary results are [Hanneke, Moran, Shafer, NeurIPS 2023 / arXiv:2311.06428](https://arxiv.org/abs/2311.06428). [Universal Multiclass Transductive Online Learning, arXiv:2605.30479](https://arxiv.org/abs/2605.30479) concerns different universal asymptotic learnability (not this finite uniform extremum). [Adversary-Directed Online Learning, arXiv:2612.00319](https://arxiv.org/abs/2612.00319) uses a known multiset with adaptive order and perfect Littlestone dimension; it is not the fixed known order in this theorem. The known/released fixed-order list-regret theorem is likewise a different task; no list prediction or feedback restriction is considered. Current Dec30/31 searches of arXiv, current author listings and GitHub for the joint finite alphabet/ordinary-vs-level-constrained branching or mistake gap, and the finite-horizon conjunction, found no equal-scope formula. Nothing here assumes the LCLD and ordinary Ldim of multiclass classes are interchangeable.

The verifier uses only finite exact symbol comparisons, combinatorial trees and rational/integer arithmetic. It checks the scheduler, its path-charge, essential-index accounting, the top-two fraction invariant and exact final cardinality bound, direct finite game rank, and the finite-block strategy over actual ordered sequences. It does not experimentally establish the asymptotic theorem; the universal proof does so, invoking the cited binary theorem for one upper term. No practical or GPU/LLM performance claims.
