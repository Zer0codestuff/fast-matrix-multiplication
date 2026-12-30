# Closed rank decomposition and measurable sharp universal transductive online learning

**Research candidate.** Pure full-label abstract prediction. The context tape is announced in its entirety, its order is fixed, and the actual label tape is fixed independently of the learner's current random draw. No implementation of a sequence model, hidden feedback, oracle access, sampling method, numerical algorithm, or hardware performance is asserted.

## 1. Main statements and scope

Let X and Y be nonempty finite or countably infinite sets, equipped with the discrete topology, and H a nonempty class of total functions X→Y. For an announced deterministic tape x=(x_1,x_2,...)∈X^N, define its **closed trace**

    C_x = closure_{Y^N} { (h(x_1), h(x_2), ...) : h∈H }.

Thus b∈C_x means every finite prefix of (x,b) is realizable by H. It need not come from one h∈H. This is precisely the finite-realizability convention of Hanneke and Wang (2026), Definition 2.1. All closures below use the product of the discrete label topology.

For A⊂Y^N (or A⊂Y^m on a finite tape of length m), define R(A), its **ordered projection rank**, as the supremum of lengths r of increasing occurrence indices i_1<...<i_r on which A realizes a complete binary tree of labels. At every level j the queried index is i_j; the labels on the two outgoing edges of each node differ, but may depend on the preceding branch. Each of the 2^r projected paths is the restriction of a member of A. Ignored intermediate indices have NO agreement requirement. R(A)=0 for nonempty A with no split, so such A is a singleton. The empty set can be ignored in rank covers. Repeated original instances cause no problem: they remain distinct positions, with consistency inherited from C_x. This rank is the fixed-tape version of the level-constrained Littlestone dimension, not the Littlestone dimension under adaptive context choice.

We use the infinite indifferent Littlestone and indifferent LCL-Littlestone (LCLL) trees of Hanneke–Wang, Definitions 2.4–2.7. In an LCLL tree, an outer node u at depth j has a block of j+1 contexts supporting a complete binary label tree of depth j+1, and its outer children correspond to the 2^{j+1} binary words. Every finite outer path has an H-witness. The witnesses h_u may be chosen so that whenever v precedes u in outer breadth-first order, all h_w with w a descendant of u agree with h_u on the entire block at v. For the indifferent Littlestone tree each block has length one.

All statements below concern countable discrete instance and label spaces; no probability law on contexts is imposed.

**A. Fixed-trace dichotomy.** Every closed C⊂Y^N has exactly one of the following properties:
* C is the union of countably many closed finite-ordered-rank sets, or equivalently is covered by countably many sets of finite ordered rank, even without requiring those sets to be closed;
* C contains a compact Cantor-like subset K, with infinite ordered projection rank in EVERY nonempty relatively open subset of K.

There is an explicit canonical transfinite derivative which decides the first alternative by exhaustion at a countable ordinal. The second alternative, for C=C_x, produces an infinite indifferent LCLL tree of H whose blocks occur in increasing breadth-first order along x (after skipping positions). Consequently,

    H has no infinite indifferent LCLL tree
    iff every C_x is a countable union of closed finite-ordered-rank sets.     (1)

Likewise,

    H has no infinite indifferent Littlestone tree
    iff every C_x is countable.                                              (2)

These are topological structural characterizations, not uniform finite rank conditions on H.

**B. Measurable constructive-in-the-game-sense compiler.** For countable discrete X,Y every finite-realization predicate is Borel, even for an arbitrary H. If H has no infinite indifferent LCLL tree, there is a SINGLE Borel enumeration of finite-word expert families, depending on the announced x. Each family has a fixed finite ordered rank on every finite horizon. For each b∈C_x there is one index i such that ALL sufficiently long prefixes of b belong to that family's finite-word surrogates. No projection of a noncompact uncountable closed expert family need be computed, and no global choice of a nonmeasurable family of strategies for uncountably many tapes is used.

**C. Sharp universal agnostic regret.** If H has no infinite indifferent LCLL tree, one measurable anytime transductive learner satisfies, for every fixed x, actual label sequence y, and comparator b∈C_x,

    E Σ_{t≤T}(1{prediction_t≠y_t} − 1{b_t≠y_t})
        ≤ c_{x,b} √T     for every T≥1,                                    (3)

with a finite constant independent of the actual label sequence y. If H contains two functions disagreeing somewhere, one cannot improve √T to o(√T) for every fixed triple (x,y,b). If H has an infinite indifferent LCLL tree, no o(T) universal guarantee is possible, already with realizable b=y. A singleton H has zero regret. Thus the agnostic square-root/polylogarithmic gap explicitly asked in §6 of Hanneke–Wang is closed for all countable X,Y; the new content is the topology and uniform finite-surrogate compiler used to obtain this rate, not a new finite-horizon regret bound.

The known realizable O(1), O(log(eT)), and linear-obstruction regimes also follow in this countable Borel setting, from (1), (2) and the finite families. Their rates are credited to Hanneke–Wang; we provide a measurable proof compatible with the new compiler.

The finite-horizon O(√(rN)) ordered singleton-label theorem used in §5 is independently published in this repository and cited exactly in §8. The rest of the proof here is independent of its proof.

## 2. Canonical closed-rank derivative and the topological dichotomy

A finite set of coordinates has the same projection on A and on closure(A). Indeed, each specified finite label word is an open cylinder, and the cylinder meets closure(A) iff it meets A. Consequently rank does not increase under closure.

For a finite word p, [p] denotes the clopen prefix cylinder. For a closed C, define closed decreasing sets by transfinite recursion:

    D_0=C;
    D_{α+1}=D_α minus ∪{[p]: R(D_α ∩[p]) is finite, or D_α∩[p]=∅};
    D_λ=∩_{α<λ}D_α  for a limit ordinal λ.                                 (4)

There is a stable countable ordinal. Whenever D_{α+1} is strictly smaller than D_α, choose a prefix cylinder that meets D_α and has finite-rank intersection with it. That cylinder is disjoint from D_{α+1}, and cannot be chosen again at any later strict step. The prefix basis is countable. If stability never occurred at a countable ordinal, all countable successor stages would be strict, contradicting this injection into the countable basis. Stability at one stage implies stability thereafter.

If the stable set is empty, the sets D_α∩[p] removed at successor stages form a countable cover by closed finite-rank sets. Each departed element leaves at some successor stage (the limit is an intersection). Each piece is closed because D_α is closed and [p] clopen.

If the stable set D is nonempty, every nonempty D∩[p] has infinite rank. Build an outer finitely branching tree of prefix cylinders as follows. Visit its nodes in breadth-first order. At a node u at depth j, start with its incoming prefix p_u (put p_root empty). Extend that prefix to a prefix q_u of some member of D∩[p_u] long enough to contain every occurrence position previously used at earlier outer nodes. Also require length(q_u)≥j. This is possible because this cylinder is nonempty. The refined cylinder D∩[q_u] still has infinite rank. Choose a projected binary label tree of depth j+1 on increasing indices i_{u,1}<...<i_{u,j+1} strictly after length(q_u); no coordinate already fixed by q_u can be a split. For every projected leaf choose one witness from D∩[q_u], take its prefix through i_{u,j+1}, and give this as the incoming prefix of the corresponding child. Thus every child cylinder remains nonempty and every child extends q_u. Labels may differ arbitrarily on ignored indices and we keep their actual full prefixes.

For an infinite outer path β, these nested prefixes determine a unique infinite label tape f_β∈D, by closedness and unbounded prefix lengths. The map from the product of finite outer child sets to Y^N is continuous: every finite prefix is fixed at some finite path depth. It is injective, because differing children at the first divergence realize different projected label words at that node. Its image K is compact. It is perfect since the path space has at least two children at every node. In any nonempty relatively open subset of K, the inverse image contains a full finite path cylinder. Choose nodes of arbitrary depth below that cylinder; all their descendants remain in the open set, and the chosen projected trees show arbitrarily large rank. This proves the claimed property of K.

The two alternatives exclude one another. If C⊂∪ A_i with finite ranks, replace each A_i by its closure, which has the same rank. Each closed A_i∩K has empty relative interior in K. The nonempty compact metrizable K is a Baire space and cannot be a countable union of these nowhere dense intersections.

For C=C_x, the above prefix construction directly gives an indifferent LCLL tree of H: label outer nodes by the contexts at their selected indices. Choose an actual h_u∈H realizing q_u at each node, which exists by the definition of C_x. Every earlier selected position lies in q_u by construction. Descendant prefixes extend q_u, so the chosen h_w agree on these earlier contexts. The incoming prefixes record the selected labels along the ancestor path, so h_u is consistent with that path. This is the indifference condition, including earlier off-path nodes. The same construction using a single split per outer node gives an indifferent Littlestone tree if all nonempty cylinders in D have rank at least one.

Conversely, given an infinite indifferent LCLL tree of H, announce the tape obtained by concatenating its context blocks in outer breadth-first order. For an infinite outer path β, consider any outer node v. Its entire block label is h_u evaluated there, for any sufficiently late path node u after v in breadth-first order. This label is independent of how far along the path u is chosen, by indifference, and on an in-path block agrees with the path's outgoing projected leaf. All finitely many early block labels are simultaneously realized by a sufficiently late h_u. The infinite label tape therefore belongs to C_x. The map β↦f_β is continuous (a sufficiently deep finite path determines any finite tape prefix) and injective (divergent paths differ in their selected labels). Its compact image has infinite ordered rank in every nonempty relatively open subset, by taking arbitrarily deep descendants of a path cylinder. The first alternative of A is impossible for this x. This proves (1).

For (2), repeat (4) removing rank-zero rather than finite-rank intersections. If it exhausts, the countable collection of removed pieces consists of at most one trace per piece. If C_x is uncountable it cannot exhaust; the stable nonempty residual has a split in every nonempty prefix cylinder, and the same breadth-first single-split construction gives an indifferent Littlestone tree. Conversely, an indifferent Littlestone tree, announced in breadth-first order, gives a continuous injection of the infinite binary path space into its C_x, by the preceding argument with block length one. This produces uncountably many traces.

The distinction between projection rank and a tree requiring identical intervening labels matters. For example, on a finite tape of length n+1 let each binary payload word z of length n have its own distinct header label a_z in position 1, all different from payload labels 0,1. The trace set contains the words (a_z,z). Its payload coordinates have projected rank n. Its full-prefix tree has no embedded two-split witness requiring the earlier unselected labels to agree before the first split, nor can both children of a split at the header have a subsequent split. The new derivative uses the full projected rank, which is exactly the finite agnostic comparison rank. This illustration is not an asymptotic separation claim.

## 3. Finite-word game: uniformizing the decomposition without noncompact projections

The closed decomposition alone does not give a measurably enumerated collection of finite projected traces: a projection of a Borel relation with a noncompact factor may not be Borel. We now construct a different, stronger finite-word compiler. The key is to allow entire witness words, with arbitrary skipped/intervening and trailing labels, in each move.

Fix x. A game state (k,t,p) has a positive integer k, a nonnegative prefix length t, and a label word p of length t. Start with (1,0,empty). A legal A-move consists of:
1. indices t<i_1<...<i_k≤s for a finite endpoint s;
2. one complete length-s word q_z for each z∈{0,1}^k;
3. all q_z extend p and are realized by H on the first s positions of x;
4. their projected words at i_1,...,i_k form a complete binary label tree (two different child labels at each node, common label along common branch prefixes).

B chooses any leaf z, moves to (k+1,s,q_z), and the game continues. B wins upon reaching a state from which there is no legal A-move; A wins an infinite play. There are countably many possible states and A-move codes; B has finitely many choices per move.

Here is an elementary open-game analysis. Write W_0 for states with no legal A-move, W_{α+1}=W_α together with states for which every legal A-move has at least one successor in W_α, and W_λ=∪_{α<λ} W_α at limits. For each x the countable state space implies stabilization at a countable stage, by the same strict-change counting argument as in (4). A state in the union has a winning B strategy: at each legal move choose a successor of strictly smaller entry ordinal. There is no infinite descending ordinal chain. At any remaining state A can choose a legal move all of whose successors remain outside the union, and keep doing so indefinitely. This is an A winning strategy.

If A wins from the initial state for even one x, construct an indifferent LCLL tree. Visit outer nodes in breadth-first order. Each node u begins at an A-winning state extending the state at its parent. First fast-forward along arbitrary leaves of A's winning strategy until the current round k≥depth(u)+1 and the prefix length t covers all occurrence positions selected at earlier outer nodes. This takes finitely many steps since k and t strictly increase at each step. Choose the next A-winning move, retain its first depth(u)+1 split levels, and for each resulting partial projected leaf choose one full leaf of the actual move extending it (say, append zero bits). Each resulting successor remains A-winning. Assign that successor to the child. In particular its entire word q extends the common prefix p, even if labels between selected indices and after the last retained split differ with the leaf.

At each outer node choose an h_u∈H realizing its current prefix p (nonempty such finite realization follows from legality of the preceding move, with H nonempty at the root). Every selected earlier outer node lies among the positions of p, and descendant states extend p. The selected indices are after p. Consequently the selected blocks, labels, and these actual H-witnesses obey exactly the indifferent LCLL property. This contradicts the hypothesis of B. Hence B wins from the root for every x in the stated class.

### 3.1 A common countable rank bound and a Borel B selector

Since X,Y are countable discrete, legal moves are Borel in x and the countable state and proposal codes. The sets W_α are Borel for every countable α: each successor involves a countable intersection over A codes and finite union over B choices, and limits are countable unions. We need a single countable α large enough for ALL x roots, rather than a potentially non-Borel specification of a different transfinite strategy on each tape.

For each x, form the tree T_x of finite complete A-strategy frontiers. Its root is the empty strategy, with just the initial game state as frontier. Each extension by one level specifies a legal A proposal at EVERY current frontier state and includes all possible leaf successors as the new frontier. Each frontier has finitely many positions, so these level codes form a countable alphabet. An infinite branch of T_x is exactly an A strategy surviving every finite play from the root. T_x is well-founded. Its node-membership predicate is Borel in x because it consists of finitely many legal move tests.

Build ONE global countably branching tree whose nodes, in addition to the complete finite A strategy assigned so far, include a finite prefix of the announcement x long enough to check all proposals assigned. Each next level extends this prefix strictly and covers every new proposal endpoint. An infinite branch would determine a fixed entire x and an A strategy surviving every finite play from its root. This is impossible by the breadth-first argument above. Hence the global tree is well-founded. Its countable root rank ρ bounds all T_x: for a fixed x embed T_x by attaching its initial segments of lengths recursively equal to the maximum of the preceding length plus one and every newly assigned endpoint. This map preserves each parent–child extension, so the global rank bounds the local rank by well-founded induction. The countability of X,Y is used here.

For clarity, the bound on strategy-tree ranks bounds B-attractor stages even at limit ordinals. If every game state represented in a complete partial-strategy frontier is outside W_α, that partial strategy node has remaining T_x rank at least α. Prove by induction: α=0 is trivial; if α=β+1, each state outside W_{β+1} has one legal proposal all of whose children are outside W_β. Choose these proposals simultaneously at all finitely many frontier positions, then apply the induction hypothesis to the extended node. At a limit α, apply the conclusion for each β<α. Therefore the root state must be in W_{ρ+1} for all x, or its T_x rank would be ≥ρ+1. Define on states in W_{ρ+1} B's move to be the least enumerated leaf with strictly smaller entry ordinal. This is a Borel function (the entry-ordinal fibers and comparison relation within a countable ordinal are Borel). On any other state define an arbitrary fallback. From every initial state and along its chosen responses it is winning.

### 3.2 Closed residuals and Borel finite surrogates

Enumerate all finite state codes i=(k_i,t_i,p_i), including the start state. For a tape x, use a code if the prefix is feasible and the state is in W_{ρ+1}; otherwise its family is empty. At valid i put

    E_i(x) = C_x ∩[p_i] minus the union of [q] over all legal A-moves
             at i, where q is the COMPLETE word selected by B.

It is relatively closed. If R(E_i)≥k_i, take a rank-k_i projected tree on increasing indices. None can be among the fixed prefix positions. Choose for each leaf a witness in E_i and its full finite prefix at the common last selected index (or any later finite endpoint). These words are feasible, so constitute one legal proposal at i. B picks one of them, contradicting membership of its witness in E_i. Thus R(E_i)<k_i.

Every b∈C_x belongs to at least one E_i. Start the game at its root. If b is in E_i stop; otherwise there exists a proposal whose B-selected full word is a prefix of b. Make that proposal, advance to the corresponding state, and repeat. Every prefix remains feasible and every state follows B's winning responses, so the process cannot continue forever. At a terminal no legal proposal, b is in the residual. This argument also proves the closed countable cover directly, without using (4).

For finite horizon N≥t_i, define M_i(N,x) to be the set of actual length-N H-realizable words extending p_i which avoid all B-selected words at i whose endpoint is ≤N. For N<t_i or an invalid state, use the empty family. Avoidance means precisely that no selected word is a prefix of the candidate. A selected word may end after its last chosen split, which is why the trailing-label freedom in the game is essential. For each finite word, membership in M_i(N,x) is Borel: finite-realizability, state validity and a countable intersection of tests for legal proposals and their B responses ending by N. There is no quantifier over infinite continuations.

For every valid i and N,

    R(M_i(N,x)) < k_i,                                                        (5)
    b∈E_i(x), N≥t_i ⇒ b_{≤N}∈M_i(N,x).                                       (6)

Indeed, for a rank-k_i projected tree in M_i(N,x), give the full length-N witnesses as one actual A-move, with common endpoint N. B selects one of them, which is then not allowed in M_i(N,x). This contradiction proves (5). Inclusion (6) is immediate. The families are prefix-conservative: truncating a member to a prefix of length N'≥t_i produces a member of M_i(N',x), since legality of the shorter word and avoidance of all earlier selected cylinders are inherited. No converse extension or compactness of the infinite product is needed. Their restriction to any finite interval of positions in inherited order still has rank <k_i, since a projected witness there is a projected witness in the full word family.

## 4. Realizable case: a measurable log-time forecaster from finite surrogates

This section gives the known realizable rates in the same measurable construction. Let i be a valid state and d=k_i−1. When b∈E_i, predict its known prefix p_i until t_i. Subsequently maintain the actual revealed label prefix a of length t−1. If no candidate remains, predict arbitrarily. A finite ordered index set S⊂{t,t+1,...} is called shattered under a if its projected tree has finite witnesses in M_i(max S,x) extending a; the empty set is marked present if a∈M_i(t−1,x). For t>t_i use weight

    W_t(a) =
       t^{−(d+1)} 1{a∈M_i(t−1,x)}
       + Σ_{nonempty S⊂{t,t+1,...}, |S|≤d, S shattered under a}
                    (max S)^{−(d+1)}.                                       (7)

These are countable sums of nonnegative Borel functions. A witness projection may be tested by finite label words because Y is countable. Prefix-conservativity and (5) imply no larger S can contribute (all its finite witnesses can be tested at the common max index). The sum is finite, bounded by 1+dΣ_{m≥1}m^{−2} for d≥1, or at most 1 for d=0, using at most Σ_{j=1}^d binom(m−1,j−1)≤d m^{d−1} sets ending at m.

For every label a0, W_{t+1}(a a0)≤ W_t(a). Moreover for distinct a0,a1,

    W_{t+1}(a a0)+W_{t+1}(a a1) ≤ W_t(a).                                    (8)

To see this, each nonempty future set contributing to either child contributes to the parent by dropping its next-label condition. If it contributes to both children, prepend index t with the two different labels and concatenate the projected trees; the enlarged set contributes an extra copy of the same weight. Prefix-conservativity supplies any needed shorter words; no intervening labels are required to be common. Different future sets give different enlarged sets, not counted among the future contributions. The two empty-set contributions, if both present, are paid by the parent's empty set and singleton {t}, with each parent weight t^{−(d+1)}≥(t+1)^{−(d+1)}. In the d=0 case both children cannot be feasible; otherwise {t} would violate (5). These arguments also prove monotonicity for each individual child.

Predict a label with positive child weight at least half the supremum of child weights if that supremum is positive (least such label in a fixed enumeration; otherwise choose a default). The rule is Borel. On a mistake against the actual realizable b, its true child has positive weight; the predicted child has at least half the true weight. By (8) the new weight is at most 2/3 of the previous one. On a nonmistake it does not increase. At time T+1 on b, (6) ensures weight at least (T+1)^{−(d+1)}. Hence this expert makes at most

    O(1 + log(d+1) + (d+1)log(eT))

mistakes after t_i. If d=0, use the unique feasible next label, which exists along b, and make none after t_i.

Aggregate these countably many deterministic experts by weighted majority, with initial weights π_i=2^{−i}, i≥1. Each round predict a label of maximal total expert weight (the maximum is attained for a positive summable countable mass distribution), then multiply wrong experts' weights by 1/2. If the master is wrong, correct expert weight is at most half the total, so total weight decreases by at least factor 3/4. The retained weight of expert i after M_i mistakes is π_i2^{−M_i}; thus master mistakes are at most (log(1/π_i)+M_i log2)/log(4/3). For any b, fix one i with b∈E_i. This gives O_{x,b}(log(eT)).

If there is no infinite indifferent Littlestone tree, repeat the game and entire uniformization in §3 with exactly one split each round (k fixed to 1, prefix length strictly increases). The same A-winning breadth-first argument now produces an indifferent ordinary Littlestone tree, so B has a uniform winning selector. Every finite surrogate has rank zero. Weighted majority against one eventually perfect expert then gives O_{x,b}(1) mistakes. This also supplies a globally Borel enumeration despite the trace countability criterion (2), without assuming arbitrary enumerations of countable sections are automatically measurable.

## 5. Agnostic case: the sharp root bound with a single anytime Borel learner

We use the already-public finite ordered-tape theorem, for its singleton-comparator and learner-list-capacity-one specialization. It states: for any finite tape of length N whose class has ordered projection rank D, there is a full-information predictor with worst-case expected regret at most C√(N min(D,N)), where C is absolute and the label alphabet can be arbitrary. It compares with the best fixed word in that class. In particular the proof there works with the actual tape's ordered shatter family, not only a supremum over unrelated tapes. See §8 for the exact public citation. We do not duplicate that finite theorem.

For each state i and dyadic epoch I_j={2^j,...,2^{j+1}−1}, of length N_j=2^j, form the projection of M_i(2^{j+1}−1,x) onto the epoch. This is a countable class V_{i,j}(x) of label words with rank≤d_i=k_i−1. Membership of a word is Borel by countable existential search over the finite length full words; if the family is empty, choose a default predictor. For a b∈E_i, every epoch ending after t_i contains b's actual epoch word in V_{i,j}. Early epochs can be charged a finite initial cost.

We spell out why a jointly Borel choice of predictors can be made from these finite-word membership tests, instead of assuming it follows from abstract existence. For one nonempty finite-length family V_x⊂Y^N, let the terminal payoff at revealed tape u be minus the best comparator loss on u. It is Borel because it is the negative of a minimum integer over countably many words with Borel membership. For a shorter revealed prefix u define the backward values

    F_x(u)=inf_{p∈Q_fin(Y)} sup_{y∈Y} [1−p(y)+F_x(uy)],                       (9)

where Q_fin(Y) is the countable set of finite-support rational probability distributions. Terminal value is as just defined. All value functions are Borel by finite backward induction using countable infima and suprema. Rational finite-support probabilities are dense in all countable-label probability distributions in total variation, and the supremand's 1−p(y) is uniformly Lipschitz in this norm; so the infimum is the same as over all distributions. At each step choose the least rational distribution attaining the value to within 1/N. The resulting measurable randomized learner has expected regret at most F_x(empty)+1, by telescoping the maximization inequality along every deterministic revealed tape.

The finite theorem bounds this value by C√(N min(D,N)). One may treat the actions of any randomized learner for deterministic label tapes as the deterministic conditional prediction distributions given the revealed history (the full feedback is fixed, independent of private random draws); its expected losses on every tape are unchanged. Backward induction for these distributions is exactly the worst-tape value (9). If the finite theorem is initially applied only to finitely many comparator words, the same bound extends to a countable family: impose finitely many comparator/tape regret constraints, use the finite-subclass theorem, and take a compactness limit in the product of coordinatewise subprobability distributions at the countably many label histories. Each constraint depends continuously on finitely many probability coordinates; missing mass in a subprobability can then be added to a default label, which never worsens any loss. This yields the common value bound. This argument avoids any finite-effective-alphabet assumption.

For a fixed comparator epoch word v, the full-epoch bound also bounds every shorter PREFIX's expected regret to v: extend the actual prefix labels by v on the remaining positions. The predictor only sees past labels, so its prefix law is unchanged by that extension, and its suffix regret to v is nonnegative. It follows that the bound C√(N_j min(d_i,N_j))+1 is valid simultaneously for every endpoint within the epoch and every target comparator of that family.

Within every epoch run Hedge over the countable family of these experts with initial probabilities π_i=2^{−i} and learning rate η=N_j^{−1/2}. Use their current probability distributions mixed according to Hedge; since the actual label is revealed, update with each expert's fractional expected loss in [0,1]. For every prefix length l≤N_j and every expert i the elementary exponential-weight calculation gives master loss minus that expert loss ≤log(1/π_i)/η+η l/8. This follows by Jensen/Hoeffding's inequality for losses in [0,1] and comparing the normalized weight product to its i term, also for a countable sum. All mixtures and normalizers are Borel. Combined with (9) the epoch regret to b, when b's epoch word is included, is at most

    [log(1/π_i)+C√d_i+1] √N_j + 1.

Fix x and b∈C_x, select one i by the cover, and charge at most t_i+1 times a fixed dyadic factor for the epochs before inclusion is guaranteed. Sum the geometric sequence of square roots of epoch lengths up to any time T, including a partial final epoch. It is at most a universal multiple of √T. We have proved (3), with constants depending on a comparator's finite index and d_i, not on the actual y. No log(T) overhead from a growing collection of mistake schedules remains.

The agnostic lower at any nontrivial H is already in Hanneke–Wang Lemma C.2. An elementary direct version: choose one context on which h_0,h_1 disagree, announce only its repetitions, and form disjoint label blocks of very rapidly increasing lengths. Given any deterministic earlier tape, on a fresh length-N block whose labels are independent fair choices of the two labels, expected learner loss is at least N/2, but the expected best of the two constant labels loses N/2−E|Σ_{j≤N}σ_j|/2. The latter advantage is Ω(√N) by the second and fourth moment inequality (EΣ²=N and EΣ⁴≤3N²). Hence some deterministic block gives Ω(√N) regret to its better constant comparator, in expectation over the learner. Concatenate such blocks with lengths so large that all earlier rounds' possible negative regret is o(√N). One of the two fixed comparators is the preferred comparator infinitely often. This produces one fixed infinite tape and one fixed comparator for which regret is not o(√T).

## 6. The infinite-tree lower and sharp realizable regimes

For completeness the known lower direction can be recovered directly with the topology above. If there is an infinite indifferent LCLL tree (outer depth j has a depth-(j+1) projected block), it can be pruned to one with each successive breadth-first outer block having any prescribed finite size, chosen recursively. For each new node keep an original descendant subtree; move down finitely far within it until its depth is large enough and it comes after all original block nodes used earlier in the new breadth-first order. Use the first required split levels from its block, and for each partial projected leaf keep one full leaf extension as the root of its child subtree. Earlier retained original blocks precede the current original node, so indifference is preserved on them. Each retained block has distinct projected labels at every split and actual finite path witnesses.

Choose each new block size at least twice the total size of all earlier announced blocks, and concatenate them into one fixed context tape. Choose a random infinite outer path by independent fair outgoing bits inside each visited projected block. Off-path labels are filled by the earlier indifference rule of §2. Conditional on the path through the current node, all labels before its block are determined independently of the current block's outgoing bits, since every selected earlier node precedes it and the witnesses of its descendants agree there. Within a visited block each bit still has two equiprobable distinct labels given the earlier labels. Thus the expected number of learner mistakes (averaged over that block's continuation and learner randomness) in the visited block is at least half its size.

Let T_d(β) denote the end position of the depth-d visited block. Conditional on the visited node, that size is at least two thirds of T_d, so the expected ratio of total expected learner mistakes to T_d is bounded below by an absolute positive constant over random paths. The ratio lies in [0,1]. The reverse Fatou inequality yields one actual infinite path having positive limsup of that ratio. Its trace b belongs to C_x; use y=b. No universally sublinear guarantee is possible.

If only an infinite indifferent Littlestone tree is known, announce all nodes (one context each) in breadth-first order. Conditional on the path to each visited node, the earlier labels are independent of its next fair split, by the same rule. At depth j the expected learner error on the visited node averaged over paths is at least 1/2. The average over visited nodes of the conditional expected errors is bounded by 1 and has expectation at least 1/2 for every number of visited depths. Reverse Fatou yields one path with expected mistakes Ω(d) along a subsequence of depths. By the end of depth d the tape prefix has length 2^{d+1}−1. Hence no universal o(log T) realizable rate is possible. Together with §4 this gives the known logarithmic regime; the lower and rates themselves are not claimed new.

## 7. Exact finite controls and limits

The analytical proof is above; finite controls check its concrete word and game mechanisms rather than replace any transfinite or asymptotic argument. The verifier uses only Python's standard library. It enumerates finite small word classes and exact projected shatter witnesses, including skipped and trailing labels; solves the complete finite A/B game by descending finite horizon; verifies the strategy frontier and attractor ranks, selected-cylinder removal, surrogate rank caps, prefix conservation, and cover of every full word by an actual winning residual. It checks weighted shattering ledgers (7)--(8) and literal mistake factors on realized prefixes; concrete depth-two and depth-three breadth-first constructions, rank-zero and positive-rank compartments, and header-index distinction. It also checks exact finite backward prediction-game recursions for binary/ternary labels and prefix-completion comparisons on actual label tapes. Run bash replay.sh. Evidence is not a claimed executable transfinite algorithm, general measurable optimizer, or experimental LLM/GPU improvement.

## 8. Prior art and dependencies

* [Steve Hanneke and Hongao Wang, Universal Multiclass Transductive Online Learning, arXiv:2605.30479v1, May 28 2026](https://arxiv.org/html/2605.30479v1), [ICML 2026, PMLR 306:40353–40377](https://proceedings.mlr.press/v306/hanneke26b.html). Definition 2.1 uses precisely finite-prefix realizability, Definitions 2.4–2.7 the tree notions. Theorem 2.8 gives the realizable trichotomy and Theorem 2.9 the agnostic learnability condition; Appendix C gives the O(√T log T) upper and two-concept square-root lower. Section 6 explicitly asks whether the agnostic polylogarithmic gap can be closed. Their §4 Definition 4.3 uses "embedded" level trees with intervening observations; the game here instead uses every projected tree with all complete witnesses as proposals, irrespective of how those witnesses label skipped or trailing positions. This and the closed-rank dichotomy and common measurable rank compiler are new proof ingredients. We do not claim new qualitative tree characterizations or lower rates already given there.
* [Hanneke–Raman–Shaeiri–Subedi, Multiclass Transductive Online Learning, arXiv:2411.01634, NeurIPS 2024](https://arxiv.org/abs/2411.01634), fixed-horizon ordered dimension and preexisting agnostic bound with logarithmic overhead. [A Trichotomy for List Transductive Online Learning, ICML 2025](https://proceedings.mlr.press/v267/hanneke25b.html) generalizes the fixed-order dimension to lists.
* [Ashkezari–Ben-David, Optimal Multiclass Online Regret with Arbitrary Label Spaces, arXiv:2610.32339v1, October 2026](https://arxiv.org/abs/2610.32339) treats the ordinary adversary-controlled context game and ordinary Littlestone dimension. We do not claim its finite rank theorem.
* Exact already-public finite known-order theorem: [Adversary-directed list learning: sharp, capacity-independent minimax rates, §7, commit 1e6d3a98325cda882aa17563194c25b4e4a9eec5](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/1e6d3a98325cda882aa17563194c25b4e4a9eec5/results/sharp-adversary-directed-list-learning-all-capacity/README.md#7-fixed-order-transductive-dimension-exact-agnostic-frontier-and-the-deterministic-list-size-obstruction). Its §7 explicitly uses the actual inherited fixed order on distinct indexed occurrences, allows repeated instances and arbitrary labels, and obtains the square-root bound quoted in §5. This is an external dependency of our new universal-rate upper, not re-proved in this source.

Targeted direct searches on 2026-12-30 for indifferent LCLL closed/counted finite rank decompositions, universal transductive log-free agnostic regret and Borel uniformization found no equal-scope post-May primary theorem through current December 2026. A separate withdrawn August manuscript on a single hidden-label finite population concerns a different batch transductive model and is not an antecedent of this online result. No stochastic-process, censored-feedback, uncountable-instance or uncountable-label, computational efficiency, or hardware claim is added.
