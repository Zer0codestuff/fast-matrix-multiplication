# The same sharp exponent against randomized oblivious updates

This is a new extension of the original adaptive theorem in README.md; that proof, verifier and evidence are retained literally. The original paper's statement that it does not assert an oblivious lower describes its original adaptive construction. This extension supplies a different probabilistic construction with an oblivious tape.

**Theorem.** For every fixed k>=2 and p>=k write r=floor(p/k), s=p-kr. The exact randomized minimax expected amortized recourse against oblivious sequences of vertex insertions and deletions of promised k-colorable graphs is

    Theta_{k,p}(N^(1/r)).

This agrees with the adaptive and deterministic frontier of README.md. The lower still uses only block graphs (forests if k=2), clique number at most k, bounded component diameter and degree O_{k,p}(q) for population Theta_{k,p}(q^r). It holds on an **oblivious distribution of physical update tapes**, generating a fixed tape without observing any output whatsoever. For any randomized online coloring policy the expected recourse on that distribution is Omega_{k,p}(N^(1/r)) amortized. Averaging proves a fixed tape for each policy, independent of its realized random coins. Unlike the depth-two interval-forest fixed-tape lower, we do not claim a pathwise universal tape against an offline clairvoyant policy. Here the online algorithm knows the tape distribution if it wants, but not the future realized samples. All update counts depend only on public parameters, not on samples or colors.

The deterministic upper from README.md applies unchanged, including mixed edge/vertex updates with the usual logical endpoint relocation. Thus the same exact frontier holds for the full mixed model as well (not for edge-only updates). The extension does not alter the original scope about unrestricted computation/static coloring, no actual hardware measurement, or the fixed k,p constants.

The new idea is to turn each block into a **schedule-defined probability measure on actual vertex identities** which is guaranteed to have many heavy colors, not any prescribed heavy colors. This makes it possible to choose representatives from unknown palettes without inspecting colors. We use a fixed periodic hierarchy of resets, and charge bad bank lifetimes instead of reacting to palette changes. The schedule can be generated completely offline without interacting with the coloring algorithm.

## 1. Parameters, block sampling measures and fixed structural schedule

Use the notation of README.md. Level 1 consists of permanent disjoint K_k cliques. Define the probability measure mu of each base block as uniform on its k vertex identities. Whenever that block is live and properly colored, it has k different labels with mu mass exactly alpha_1=1/k each. The measure depends on identities alone.

For each level j=2,...,r, inductively let

    b=(j-1)k,
    eta_j=alpha_(j-1)/(2p),
    C_j=ceil(4/eta_j),
    L_j=C_j q,
    alpha_j=min(1/(2k), 1/(2 C_j)).

Here q is a large integer to be chosen. The top attack has b=kr, eta_top=alpha_r/(2p), C_top=ceil(4/eta_top), L_top=C_top q. All parameters other than q depend only on k,p.

Choose an integer A>=max(16 k p, 2k max_j C_j, 2k C_top). Set T_r=Aq, T_{j-1}=Aq T_j. For r=1 these are just the permanent clique bank. By construction k L_j T_j<=T_{j-1}/2, and (s+1)L_top<=T_r/2. Set delta=1/8 and choose epsilon<=delta/(100(r+1)); take q so large (depending only on k,p) that for every creation-level j, and for top, the probability estimate in Section 2 is at most epsilon. All these are explicit finite constants, although no useful dependence on variable palette p is asserted.

### Fixed parent construction with independent sampling

In a fresh level j bank, maintain the list of unused lower-block identities in the existing level j-1 bank. Build T_j parent blocks consecutively. At the start of a parent's construction choose a uniformly random ordered sample of k L_j distinct unused child blocks (equivalently reveal the next such segment of a random permutation of the unused pool). Separate the sample into k lists of length L_j, one per new center. Independently sample one vertex of each selected child from that child's schedule-defined probability measure mu. Remove these children from the unused pool. Reserve the resulting k lists of representative vertex identities before inserting any of the parent's centers. No use is made of the displayed colors in choosing children or representatives.

Construct the k-clique of new centers one vertex at a time exactly as in the adaptive proof: each new center meets each of its allocated L_j representative vertices by a bridge, and all earlier centers of that same parent. The full parent includes all those child blocks and its own center clique. Define its measure mu to be a half-weight uniform distribution on the k new center identities and a half-weight uniform distribution on the complete list of k L_j representative identities. In particular all these identities are actual live vertices, each representative is from a distinct child block, and centers and representatives are disjoint. Both this measure and the entire graph topology are determined by earlier tape randomness and chosen child/representative identities, not the output labels. At every selection the remaining lower pool contains at least T_{j-1}/2 child blocks.

At the top, sample (s+1)L_top distinct top blocks uniformly, grouped by the s+1 new centers, and one representative from each by its mu. Insert the top clique and its bridges to those reps consecutively, then delete it in reverse order. Every top attempt uses exactly 2(s+1) actual vertex updates. All top choices are fresh independent samples conditional on the structural tape prefix.

### Fixed generation clocks

At the outset insert the permanent T_1 base cliques and construct banks j=2,...,r in increasing order. Run M top attempts, numbered t=0,...,M-1. Immediately before attempt t>0, if some T_j for j>=2 divides t, reset exactly the suffix beginning at the smallest such j. Delete all the center vertices of banks j,...,r in decreasing level order, then construct fresh banks j,...,r in increasing level order. Any previously completed top attempt has already deleted its temporary centers. No other resets are used. This is a fixed counter schedule, independent of validity flags or colors (even the validity flags below are solely mathematical analysis). Each generation of a level j>=2 bank is used for exactly T_j nominal top attempts before being erased if M is a multiple of T_2; choose such an M (if r=1 there are no reset clocks). A shorter final prefix is harmless. Lower banks never change geometry during a higher generation. Every child representative of a live block therefore remains a live identity until that block is discarded. All structural operations are ordinary vertex additions/deletions, with the same block-graph guarantee as before. This construction can be performed in its entirety in advance: each draw uses only existing block identities and their already defined measure; it does not require the algorithm to be run at all.

There are exactly M/T_j generations of each bank j>=2 for those complete periods. The total number of physical updates is deterministic, bounded by

    k T_1 + 2k sum_{j=2}^r T_j (M/T_j) + 2(s+1) M
      = O_{k,p}(q^r+M).

The population is at most k sum_j T_j+k=Theta_{k,p}(q^r), as in the adaptive construction.

## 2. A finite sampling lemma with the correct conditioning

Fix any deterministic online coloring policy; randomized policies can be treated by conditioning on their private coins, independent of the tape. At a selection snapshot, all past graph updates, used structural random choices and the learner's current displayed colors can be conditioned on. The unexposed suffix of each structural random permutation is still uniform on the unused block identities, and fresh rep samples are independent given their children. Sampling from a measure mu is a finite rational choice depending only on the already constructed geometry, never on the colors. Thus no adaptive adversary is being hidden in this conditioning.

The lemma concerns a pool of child blocks with probability measures, at least a fraction 3/4 of which each have at least b distinct labels of measure >=alpha (at the selection snapshot). All displayed labels together number at most p. Choose b such heavy labels in each qualifying child for analysis. For any set of b-1 labels, at least one of the chosen labels of each qualifying child lies outside that set. Therefore, ranking labels by fraction of child blocks in whose chosen set they occur, the b-th largest frequency is at least 3/(4p). Indeed the sum of all frequencies outside the b-1 most frequent is >=3/4, distributed among at most p other labels. Each of the b most frequent labels consequently has *average mu mass* >=3 alpha/(4p)>=eta=alpha/(2p). Choose that b-element set S in the analysis, not the sampling procedure.

Consider one of the center lists: L=C q child blocks sampled uniformly without replacement from the pool, one vertex from each according to its measure, with independent vertex choices conditional on those children. For any fixed label l in this S let X denote the count of sampled representatives displaying l at the selection snapshot. If the pool contains m blocks of individual masses z_i=mu_i(l), let zbar=(sum_i z_i)/m. Every sample position has expected indicator zbar>=eta. For two distinct positions their covariance is exactly

    [((sum z_i)^2-sum z_i^2)/(m(m-1))] - zbar^2
       = - [(sum (z_i-zbar)^2)/m]/(m-1) <= 0

when m>=2; with a single position no pair covariance is needed. This uses independence of vertex samples conditional on distinct chosen blocks; it does NOT assume child sampling with replacement. Consequently E X>=eta L>=4q for our choice C=ceil(4/eta), and Var(X)<=L. Chebyshev gives

    P(X<2q) <= 4/(eta^2 L).

Even though different center lists also use different child blocks, each marginal is a uniform sample of L distinct children from the same pool. Union bounding over at most kp center-label tests proves: except with conditional probability at most

    4kp/(eta^2 C q) <= epsilon,

every new center has at least 2q representatives displaying every one of the SAME b labels S at the selection snapshot. The q constant threshold in Section 1 ensured this for all parameter levels. There is no assumption of independence between tests, between successive top attempts, or between the learner's earlier displayed color choices and its later choices.

In a parent creation, if at most delta T_{j-1} lower blocks are invalid in the complete lower bank at the choice moment, then at most delta T_{j-1} of the unused blocks are invalid. At least T_{j-1}/2 remain unused, so the invalid fraction of the unused pool is <=2delta=1/4. The lemma applies when valid blocks satisfy the heavy-label property below. For top attempts the entire pool is sampled, so the property applies whenever the top bank has invalid fraction <delta.

## 3. Validity, random failures and literal cost certificates

Validity is defined only for the proof. It makes no structural changes to the tape.

At the start of constructing a level-j>=2 block, use the actual colors at the selection snapshot. A sample is good if there is a b-element set S such that each of its k center lists contains at least 2q recorded reps displaying EACH label l in S at that snapshot. We may choose any witnessing such set analytically. Otherwise declare it a failed-birth block at completion, invalid for the rest of the generation. The procedure does NOT check this property, reselect representatives, abort a construction, or repair a block in response to colors. The shape and length of all updates are unchanged.

For a good-sample block, track the actual recoloring events on its recorded representative identities since the selection snapshot. Once their accumulated actual recourse reaches q, mark the block cost-invalid for the rest of that generation, at birth if that already happened during construction. (Select a first q such events when charging.) Otherwise, for every l in S and every center's list, at least q representatives still display l: initially there were >=2q, and fewer than q actual recoloring events have occurred on ALL its reps. Each center therefore avoids every label of S. Its k centers, being a clique, use k distinct other labels, possibly different ones over time. In the block's measure mu, each l in S has mass at least kq/(2 k L_j)=1/(2 C_j), and each of the k other labels on its centers has mass at least 1/(2k). Thus every completed valid block at every subsequent snapshot has at least b+k=jk distinct current labels of mu mass at least alpha_j. This is exactly the induction hypothesis used in Section 2. The particular heavy label set can vary; the measure does not.

A failed-birth block is classified one of two ways for the analysis: **random-failed** if the complete child bank at its selection snapshot had invalid fraction less than delta, and **inherited-failed** otherwise. This label is assigned permanently at birth and is not changed if the child bank later degrades. If a parent sample is good even when its child bank is bad, use the usual good-sample validity rule above. The sampling lemma shows that at every parent selection with the good child-bank fraction, the conditional probability of a random-failed birth is at most epsilon. It applies also when earlier blocks in the current growing bank have already failed. This induction is not circular: the assumption used at level j is the heavy-label guarantee of already completed lower valid blocks, and the resulting guarantee concerns only the current level.

Within a level-j generation, different blocks choose disjoint child collections and at most one actual representative identity per selected child. Across generations at the same level, selection-to-charged-event windows are disjoint because each old generation is erased before a new selection. Every representative used in a block remains alive throughout its certificate window and its cost charge, since structural resets retire all higher geometry before any child geometry. Thus the q-event charges for the cost-invalids at a fixed level are disjoint actual recoloring events; across levels each event is used at most r-1 times. Write H_cost for the total number of cost-invalid blocks across all their generations. Pathwise,

    q H_cost <= (r-1) R_actual.                          (1)

No event is counted merely because a vertex is deleted or a failed random sample occurs. If there are multiple recolorings of the same surviving rep at distinct updates, these are distinct actual events and may be charged. An inherited child failure cannot itself consume q coins without actual rep recourse.

## 4. Bounding the number of unhelpful top attempts

A complete bank generation is called bad at a snapshot if it has at least delta T_j invalid blocks. This property is monotone within a generation. The permanent level-1 bank is never bad. All banks are complete whenever a top attempt begins. Mark that attempt good if all complete banks are nonbad at its selection snapshot.

At the start of a bad attempt, let j be the *lowest* bad level. Its child bank j-1 is not bad then, and has not been bad at ANY earlier selection during this generation of j: the child generation remains the same throughout j's lifetime, and the child's bad flag is monotone. Thus no failed-birth blocks in j could have been inherited-failed because of a bad child bank. At least delta T_j of its blocks are invalid, all cost-invalid or random-failed. Either at least delta T_j/2 blocks of that generation have become cost-invalid by this attempt, or at least delta T_j/2 are random-failed. In the first case charge this bad attempt to the cost-invalid generation; in the second to the random-failed generation.

Every generation of level j serves exactly T_j top attempts, irrespective of how quickly it becomes bad. Counting the whole generation as an upper bound even for a single bad attempt gives the pathwise inequality

    number of cost-charged bad attempts
       <= (2/delta) H_cost
       <= [2(r-1)/(delta q)] R_actual.                    (2)

The count can be bounded by summing across all generation indices even though each bad attempt was assigned to only one lowest level.

For the other charge, fix level j>=2 and any one of its generations. Every one of its T_j parent sample choices has conditional probability <=epsilon of a random-failed birth: conditional on the prior history, either the lower bank is bad (and it cannot become a random-failed birth by definition), or Section 2 applies. Thus the expected number of random-failed blocks in that generation is at most epsilon T_j. Markov's inequality bounds the probability of at least delta T_j/2 such failures by 2 epsilon/delta, regardless of their dependence. There are exactly M/T_j generations at this level. Each contributes at most T_j charged attempts, so the expected total number of random-charged bad attempts across all levels is at most

    [2(r-1) epsilon/delta] M <= M/50.                    (3)

The classification at the lowest bad level is essential: it rules out a large population being inherited-failed because a lower bank was already bad. We do not assume randomness prevents all deviations, or that different generations are independent.

Write G for the random number of good top attempts. Since every bad attempt is classified by (2) or (3), we have

    E G >= (49/50) M - [2(r-1)/(delta q)] E R_actual.     (4)

When r=1 there are no bad generations and G=M deterministically.

## 5. A good top attempt pays with constant conditional probability

At the selection snapshot of a good top attempt, the top pool has valid fraction >1-delta. Each valid block has at least b=kr colors of mass >=alpha_r. The sampling lemma with eta_top,L_top and the s+1<=k center lists implies, with conditional probability at least 1-epsilon, that there is a common b-label set S whose every label occurs on at least 2q selected representatives for EACH center. This event is defined using the actual displayed colors before drawing the representative samples. The samples are fresh ex ante random choices, so the conditional guarantee holds even against an algorithm that observes every earlier graph and color.

If this event holds but fewer than q actual recolorings of the selected reps occur during those s+1 physical insertions, every top center has adjacent reps still displaying each label of S, so all s+1 centers avoid S. The labels of S remain in actual use on some representatives. Since p=b+s and the top centers are a clique of size s+1, the coloring is impossible. Thus at least q actual surviving representative recolorings were incurred over this top insertion window. Representatives have independent *sampling choices*, but the recoloring argument requires no independence of the algorithm's decisions, nor an assumed stochastic coloring behavior. The good-at-start event, unlike the good-sample event, is measurable before the fresh samples are drawn. Even if a lower bank becomes bad during the attempt, the recorded representatives remain live and the certificate still holds.

The insertion windows of the M top attempts are disjoint in time. Conditional expectation and linearity, with (4), give

    E R_actual >= q(1-epsilon) E G
               >= q(1-epsilon)(49/50) M
                    - [2(r-1)(1-epsilon)/delta] E R_actual.

Rearranging yields E R_actual>=c_{k,p} q M, where c_{k,p}>0. This proof includes deterministic or randomized learner policies; conditioning on the learner randomness at the outset and then averaging is legitimate because every structural random choice is independent of those coins.

Since physical update count is bounded by O_{k,p}(q^r+M) and fixed before sampling, choose arbitrarily large M (complete T_2 periods for r>=2, or any M for r=1), making initialization negligible. Then on this distribution expected amortized recourse is Omega_{k,p}(q), and one fixed tape in the distribution's finite support has at least that expected recourse for the policy in question. No choice in that tape depends on its realized random colors. Taking q of order N^(1/r) under the population cap proves the theorem, with deterministic matching upper from the original packet. This establishes the sharp equality of the deterministic/adaptive/randomized-oblivious exponents throughout the general vertex/mixed model. It does not erase the strict adversary separation proved for the much narrower class of interval forests.

## 6. Reproduction and comparators

The new exact fixture tests independence and the variance identity for sampling distinct blocks and rational representative choices, the heavy-label frequency bound, the empirical-free exact classification and probability ledger, literal random structural sample schedules, actual recoloring certificates and block-graph propriety, fixed generation clocks and reset sizes, and the final expectation coefficient inequality. The original adaptive/upper fixtures remain literal. Direct December 2026 primary searches repeated after this extension reveal the same Barba et al. mixed-model tradeoff, distinct edge-only forest lower, and special interval/sparse models discussed in README.md, not the random/oblivious fixed-palette law. The structural randomness is ordinary sampling from finite records in an abstract combinatorial game, not a real dataset, inference/learning model, or practical sampling/kernel implementation.

This extension is theoretical expected recourse with no actual measured performance or edge-only lower claim. Finite exact fixtures are reproducibility controls for the identities and mechanisms, not a replacement for the general proof.
