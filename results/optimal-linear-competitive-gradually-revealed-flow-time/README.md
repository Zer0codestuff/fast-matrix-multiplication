# Optimal linear competitive ratio for flow time with gradually revealed operations

**Theorem candidate.** In the standard integer-time, single-machine, preemptive operation-flow-time model of Lindermayr, Schäfer, Schlöter and Stougie (ESA 2026), a deterministic online algorithm is **676m-competitive**, where each job has at most m operations and m need not be known to the algorithm. The bound holds even pointwise for the number of unfinished jobs. Together with their randomized Omega(m) lower bound, this resolves the explicit asymptotic question in their published Section 6. The online algorithm is their existing full/partial stack algorithm; the new contribution is a different analysis. No speed augmentation, machine prediction, distribution assumption, hardware timing, or claim about LLM serving, cache or pipeline is involved.

## 1. Exact model, algorithm, and prior art

A finite set of jobs has nonnegative integer release times and positive integer total processing times. A job consists of at most m consecutive operations of nonnegative integer sizes; the scheduler is told the size of the first operation on release and the next size only when the current operation finishes. Zero-sized operations are consumed immediately; they may be omitted from the following physical processing trace without using any advance information. One unit of one job can be processed per integer interval [t,t+1). The total flow time is the sum over times t of the number of jobs alive just after arrivals and zero processing at t, before the unit of actual processing at t. An offline optimum knows all sizes at release and can be taken work-conserving.

Write the class of positive operation length p as floor(log2 p). For analysis, define a chunk to start at the first positive operation of a job and then at every strict new record class. It ends just before the next record, or at job completion. Its class is the first operation's class. Original chunk classes of each job strictly increase; all operations within a chunk of class k are smaller than 2^(k+1). Online the current chunk's class is known exactly, and its end is discovered when processing reveals a higher-class operation or job completion. This is precisely the chunk structure of ESA26 Section 5.

The published algorithm maintains a full queue F of untouched active chunks, ordered by class, then by the revealed first-operation size, then by a fixed job identifier. It maintains a stack of partial chunks P. On arrival of a job or discovery of a new chunk, enter its current chunk into F. At each tick with an active job, if the stack is empty, move the first full chunk onto it. Otherwise, when |F| >= |J|/4 and the minimum full class is strictly below the current stack top's class, push the first full chunk; otherwise do not push. Here J is the set of active chunks (equivalently jobs). Then process the top for one unit. If its chunk completes, pop it; if its job continues, queue the new chunk in F. At most one push occurs per tick because the pushed chunk has minimum full class and a subsequent push would need strictly smaller class. Each pushed chunk receives a unit immediately. Stack classes strictly decrease from bottom to top. This is the original algorithm, not a new scheduling heuristic.

The primary comparator is the published paper, [ESA 2026, Article 128](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.128/LIPIcs.ESA.2026.128.html), DOI [10.4230/LIPIcs.ESA.2026.128](https://doi.org/10.4230/LIPIcs.ESA.2026.128), and its full arXiv version [2602.12716v1](https://arxiv.org/abs/2602.12716), [HTML](https://arxiv.org/html/2602.12716v1). Their Theorems 1 and 3 prove O(m^2) and the finer O(m1*m2) bounds; Section 6 of the published version expressly asks for O(m). Appendix A proves the randomized Omega(m) lower bound even for restricted instances. The class stack and excess-dual framework are due to those authors and the robust flow-time scheduling framework they cite (Gupta et al., SODA26). We do not claim a new online algorithm or novelty for those ingredients. The new proof uses job-coupled rather than chunk-coupled dual charges, restricted to activated chunks, and a trace-preserving effective-label argument with an explicit one-tail loss; the proof below does not require the reduced-instance lemma of the preprint.

Current direct prior search, Dec 29 2026: the proceedings still state the O(m) question. Searches for "gradually revealed jobs" / "operation flow time scheduling" / recent O(m) algorithms and Dec26 preprints did not identify an equal-scope answer. The recent nonclairvoyant results [2612.39076](https://arxiv.org/abs/2612.39076) and [2612.44681](https://arxiv.org/abs/2612.44681) concern other information/speed models, not this known-current-operation model. The scope is a standard abstract scheduling theorem, not an actual system workload or performance evaluation.

## 2. Analysis-only effective labels; stack invariants

Fix one integer snapshot tau with J(tau) nonempty, **after** release/activation events at tau and **before** the push and processing at tau. All subsequent analysis uses only processing at t < tau. Let C be the set of original chunks that have become active by tau, including completed chunks and current chunks, but not future not-yet-active chunks. Let rho_c be the actual activation time in the online trace. Retain the original boundaries, identifiers, times and stack/queue membership throughout this proof. For each c in C let k_c be its original class. Only for full current chunks c at tau (therefore never processed), define

    K_c = min(k_c, max({0} union { k(t) : rho_c <= t < tau and the machine processes at t })),

where k(t) is the original class of the actually processed chunk. For every other chunk put K_c=k_c. For an operation of original size p inside a full current c, give it analysis volume min(p,2^(K_c+1)-1); for all other chunks keep actual volumes. Let P_c be the sum of operation volumes in c. Thus each retained chunk contains at most m operations and

    2^K_c <= P_c < (#operations in c)*2^(K_c+1),

all analyzed volumes are no larger than the original physical volumes, and every processed chunk retains its physical class and volume. A lowered final full chunk may have class below its preceding completed chunk. This is allowed: these are *effective labels on a fixed trace*, not a claim that the instance after shrinking sizes has the same chunk partition.

**Stack lemma.** The trace for t<tau is a valid execution of the described stack/queue scheduling discipline if the original labels of never-processed chunks are replaced by K_c, with any tie breaking that chooses the observed actual push. In particular (a) stack labels are strictly decreasing from bottom to top, (b) |F(tau)| >= |J(tau)|/4-1, and (c) at a processing tick with actual processed class h, if another active chunk has effective class <h, then there cannot be a third active chunk with effective class <=h.

Proof. Only never-pushed full chunks can have changed labels. If such a chunk's label genuinely decreases, the new label is at least the class processed at every tick during its active lifetime before tau. Consequently it cannot have a label smaller than the actually selected full chunk when a push occurs; if there is no push, it cannot turn a formerly false strict-class test into a true one. Full counts are unchanged. Stack entries never change labels, and the algorithm can choose any minimum full label in the abstract discipline. This proves validity, without assuming the original numeric tie breaker survives the analysis cap. The stack order follows from the strict push test. Initially F=J; arrivals increase both counts, pushes are allowed only while F>=J/4 and subtract one from F, completion reduces J, and a continuing popped job returns to F. Thus (b) holds at each snapshot, before or after a push.

For (c), let c be the processed top of class h at t. All other active chunks of label <=h must be full since other stack entries have larger label. If x is full with label <h, the push test failed because F<J/4 (a push at t would select the minimum full label and then process it). Since F>=1, the stack has at least two elements. Let d be the stack element immediately below c and let u be its push time. At u just before its push F0>=J0/4. The element d remains in the stack through t, so all then-present chunks other than d remain alive: older stack elements cannot be popped past d, and any other full chunk was of label >=K_d at u and hence cannot be pushed above d. The active chunks at t not present before this push are precisely the new surviving chunks; write their number as a. Among these a chunks only c is partial, because d is immediately below c. In particular, if another full chunk y distinct from x has label <=h, then c,x,y all have label <K_d and therefore were not present at u before the push. Thus a>=3, J=J0+a and F=F0-1+(a-1). This implies F>=J0/4+a-2>=J/4, a contradiction. This argument uses constant effective chunk labels on their actual lifetimes, not monotonicity within a job. QED.

## 3. Two exact excess witnesses with one possible dropped tail

For each class k>=0 set F_k to the full chunks at tau with K_c=k, f_k=|F_k|, and W_<k, W_<=k to the total analyzed volumes of full current chunks of the indicated classes. Call k occupied if f_k>0. For a finite subset S of C let

    e(S) = max(0, sum_{c in S} P_c - (tau - min_{c in S} r_{job(c)})),

where r_j is the **original job release time**; e(empty)=0. We never replace this release by online activation time.

For the strict threshold k>=1, let s be the last tick t<tau that was idle or processed class >=k, using s=-1 if no such tick exists. Let S_<k consist of the chunks in C of effective class <k whose original job was released after s. Define S_<0=empty. For the weak threshold k>=0 define s analogously using idle or processed class >k, and let S_<=k contain class <=k chunks in C whose jobs were released after this s. Each tick of [s+1,tau) is busy at the permitted processing class. The default 0 in the cap handles arrivals at tau; no strict threshold 0 argument is needed.

**Strict excess.** For occupied k>=1,

    e(S_<k) >= W_<k - P_d,

where d is either absent (P_d=0) or **one** full current chunk of effective class <k. In particular, among all lower full chunks at most one is excluded in this volume bound. Proof: if s is idle or -1, all suffix work and all lower full chunks come from jobs released after s. Otherwise the processed class at s is h>=k. A full chunk c with K_c=k at tau must already be active at s: otherwise the actual processing classes after its activation are all <k and the cap (even with default 0) would force K_c<k. It was never processed, thus full at s and not the processed chunk. The stack lemma (c) excludes all active effective classes <k at s.

Every chunk actually processed during (s,tau) is unchanged and of original class <k. If its job was released on or before s, its then-current chunk at s would be at most that class by the strict increase of ORIGINAL chunk classes, and would be unchanged because it is processed either then or later. This would give an active class <k at s, impossible. Hence all suffix work belongs to S_<k.

Now consider a full current chunk d with K_d<k of a job released at or before s. It cannot itself be active at s, since then it would be an active lower effective class. If its job's chunk at s had original class <k, that chunk would have to be processed in order to reach d, hence unchanged and again a contradiction. Otherwise the at-s chunk's class is >=k; it must finish during the tick at s, since there is no such processing afterwards. Any later original chunk has strictly greater original class and so cannot be processed at all after s. Thus d is the immediately following, unstarted chunk activated at s+1, possible for only the one job processed at s. This is the only possible old dropped tail. It has zero suffix work. Every other lower full chunk lies in S_<k. All selected jobs are released at least s+1, so their available original release interval before tau is at most tau-s-1 ticks. Their selected volume includes all that suffix work plus the complete untouched volumes of the selected full chunks. Their excess is at least the latter sum. QED.

**Weak excess.** For every occupied k>=0,

    e(S_<=k) >= W_<=k - 2m*2^(k+1).

Proof: the idle/-1 case is immediate as above. Otherwise at s the processed class is >k, and the stack lemma permits at most one active class <=k. As in the preceding proof, any job released no later than s whose chunk is actually processed later at class <=k must be that one old low job j. A full current chunk of effective class <=k released no later than s either belongs to this same job, or belongs to the job whose high chunk completes at s and whose immediately following chunk is the unstarted dropped tail. There is at most one latter job and no suffix work for it. To verify the dichotomy, inspect its at-s chunk: if d is already active then its effective class is <=k; if a predecessor was active and processed to reach d, its label is unchanged, and if >k then it must finish at s and no subsequent >k chunk can run. For old job j, the total of its suffix work and any omitted untouched full volume is at most m*2^(k+1): no double counting occurs since the full chunk is untouched and the job has at most m operations, each counted volume lies below 2^(k+1). The possible additional old dropped tail contributes less than m*2^(k+1). All remaining suffix work belongs to S_<=k and all remaining full chunks' volumes are untouched in it. The selected original release interval contains at most tau-s-1 ticks; subtract the at most 2m*2^(k+1) combined omitted work and untouched volume to obtain the displayed inequality. QED.

The explicit dropped-tail cases are why no modified-instance monotonicity assumption is needed. The proofs use strictly increasing ORIGINAL classes only for chunks that actually execute. The effective class of the final unstarted chunk can be lower, including below the class of its own predecessor.

## 4. Job-coupled excess certificate, O(m) total charge

For a subset S of C and original job j write P_j(S)=sum_{c in S,job(c)=j} P_c. Fix any offline schedule and let U be its unfinished jobs at tau (arrivals at tau included). Each completed job's actual processing includes the whole volume of all its selected chunks, and it cannot do that before its original release. Therefore

    sum_{j in U} min(P_j(S),e(S)) >= e(S).                      (1)

Indeed, the completed selected volume is at most tau-min release, so the unfinished selected volume sums to at least e; truncating nonnegative summands at e preserves this inequality. This is the ordinary cover constraint written directly for **jobs**, not separate alive chunks. Future chunks not yet activated online have been deliberately omitted everywhere.

For each occupied k attach one nonnegative multiplier to an excess constraint (keep the constraint copies indexed by k even when sets happen to coincide):

* Dense class f_k >= 8m: use S_<=k with multiplier 2^(-k).
* Sparse class 0 < f_k < 8m with e(S_<k)>0: use S_<k with multiplier f_k/e(S_<k).
* Other classes: zero.

The dense excess bound gives e(S_<=k)*2^(-k) >= f_k-4m >= f_k/2. Every positive sparse term contributes f_k exactly. If occupied sparse k has zero strict excess, at most one full chunk can exist in all smaller classes, because the strict bound loses at most one positive-volume target. This statement also holds at k=0. Thus at most the first two occupied classes can be zero sparse; together their sizes are <16m. We get

    sum_S e(S)y_S >= (|F(tau)|-16m)/2.                        (2)

**Crucial jobwise bound.** For each job j let K be the maximum effective class of its ever-activated chunks in C; if none, its load is zero. Let p=sum_{c in C,job(c)=j}P_c. Then p <= 2m*2^K, since there are at most m operations in total. If j occurs in a selected S_<k (respectively S_<=k), its release is after the last idle or processing tick of class >=k (respectively >k). Every processed chunk of this job by tau therefore has class <k (respectively <=k), and a current full chunk's effective label is bounded by the maximum processed class after its activation with the default 0. Hence K<k for positive strict thresholds, and K<=k for weak ones. This is a joint condition on **all** its activated chunks: it would be false if future unseen chunks were left in the constraint sets. In particular, the load of j from all dense multipliers is at most

    p sum_{k>=K} 2^(-k) <= 4m.                              (3)

For sparse multipliers that contain j, group their indices by 2^ell <= f_k < 2^(ell+1). There are ell=0,...,L=floor(log2(8m-1)); group sizes can be zero. In a nonempty group let k_1<...<k_b list its indices. The load at each k_i is at most 2^(ell+1) min(1,p/e(S_<k_i)). The first two terms are at most 2^(ell+2) in total. For i>=3, the strict excess loses at most one full chunk from the entire lower collection, so at least one of the *two distinct classes* k_{i-2},k_{i-1} survives intact. Both contain >=2^ell full chunks, each of volume at least 2^its_class, hence

    e(S_<k_i) >= 2^ell 2^k_{i-2}.

The remaining group load is at most 2p sum_{i>=3}2^(-k_{i-2}) <=4p 2^(-k_1). The first indices of nonempty groups are distinct and at least K+1. Consequently the load over all sparse groups is bounded by

    sum_{ell=0}^L 2^(ell+2) + 4p sum_{k>=K+1} 2^(-k)
      < 64m+4p*2^(-K) <= 72m.                              (4)

Combining (3)-(4), each job j has load

    sum_S y_S min(P_j(S),e(S)) <= 76m.

Sum (1) with these nonnegative weights and use (2). For any offline schedule with alive set U,

    (|F(tau)|-16m)/2 <= 76m |U|,
    |J(tau)| <= 4|F(tau)|+4 <= 608m |U|+64m+4.

Choose the work-conserving offline optimum. If the online schedule has any alive job at tau, this optimum has at least one: both are work-conserving on identical released total job volumes, so their aggregate unfinished work is the same at every snapshot. Thus J(tau) <= 676m |U| (and the empty case is trivial). Sum over tau to obtain the claim. Constants are explicit guards, not claimed sharp. The main new ingredient is that capacity is charged to original jobs only above their entire **actually activated** maximum class, avoiding the separate worst case product of maximum chunk size and maximum number of chunks. The one-tail repair permits this without assuming actual execution is preserved on a changed instance.

## 5. Scope and reproducibility

This gives the exact asymptotic order of the best competitive ratio, Theta(m), not the exact leading coefficient. The lower bound is the credited primary result (not re-proved here). The algorithm does not know m; m occurs only in the analytical multipliers and bound. It uses no actual LLM trace, hardware, parallel graph, allocation, or numerical solver. All sizes and release times are integer as in the direct primary model. Any rational instance reduces by common scaling to integers, but the theorem here is not a continuous-time event-implementation claim. Exact verification fixtures accompanying this proof check physical per-tick operation revelations, stack invariants, the effective-label trace, strict/weak excess including dropped tails, jobwise cover and dual loads, and comparison with exact integer SRPT on literal full jobs. They are regression controls; the uniform proof is Sections 1–4.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 4,926,060 exact controls/counters; these finite checks supplement the proof. Credit also Gupta, Kaplan, Lindermayr, Schlöter and Yingchareonthawornchai, [Better Late Than Never](https://arxiv.org/abs/2609.07402), for effective classes/LP reasoning in a different online-estimate model. The new mechanism here is the original-job coupled activated-chunk excess and dropped-tail analysis; no novelty is claimed for effective LPs in general.
