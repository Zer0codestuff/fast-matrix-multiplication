# The adaptive Boolean product lower bounds survive global Hamming error

24 December 2026. Companion to [CLASSICAL.md](CLASSICAL.md) and [QUANTUM.md](QUANTUM.md). The square query-space lower bounds survive a fixed positive Hamming error fraction, with arbitrary adaptive output order.

## 0. Claim and primary comparison

In the same raw Boolean-entry query model, require the algorithm to write each of the n² output coordinates once in arbitrary adaptive order. It may now output an approximate Boolean product C', with Hamming distance at most epsilon n² from the exact AND-OR product with probability at least 2/3 on each input. There is an absolute epsilon_0>0 such that for every 0<=epsilon<=epsilon_0,

    classical: T >= Omega(n²),   T V >= Omega(n⁶),
    quantum:   T >= Omega(n²),   T³ V >= Omega(n^10).

Peak bounds follow using V<=T(S+C log(2n)). The classical bounds are sharp with the same exact tiled algorithms as before. No matching intermediate-space quantum upper is claimed. The result is not approximate ring arithmetic, output-sensitive sparse approximation, or a bit/gate-time result. It allows mistakes spread arbitrarily among entries and intervals, not a prescribed local error rate.

Fresh primary gate December 24: [BKW SIAM 2026](https://homes.cs.washington.edu/~beame/papers/quantum-matrix.pdf), Theorems 6.5/6.15 and cumulative corollaries 6.13/6.16, require exact answers and output-oblivious ordering. Their [Nov18 selective direct product paper §6](https://arxiv.org/html/2609.26678v3) notes that the fixed-distribution adaptive Boolean lower remains unresolved even for exact output. 2609.40180 Boolean verification, 2610.24518 five-bit approximate functions, 2611.06717 combinatorial arithmetic time, and the 2026 compressed multiplication/robust sparse arithmetic literature address different tasks. ArXiv/GitHub 2025–26 searches found no equal-scope approximate output-adaptive query-space lower. The new proof uses the independently reviewed fixed expander/permutation source and fresh exact constraint estimates from the two base proofs, plus a robust extraction that handles arbitrary distribution of wrong edges. No crypto or ordinary arithmetic exponent claim.

## 1. Base fact in a form useful for approximate outputs

Fix the common hard source with h groups in each orientation, L=floor(n/(2h))>=L_min, balanced permutations and opposite expander. It has at least n²/2 true zero entries with probability >=3/4. The source is independent of the actual algorithm state, output graph and input instance; h is chosen before the run based only on the resource cap.

The two base proofs show the following stronger event estimate before their graph-trimming step. Let a fresh algorithm produce an external outcome specifying a graph of e necessary zero coordinates, all oriented to one exterior side, with per-vertex degree <=h. For any W>=1, require e>=c0 W, with c0 a fixed positive absolute constant. Then the probability that all those indicated coordinates really are zero is <=exp(-c1 W) for q<=c2 L W classical queries or q<=c2 sqrt(L) W quantum queries, for W above a fixed threshold. Constants can depend on c0 but not the graph or choice of outcome. This version allows auxiliary random choices independent of actual input not given to the algorithm.

To check the precise implication, (1) of the common source gives lifted forbidden mass >=alpha e/2 for the selected orientation. The classical enlarged-history switching/Bregman proof bounds this event conditional on each small-disclosure history, failing with probability exp(-c W) by choosing q<=c L W; it never needs the selected graph to be prescribed beforehand. The quantum partial-shuffle noise proof bounds compression of each fixed forbidden graph on the total harmonic low sector by exp(C_M D0-c alpha e/2); choose D0=floor(c' W), control the high sector by q<=c sqrt(L) W, then sum over orthogonal work outcomes. Both arguments directly apply to this form without further thinning the graph. The selected orientation and graph may be deterministic functions of the work outcome and an independent external random seed. No union over the graphs or input-conditioned seed is being asserted.

## 2. Robust extraction from a graph of imperfect zero claims

Let r distinct claimed zeros be given, of which at most delta r are actually false, and put W=min(r,h sqrt(r)). The actual positions of false claims are unknown to the extractor. Form the bipartite graph of the r selected positions. Delete both-high edges with both endpoints degree >2sqrt(r), losing at most r/4. Orient remaining to a low-degree endpoint and choose the larger orientation, containing r0>=3r/8 edges, with each selected vertex degree d_i<=2sqrt(r). All decisions here depend only on claimed coordinates, not correctness.

Set p=min(1,h/(2sqrt(r))). For each chosen vertex i, independently choose a count Z_i=floor(p d_i)+Ber(p d_i-floor(p d_i)) and sample a uniform subset of Z_i distinct incident edges. Then Z_i<=h, every original retained edge has inclusion probability exactly p, the total e=sum Z_i has expectation mu=p r0 between 3W/16 and W, and Var(e)<=mu by independent rounding. (Sampling subsets themselves does not change their counts.) Thus for W above an absolute constant, Chebyshev gives probability >=7/8 that mu/2<=e<=2mu. Bad-edge count B in the sampled graph has expectation <=p delta r <=(8/3)delta mu, regardless of the arrangement of false edges. Markov yields probability >=11/12 that B<=32 delta mu. Both hold simultaneously with probability at least 3/4. On that event

    3W/32 <= e <= 2W,      B <=64 delta e.                        (1)

This uniform marginal construction avoids a degree-biased thinning that might disproportionately retain errors at low-degree vertices.

Take eta=64 delta, sufficiently small (eta<=1/8). Independently retain each sampled edge with probability 1-eta. Conditional on (1), chance every bad edge is removed is eta^B>=eta^(eta e). Conditional on this, good edges are still independent and the probability that at least e/2 are retained is >=1/2: there are >=(1-eta)e good edges, and their expected deletions are <=eta e; Markov gives failure at most eta/(1/2-eta)<=1/3. Hence with probability at least (3/8) exp(-2 eta log(1/eta) W), the final graph has all its edges truly zero, per-vertex degree <=h, fixed orientation, and at least 3W/64 edges. The random extraction uses only claimed indices, even though its guaranteed success is evaluated on actual correctness.

Apply the base fact to the extended external outcome and all retained coordinates. Choose delta>0 so 2 eta log(1/eta)<c1/4 (with the base fact's c0=3/64); enlarge the absolute W threshold to absorb constants. For fresh q<=c2 L W classical or <=c2 sqrt(L) W quantum, the probability of producing >=r distinct zero claims with at most delta r wrong among the first r is at most exp(-c3 W). Indeed on such an outcome, independent random extraction succeeds with the preceding lower probability; the joint extracted all-true event has the base upper exp(-c1 W). Divide the probabilities. This reasoning is valid even when the outcome and actual input are correlated. It uses no union bound over possible error positions or selected output graphs.

## 3. The same cumulative bounds from good intervals

Fix an algorithm cap T and h before input, as in the exact proof. Use tau=L for classical and tau=sqrt(L) for quantum. At each interval of ell query steps beginning with actual S_a state bits, use ordinary state replacement and the fresh robust bound. Union over polynomially many starts, lengths, state size declarations and r thresholds, not output graphs. Outside o(1) probability every interval with at most delta fraction wrong among its distinct zero claims satisfies

    Z <= C[z+z²/h²],          z=u_a+ell/tau,
    u_a=S_a+C log(2n).                                         (2)

The fresh prefix has u_0=C log(2n) since its initial state is independent of the input. The first r zero claims in the robust fact are all Z claims when r=Z. Duplicate or missing coordinate runs are not valid approximations; one write per coordinate is part of the task. For globally valid runs the threshold argument therefore applies to every good interval in its actual chronology.

Choose a run with at least n²/2 true zeros, the promise of at most epsilon n² wrong outputs, and none of the rare-event violations. Such a run exists: pointwise success on the many-zeros input event gives joint probability at least 1/2 before the o(1) exceptional probability. The total zero claims are at least n²/2-epsilon n². Use the same reverse partition as exact proof (latest a with tau u_a<=ell, triangular bound sum u_j>=ell²/(4tau); any remaining prefix has the fresh bound). Call an interval bad if more than delta of its zero claims are false. Total zero claims of all bad intervals together <=epsilon n²/delta, because the total errors across intervals are at most epsilon n². For epsilon<=delta/20, the good intervals contain at least a constant times n² zero claims. Apply (2) to good intervals only, charge their disjoint work and area to total T,V. The fresh-prefix additive O(log² n) occurs at most once and is negligible. Thus

    n² <= C'[T/tau+V/(h² tau)].

This is precisely the exact-output fixed-h bound with altered absolute constants. It remains to justify the compulsory n² query floor under approximate output. With one input equal to the identity, the product is the arbitrary other n×n bit matrix. Let N=n² and take this variable input uniform iid. Classically, after q<cN classical bit queries, unqueried bits still fair independent conditional on the full history, so a guess within epsilon N errors has exponentially small probability for small absolute c,epsilon (binomial tail).

For quantum queries, purify the uniform N-bit input. In the Walsh Fourier basis on this input Hilbert space, a phase query flips at most one coordinate of the frequency label (or none, controlled by the response Walsh basis). Starting with degree0, the state after q queries lies in the span F_q of characters with support size<=q, including arbitrary query-free work states and controlled adaptive histories. Its dimension is D_q=sum_{j<=q} binom(N,j). For any claimed bit string y, the projector P_y on inputs in its Hamming ball of radius floor(epsilon N) satisfies

    ||P_y F_q||² <= tr(P_y F_q)
                   = D_q * sum_{j<=epsilon N} binom(N,j) / 2^N.

The diagonal of F_q is constant D_q/2^N in the computational basis. In particular with q<=cN and epsilon<=epsilon_0 sufficiently small, the right side is exp(-Omega(N)), by the elementary entropy upper bound for binomial partial sums. Summing squared success components over orthogonal outcome projectors yields the same bound without union over y. This contradicts constant pointwise success, proving T>=cN. The actual input model has also fixed identity entries; their queries commute with the unknown input and give no help.

Now optimize h as in the two proofs: for classical choose h=floor(c n³/T) unless T>=c' n³ is already trivial using V>=T; for quantum choose h=floor(c n^5/T²) unless T>=c' n^2.5. Small absolute constants keep h>=1 and L>=L_min throughout, using the just-proved T>=c0 n². Absorb the first term and derive T V>=c n⁶ or T³ V>=c n^10. All constants independent of n, epsilon<=epsilon_0 and the allowed memory. Thus the original exact exponent lower bounds persist at fixed positive global error.

## 4. Replay and scope

The standard-library replay verifies exact rational marginals and count rounding, trimming graph bounds, exact all-errors-removed probabilities on small cases, and exact Fourier/Hamming-ball compression trace counts. The finite controls do not establish the asymptotic exact source or noise lemma in place of their proofs. No cryptographic application, hardware claim or arithmetic exponent change. 
