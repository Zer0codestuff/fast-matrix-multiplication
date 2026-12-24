# Complete cancellation-, accuracy- and writable-state-dependent quantum/classical query frontier for literal sign MM

**24 December 2026.** A complete matched classical and quantum raw-entry query frontier, with arbitrary adaptive output order, literal sign inputs, output-relative Frobenius error, the cancellation promise, peak writable state, and query-boundary cumulative state. This is unconditional in the stated query model, using standard concentration and published quantum tomography. It does not assert a gate-time or hardware speedup. The dense coded adversary and the upper compiler are developed in [the quantum proof](QUANTUM.md); the literal-sign classical lower uses [the classical proof](CLASSICAL.md). These are parts of one theorem. The exact verifiers test finite algebraic identities, not the asymptotic probability conclusions.

## 0. Complete scope and theorem

Same raw immutable bit-entry oracles for actual matrices A of size m by k and B k by l with every entry in {-1,+1}; full numerical classical output written once in arbitrary adaptive order, no readable output array, all accessible writable bits/qubits counted, computation between queries free in query model; N=2+max(m,k,l), all three dimensions positive polynomial aspects. Augmented cumulative query-boundary state U=C+20 t log_2 N, with the same boundary convention and adaptive allocation rules as QUANTUM.md §4. These are query complexity and space constraints, not total circuit gates, arithmetic exponent, physical QRAM runtime or measured hardware performance.

Fix any absolute margin delta0>0 (we may take 0<delta0≤1), and assume cancellation promise K=||A||_F||B||_F/||AB||_F≤K0 with K0≥1+delta0, AB nonzero. K0 can vary arbitrarily with N, and may greatly exceed sqrt(k). For 0<epsilon≤epsilon0(delta0), require uniform success ≥2/3 and relative Frobenius error ≤epsilon. Define

  theta=K0/epsilon,
  d=min(k,max(1,theta²)),
  b=min(m,l,sqrt(s)),
  F(d,s)=m d+d l + m l d/(sqrt(s)+s/d).

Integer rounding of d only changes a constant. Then the optimal classical and quantum raw query counts at writable-state parameter s (at least a feasible fixed polylog N) are respectively

   **T_cl = tilde-Theta(F(d,s))**,

   **T_q = tilde-Theta(min{ F(d,s), ml theta/sqrt(b) })**.           (1)

This holds also in the joint worst-cap sense with s=max(polylog N,V/T) for augmented cumulative cap V and query cap T, and with s=S+polylog N for peak cap S. Static memory upper algorithms attain those caps up to logs; take the smaller permitted s if both supplied. Exponents are uniform across cancellation, accuracy, polynomial rectangular aspects and all peak/cumulative scales. Constants can depend on fixed margin delta0; we do NOT claim the same constants if K0 tends to 1 without a fixed lower margin. For K0=1 exactly there is a separate complete law T_cl=T_q=tilde-Theta(m+l+ml/s), independent of arbitrarily small epsilon, §5. No general formula is asserted for the variable near-one gap K0−1→0 between these scopes.

For square n and s≤n², writing theta=K0/epsilon and d=min(n,theta²), the two terms are

   F(d,s)=Theta(n d + n² d/(sqrt(s)+s/d)),
   quantum additional term=n² theta/s^(1/4).

In particular for K0≈sqrt(n), recover the previous all-space precision result; for theta²<n the effective inner length of the classical result is theta², and both quantum and classical attain the full large-space sampled-panel law. Query counts can be sublinear in the number of written output entries in a low-rank/sketched, long-exterior regime, as allowed by free output computation in this model. No output processing cost is hidden in a hardware claim.

## 1. Quantum lower: extend the same dense-code source to all cancellation parameters

We give all modifications to QUANTUM.md §1 and §3; its §§2 and 4 (state replacement and inverse charging for fixed h,tau) apply verbatim with the error threshold specified below. In QUANTUM.md choose the same pair of fixed independent-sign codes R (h by l) and L (h by m) with global op norm ≤C sqrt(l), C sqrt(m), and every selected set of d_i columns has projector P_{J_i} preserving ≥(1−eta)h d_i squared trace and op squared ≤C(h+d_i). The proof and row deletion tolerance are exactly QUANTUM.md §1. Require

   C log N ≤ h ≤ min(p,k/C_*,c_* theta²)

for constants C_* sufficiently large and c_* sufficiently small depending only on fixed delta0 and other absolute proof constants. For the case this interval is empty due to theta² polylog, use §5 below. All h are chosen from caps BEFORE selecting the hard source; no input is adapted to output choices.

Let M0=max(k/K0,sqrt(h)). Fix a sufficiently large absolute D0 (larger than the sum of the two code op-norm constants times the gap upper constant specified below), and choose baseline b0 either

* if K0≥4D0, b0=ceil(D0 M0), which is at most k/2 for large k since h≤k/C_* and D0 fixed;
* if 1+delta0≤K0<4D0, choose alpha=min(1/16,delta0/[16(1+delta0)]) and b0=floor((1−2alpha)k). Then the unused inner positions constitute a constant fraction of k depending only on delta0.

Choose q largest even ≤(k−b0)/(2h); q=Theta_delta0(k/h), q≥64 by the fixed cap constant C_*; leftovers <4h after the two h-by-q banks. Every lower-weight task now has sum **zero**, upper-weight task has sum G, where

    G = 2 max(1,ceil(A0 epsilon M0/(2 sqrt(h)))).

A0 is large, chosen after the forthcoming uniform norm upper bound and chunk threshold B0. Choose epsilon0 sufficiently small after A0 so A0 epsilon0≤1; then G=Theta(max(1,epsilon k/(K0 sqrt(h)))) with the constant A0, because M0/sqrt(h)=max(1,k/(K0 sqrt(h))). Since h≤c_* theta² and q=Theta(k/h), choosing c_* small after A0 ensures G≤q/2 (rounding min2 is harmless), so the two weight levels q/2 and q/2+G/2 are uniformly away from the endpoints. Thus the same inclusion-graph adversary of QUANTUM.md §2 has per-query rate C/tau, where

   tau=q/G=Theta_delta0(min(k/h, theta/sqrt(h))).                    (2)

The use of lower count zero is important. We do not need a large positive per-task count offset to control the product norm, since the separate raw physical baseline already does so. This permits h up to order theta², not merely K0².

Use exactly the two coded banks of QUANTUM.md: each row's h independent tasks against fixed signs R, each column's h independent tasks against L; both entries +1 for b0 baseline, A plus and B alternating on leftover slots. They have actual sign entries, ordinary product

    AB=(b0+b1)1 + X R + L^T Y,

where X,Y are matrices of 0 or G counts, b1=0 or1. Task distribution is weight-level uniformized (half each level) and independent, and each physical query simulates one hidden bit (or a known sign). The variable coded product parts have total Frobenius norm ≤C G sqrt(h) sqrt(ml). As G≤2+A0 epsilon M0/sqrt(h) and A0 epsilon0≤1, this is ≤C' M0 sqrt(ml). Thus we may choose D0, independent of A0, larger than C'+2 (the restriction on epsilon0 already fixed the gap upper constant).

For K0≥4D0, the baseline makes the product norm between c M0 sqrt(ml) and C_2 M0 sqrt(ml), c≥1, and K≤k/M0≤K0 uniformly on EVERY support input. For bounded K0<4D0, M0≈k/K0 for all large k, so G sqrt(h)=O(sqrt(h)+A0 epsilon k/K0). By epsilon0 small enough depending on alpha and constants, and h≤k/C_*, variable parts have norm ≤alpha k sqrt(ml)/2 for large N. Then product norm ≥(1−3alpha)k sqrt(ml)≥k sqrt(ml)/(1+delta0), and ≤k sqrt(ml) by Frobenius submultiplicativity (or use elementary upper). Hence promise uniformly also here, and again ||AB||≤C_2 M0 sqrt(ml) with C_2 depending on fixed D0 only, not A0. The order of constants is noncircular: use A0 epsilon0≤1 to fix variable upper C', choose D0 and norm constants/alpha, B0 and A0, then choose epsilon0 smaller and c_*, C_* accordingly.

On a globally successful input total squared error ≤C_2² epsilon² M0² ml. A good chunk of r outputs means squared error ≤B0 epsilon² M0² r, B0=16 C_2². In QUANTUM.md §3, after choosing low-degree orientation, fixing opposite/bad labels, discarding overbad rows, and dividing by G/2, the relaxed event on uniform good label signs now has residual squared threshold

       4 B0 epsilon² M0² r / G² ≤ 4 B0 h r/A0².

This is precisely the same small fraction of total projected trace c h r as before; choose A0 sufficiently large. Every other part of the proof (bad-pattern entropy exp(O(alpha' H(r))), compression identity, robust shifted Rademacher block small-ball, high-progress norm exp(O(Q/tau)−c H/logN)) is literally unchanged. It proves the same fixed-distribution rare chunk with H(r)=h r/(h+min(p,sqrt(r))) and Q≤c tau H/log N. The source satisfies promise uniformly; no conditioning on unknown support is involved.

Consequently QUANTUM.md §4 proves on successful paths, outside o(1) probability for each fixed h (using the new good-chunk threshold rather than the old k factor),

      tau ml ≤ tilde-O(t+U/h²),         tau ml ≤ tilde-O((1+p/h)t).    (3)

Indeed every full rare-forbidden chunk has error squared larger than 16 times the global permitted error per output, so leftovers account for ≥15/16 of all outputs as previously. Choosing h by caps and using q=Theta(k/h) with (2) is the ONLY optimization change.

## 2. Optimize lower inequalities and obtain the complete quantum expression

Let s be the permitted augmented average V/T (or peak plus logs), b=min(p,sqrt(s)), d=min(k,theta²). Suppose min(p,sqrt(s),d)≥C' log N, choosing c_* small changes only this absolute logarithmic cutoff. Select h comparable up to fixed and logarithmic factors to min(b,d), respecting §1. For b≤d, if b=sqrt(s) choose h within constant/log factor, then U/h²≤tilde-O(T); if b=p instead use the second inequality (3). Thus

 T≥tilde-Omega( ml min(k/b,theta/sqrt(b)) ).

If d=k, F(d,s)=Theta(ml k/b) in b≤d, so this is (1)'s quantum expression. If d=theta²≤k, then k/b≥d/b≥sqrt(d/b)=theta/sqrt(b) (because b≤d), and F(d,s)=Theta(ml d/b); again exactly (1).

If b≥d, use h≈d. Then tau≈1 if d=theta², and tau≈1 if d=k because theta≥sqrt(k). Constants for near-bound inequalities are harmless. From (3),

 T≥tilde-Omega(ml/(1+s/d²)),   T≥tilde-Omega(ml/(1+p/d)).

Since p,sqrt(s)≥d, these give respectively ml d²/s and ml d/p, matching F(d,s). Here F(d,s)≤O(ml d/b) and d/b≤theta/sqrt(b) (theta≥sqrt d and b≥d). So the minimum in (1) is the classical branch, and the lower matches. The narrow transition changing fixed cap fractions d/C_* or c_*d to d is absorbed by constants. If b is only logarithmic but d much larger, use h at the log minimum instead; its loss in tau relative to b is polylog, and either inequality (3) still gives the same exponent. All growing aspect ratios p≥N^c exceed the log minimum.

If d is too small to permit the logarithmic h minimum, then d≤polylog N (and k is polynomial), so use §5 rank-one lower. In this case F(d,s) differs by polylogs from m+l+ml/(1+s) at every s, and the rank-one inputs satisfy every K0≥1. They provide the needed lower even though the deterministic-code uniform property is unavailable for constant h. We do not pretend that constant h can support arbitrary distinct column subsets.

## 3. Upper: cancellation-aware tomography and sampled inner-axis exactification

For the quantum branch use exactly QUANTUM.md §5's unequal-side sign purification of a b1 by b2 tile and the published joint-observable estimator (van Apeldoorn–Cornelissen–Gilyen–Nannicini, arXiv:2207.08800 / SODA 2023, Theorem 37). One preparation/inverse uses O(1) raw sign queries. Cross entry AB_ij/(2k sqrt(b1 b2)), cross observable-square sum has op max(b1,b2)/4. Now require coordinate accuracy gamma=epsilon/(C K0 sqrt(b1 b2)) instead of epsilon/(C sqrt(k b1 b2)). Rescaling yields per-cell error ≤epsilon k/K0 with reserved slack. By the actual promise ||AB||_F≥k sqrt(ml)/K0, simultaneous bounds imply relative Frobenius accuracy. The certified query count per tile becomes tilde-O(b1 b2 theta/sqrt(min(b1,b2))). Same gradient registers and sequential implementation as QUANTUM.md §5 use tilde-O(b1 b2) writable state; if the tomography branch can beat querying the full raw input, then theta≤poly(N), so logarithmic register precision is O(log N). For arbitrarily large theta choose the exact alternative. Pad and tile as in QUANTUM.md to obtain the quantum branch in (1), with cumulative ≤peak times raw queries. No total gate bound is claimed.

For the classical branch let t0=ceil(C K0²/epsilon²) for sufficiently large absolute C. If t0≥k, just compute the exact ordinary sign product by QUANTUM.md §5's classical tiles or strips, cost tilde-O(F(k,s)). Otherwise sample t0 inner coordinates pairwise independently with a compact seed; one common sample for the whole matrix. This can be done without storing sample indices. Let P be a power of two in [k,2k) and sample a,b uniformly in F_P; use the values a v+b at t0 distinct public v in F_P. The values are pairwise independent uniform field elements (including a=0). Map their external integer labels 0,…,P−1 modulo k to coordinates r in [k], with probabilities p_r in {1/P,2/P}, hence ≥1/(2k). This gives known pairwise-independent index probabilities even when k is neither prime nor a power of two. Regenerate any sampled index from its ordinal and the O(log N)-bit retained seed.

For each draw define Z=A_{:r}B_{r:}/p_r, so E Z=AB, E||Z||_F²=ml sum_r 1/p_r≤2ml k². For the mean of t0 pairwise-independent draws (cross covariance zero entry by entry),

      E||mean−AB||_F²≤2ml k²/t0.

Markov and ||AB||_F²≥ml k²/K0² give success of the requested relative Frobenius approximation, with constant numerical slack, probability ≥2/3 by the fixed C. The weighted sample mean is an **ordinary exact rectangular product** of effective inner length t0≤k, with known weights P or P/2 multiplying A's sampled columns, and divide by t0 after evaluation. All weighted integer/rational intermediates need only O(log N) bits (double to avoid P/2 denominator if necessary); final write can use rational rounding with slack. Each effective input entry costs one raw sign query; repeated sampled coordinates may simply be re-read, already accounted. The seed can be regenerated identically for every tile/strip, so there is no hidden sample array or input preprocessing. Apply the exact classical tiles/strips of QUANTUM.md §5 to this smaller actual rectangular product. Total queries tilde-O(F(t0,s)), which is tilde-O(F(d,s)) since t0 and d differ at most a fixed factor including the exact switch.

This gives both the classical upper and the competing quantum upper, with the same peak/cumulative costs. It is the usual unbiased inner-column sampling principle made compatible with a single bounded writable/query schedule and a cancellation-relative error requirement. No novelty is claimed for ordinary Monte Carlo sketch expectation identities or pairwise-independent sampling separately.

## 4. Matching classical lower via literal repeated-inner embedding

The classical proof establishes that on iid literal sign X of shape m by e and Y e by l, every successful fixed-small-relative-error classical algorithm in our output model satisfies the complete rectangular lower up to logs: input-query cap Omega(me+el+ mle/(sqrt(s)+s/e)), with s=peak+logs, and same tradeoff under augmented cumulative average caps (CLASSICAL.md §§1–3: uniform sign subblock concentration, shifted sign small ball, rare state-window and reverse charging). It also includes the iid event ||XY||_F=Theta(sqrt(ml e)) with probability 1−o(1) for the applicable growing shapes. Its proof works when e≫polylog N and m,l polynomial, not just fixed aspect ratios; the estimate follows directly by total sign product second moments, and conditional sign row quadratic variance. We use only this established classical lower, not a new unproved quantum direct-product assumption.

Let e=floor(c_d min(k,theta²)) with c_d a sufficiently small fixed constant chosen below, and e≫polylog N. Choose alpha=min(1/16,delta0/[16(1+delta0)]). Use w=floor(alpha k/e) repetitions of each of the e hidden iid-sign inner coordinates, choosing c_d≤alpha/4 so w≥1 and we≥alpha k/2. Thus hidden product part is exactly w XY, all physical raw entries ±1, and each query reveals a single hidden bit or known constant, even if the same hidden coordinate repeats. Let c_E,C_E be absolute constants so ||XY||_F between c_E sqrt(ml e) and C_E sqrt(ml e) on the good iid event.

Define M1=max(k/K0,w sqrt(e)). If K0≥4D1 (D1 fixed sufficiently large than C_E+2), choose b0=ceil(D1 M1). For e≫log N this is ≤k/2 for large N (w sqrt(e)≤alpha k/sqrt(e), and k/K0≤k/(4D1)). If K0 is between 1+delta0 and 4D1, choose b0=floor((1−2alpha)k). Append these b0 positions of both matrices +1 and fill the remaining k−we−b0≥0 coordinates by A plus and B alternating; leftover contributes b1∈{0,1}. Then

      AB=(b0+b1)1 + w XY.

For large K0, on the good iid event the norm is bounded below by M1 sqrt(ml) and above by C_3 M1 sqrt(ml), after fixing D1. For bounded near-one K0, variable norm≤C_E alpha k/sqrt(e) sqrt(ml)=o(alpha k sqrt(ml)); then AB norm≥(1−3alpha) k sqrt(ml)≥k sqrt(ml)/(1+delta0), and AB norm≤k sqrt(ml)≤4D1 M1 sqrt(ml). Thus on an event of probability 1−o(1) the actual physical product satisfies the desired K≤K0, and norm upper C_3 M1 sqrt(ml). This event is used only once; we never condition away independent iid signs inside the rare-window proof.

If an approximate physical product Z is successful, subtract known (b0+b1) and divide each written value by w, on the fly, to obtain an approximate hidden XY of relative error at most

    epsilon ||AB||_F/(w ||XY||_F)
     ≤ C_4 epsilon max( k/K0,w sqrt(e))/(w sqrt(e))
     ≤ C_5 max( epsilon sqrt(e)/(alpha K0), epsilon).

Since e≤c_d theta², first term ≤sqrt(c_d)/alpha. Choose c_d sufficiently small and epsilon0 sufficiently small so this is below the fixed small-error threshold in CLASSICAL.md. This introduces only O(log N) state and no extra raw queries; coordinate order unchanged. Uniform success on physical promised inputs and iid good event ensure a positive success probability under the original unconditioned iid hidden distribution. The classical lower therefore applies to this literal repeated-inner simulation, including its peak and cumulative caps. Since e and d differ by a fixed factor (or logarithmic floor when e below the admitted minimum), this gives precisely tilde-Omega(F(d,s)). Coincidentally querying a duplicate physical coordinate does not create more information than the corresponding raw hidden query, and no free access to hidden state is added by the embedding. All scalar normalizations are real rational known constants used only to compare outputs, not to simulate exact input-dependent arithmetic for free outside the query model.

For e≤polylog N use rank-one lower §5, which matches F(d,s) up to logs. This completes the classical comparison. It is a same-scope statement at every fixed lower cancellation margin and accuracy, rather than juxtaposing a Frobenius-absolute sketch upper with an exact-hard sign lower.

## 5. Low-effective-inner polylog branch and the exact cancellation-one endpoint

A simpler hard family covers both quantum and classical when the effective inner d is only polylog N, and gives the exact K=1 law. Let u_i and v_j be independent unbiased signs. Set A_{is}=u_i for all s, B_{sj}=v_j for all s. Then all entries signs, AB=k u v^T, K=1 on every input, and each query is a query to one of the independent binary tasks. Any fixed ε≤epsilon0 yields on a successful output at most epsilon² ml wrong decoded product signs (nearest ±k, or simply sign with arbitrary zero tie); every wrong sign costs at least k² squared error. Define good chunk as at most 16 epsilon0² r wrong signs, so global good-block counting works. Choose epsilon0 sufficiently small.

For a fixed output graph r, select class F as in QUANTUM.md §3 with ≥r/3 edges and designated-side degree≤D=min(p,ceil(8sqrt(r))). Define H=r/(1+D), corresponding to that proof's h=1 up to constants. Each hidden task has adversary Gamma equal to the swap of its two signs, M=2I−Gamma, V0 the uniform line; compression identity holds and multiplicative progress W≤exp(C Q) (tau=1). Decompose total low spectrum at (3/2)^{floor(c H/log N)} as before, low patterns have ≤c H/log N bad task factors and entropy exp(O(c H)); discard every selected vertex whose task is bad, losing at most D times bad count≤c r/log N edges. Fix opposite labels, then the numerical predictions for row signs on its incident edges are fixed. On each remaining chosen-side vertex i, uniform independent binary label makes its number of incorrect edge labels a random variable in [0,d_i] with mean d_i/2, even if the predictions on different incident edges disagree. These variables are independent across rows (or selected columns), sum mean≥r/8, and sum of squared ranges ≤D r. Hoeffding therefore bounds near-correct chunk probability by exp(−c r/D)=exp(−Omega(H)), uniformly in all fixed output outcomes, opposite label values and bad patterns. Via the compression identity and pattern Cauchy bound this controls the projected low component just as QUANTUM.md §3; high part uses W. Thus the rare bound exp(−c H/log N) holds when Q≤c H/log N, no assumptions about output schedule. State-maxmixed and reverse charge QUANTUM.md §4 then produce (3) with h=tau=1 (initial prefix O(log^4 N), still negligible versus polynomial ml). Therefore T≥tilde-Omega(m+l+ml/(1+s)) for peak and average-cumulative caps. Classical algorithms are special quantum algorithms. For d≤polylog N, F(d,s)≤polylog(N)(m+l+ml/(1+s)) (separate s≤polylog² and larger s), so this is enough for all the small-d cases in (1).

At K0=1 exactly, the Frobenius condition implies every row A_i and column B_j pair attains equality |<A_i,B_j>|=k: each has length sqrt(k), each dot magnitude ≤k, and the sum of all squared dot magnitudes equals ml k². Equality in sign Cauchy–Schwarz means they are equal or opposite as vectors. Hence all rows and columns are scalar sign multiples of a common fixed sign vector; their product is exactly recovered from one common inner coordinate, AB_ij=k A_{i1}B_{1j}. Querying row signs in blocks of capacity Θ(s), and the column signs once per block (and vice versa if desired), gives O(m+l+ml/s) queries and O(s+log N) state, exact for every promised input, cumulative ≤peak times queries. Together with the rank-one lower, this is the complete law for K=1 even at arbitrarily high accuracy. We do not infer that the same characterization holds for K>1.

## 6. Prior art recheck and exact replay

Further fresh searches Dec24 2026 (arXiv 2025–2026, proceedings and GitHub indexing) confirmed QUANTUM.md §6 comparators: 2401.05321 SIAM 2026 exact binary/Boolean tradeoffs; 2609.26678v3 selective direct-product methodology; 2510.08509 MFCS 2026 mean/sketch upper under different norms/data models; 2207.08800 published joint-observable theorem; 2405.14765 approximate vector/product scope; latest 2612.16272 (verification), 2609.40180 (Boolean verification), 2607.28260 (sparse QROM/encoding T counts) and 2610.42069 (sampling/state-access linear algebra). Uffenheimer et al., Improved Sparse Recovery for Approximate Matrix Multiplication, arXiv:2602.04386, gives different output-relative classical runtime/error tradeoffs without the present immutable bit-entry and writable query-space model. Optimal Approximate Matrix Multiplication over Sliding Window, arXiv:2502.17940, has different streaming model and normalization. These do not imply (1). The classical upper uses the established column/row sampling principle and no new mean estimation theorem. The new combined result is the matched parameterized **FULL classical/quantum raw query + peak/average-cumulative + cancellation + precision law** on actual dense sign input with written classical output, and its transition to known-inner-length optimal query tiles. It neither asserts generic multibit/sparse/real scope nor physical speedup. It requires no unrefereed 2026 theorem: both model-specific adversary proofs are elementary except standard published concentration, and the tomography upper is published. The classical proof is included in this release.

Run bash replay.sh. Exact integer or rational tests verify zero-base weight encoding under several cancellation levels, weighted pairwise-independent sample probabilities and unbiasedness (including non-power-of-two k), repeat-inner literal signed products, K=1 structural Cauchy equality, and exact rational exponent checks of the optimized quantum/classical phase law. The quantum verifier checks the main dense-code, projection, graph and charging identities. Finite tests are algebraic checks, not an experiment validating asymptotic probability or real hardware performance.
