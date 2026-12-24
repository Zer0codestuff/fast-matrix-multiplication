# Sharp query–bit-space lower bounds for output-relative approximate matrix multiplication, even under polynomially bounded cancellation

24 December 2026. This is an unconditional theorem in the classical finite-bit query model, independent of recent algebraic-exponent lower bounds. It separates finite-bit read-only/write-once computation from unit-cost exact-real rational packing. It does not claim a new ordinary arithmetic exponent or a device benchmark.

## 1. Statement

There are absolute constants epsilon_0>0, c>0, C_0=30 such that the following holds for all sufficiently large n, and all 0<epsilon≤epsilon_0. Write L=log_2(1/epsilon), and h=log_2(n+2).

Consider randomized classical algorithms making at most T scalar-entry reads from two immutable real n×n input matrices, with a write-only output that contains one estimate of each entry of AB. They may perform arbitrary computation between reads, revisit any input, and choose both queried addresses and output ordering adaptively. Output values already written cannot serve as state. A configuration at a query boundary, including all input-dependent control data, occupies at most S bits. Exact scalars or unbounded words do not count as one bit. Nonuniform advice, query-layer index and input-independent randomness may be supplied for free. Equivalently a classical randomized layered query process can pre-sample its transitions at every configuration and layer and then be viewed as deterministic. Include any input-dependent random-tape position in the configuration if using that representation.

Require probability ≥2/3 (over independent internal randomness) of

    ||C−AB||_F ≤ epsilon ||AB||_F

on every input pair in the promise class ||A||_F ||B||_F / ||AB||_F ≤ C_0 sqrt(n), AB nonzero. Even if restricted to uniform dyadic-grid entries represented in O(L+h) bits with magnitude at most n, the following worst-case lower bound holds:

    T ≥ c [ n² + n³ / sqrt(1+(S+h)/L) ].                (1)

More strongly, let the configuration length at the boundary after query t (including any outputs emitted at that step) be s_t bits, allowed to vary with the input, randomness and time. Let C_cum = sum of s_t over query boundaries up to T−1 (zero after termination; initial input-independent configuration is excluded). For each fixed independent seed, uniformly over seeds, the hard input distribution below has probability 1−o(1) of having the following implication: if the run succeeds on a promised input, it obeys

    T ( C_cum + T(h+L) ) ≥ c n^6 L.                    (2)

Here T in (2) is the worst-case query cap, not necessarily actual length. This yields the same statement for a worst-case cumulative bound and an expectation lower on cumulative bits when success probability is bounded below. For very large T≥n³ the displayed inequality is automatic after adjusting c. These statements allow arbitrary exact processing within query steps; the finite-bit capacity is required only at their boundaries.

A standard block algorithm for the dyadic grid, using W≥1 scalar registers of O(L+log n) bits (exact signed integer accumulation with the common dyadic scale), gives an upper on input reads O(n²+n³/sqrt(W)), with constant-factor padding and enough bits for a scalar accumulator. Thus the precision-dependent lower is matching in order for L≥c' log n and S at least a constant number of such registers, and within the usual word-log factor at fixed accuracy. In particular with O(polylog n) bits of writable state, even approximate output at sufficiently small FIXED relative error on K≤30 sqrt(n) requires n³/polylog n reads, not n² polylog n. In contrast the exact-real scalar model allows a giant-precision packed product, as the [companion upper bound](UPPER.md) demonstrates. The difference is bit capacity, not an asserted hardware timing or arithmetic lower.

## 2. Hard distribution and a uniform submatrix event

Let A,B be independent standard Gaussian n×n matrices. The actual queried entries are A_tilde,B_tilde obtained by rounding to the nearest multiple of a dyadic h0≤epsilon/n^4 and clipping to [−n,n], with b=ceil(log₂(1/epsilon))+ceil(4log₂ n)+2 fractional bits. Ties irrelevant. This is a fixed distribution on finite, O(L+log n)-bit inputs. At any adaptive read of a previously unread entry, its underlying continuous Gaussian is independent of previously exposed entries; rounding it cannot affect this fact.

With probability 1−o(1), there is no clipping, ||A||_F,||B||_F≤2n, and

    n³/4 ≤ ||AB||_F² ≤4 n³.

For the product bound, condition on B: mean n||B||², variance 2n||BB^T||²≤2n||B||^4, hence relative variance ≤2/n, and ||B||²/n²∈[1/2,2] w.h.p. The other assertions follow from chi-square concentration or variance, and union Gaussian tails. On this same event ||A−A_tilde||,||B−B_tilde||≤n h0, product difference ≤5 n² h0 ≤5epsilon/n². Consequently the promised ratio for the quantized pair is ≤30 sqrt n for large n, and a successful output has

    ||C−AB||_F ≤4 epsilon n^1.5.

Let alpha=1/256, gamma=1/1024, D0=1024. Call an estimate of (AB)_ij good when its absolute error relative to the underlying continuous AB is ≤delta sqrt n, with delta=D0 epsilon. The successful run has at least (1−gamma/4)n² good entries, by sum of squared errors (16/D0²<gamma/4).

We also require the following global good event G: for every row subset I of size ≥n/2 and column subset J of size ≤floor(n/16) (nonempty), the smallest singular value of B_{I,J}, and likewise (A^T)_{I,J}, is ≥eta sqrt n, eta=2^-20. Its probability is 1−exp(−Omega(n)). A direct net proof: reduce to |I|=ceil(n/2); for unit x on J, the squared norm is chi-square_r, r=|I|, and P(||B_IJ x||≤2eta sqrt n)≤(5eta)^r by the Laplace bound P(chi-square_r≤z²r)≤(sqrt e z)^r for z≤1. A radius eta/10 sphere net has at most (1+20/eta)^|J| points (volume packing). If the operator norm of the full B is ≤10 sqrt n, failure of eta min singular implies a net point of norm ≤2eta sqrt n. The operator bound itself fails with probability exp(−Omega(n)) by radius-1/4 nets on both spheres (9^(2n) pairs and scalar Gaussian tail at 5 sqrt n). Union over I,J costs at most 4^n, and

    4^n(1+20/eta)^(n/16)(5eta)^(n/2) < 2^(−4n).

Indeed the factors use exponents 2n, at most 25n/16, at most −17n/2. Same for A^T. No independence between G and the product norm event needed. Crucially we will include the appropriate opposite-matrix part of G in the slice success probability, not add its failure probability once per guessed state.

## 3. Strong output-window estimate for arbitrary adaptive queries

Fix one random seed, one query start layer, and any fixed initial configuration NOT dependent on the input. Simulate a window making at most Q queries, no matter how adaptive, where

    Q ≤ n sqrt(k)/16

for integer k≥1. Fix a starting offset of a consecutive chunk of k output writes within this simulated window (take it to fail unless there are k writes and all these indices distinct). Estimates and indices can depend on the queried data. Then

    P( G AND this chunk contains ≥(1−gamma)k good estimates )
         ≤ 2 · 2^(−L k/1024).                         (3)

Here k≤n² suffices, and L≥80 (take epsilon_0=2^-80). No fixed output subset or fixed query schedule assumption.

Condition on the adaptive query transcript for the simulated window. This may include actual continuous values at the queried entries (even though only their quantizations were available to the algorithm). Fixing a transcript of an adaptive decision tree only imposes conditions on those revealed coordinates: formally induct on queries, or condition first on the discrete transcript of queried indices and quantized answers, then reveal those continuous values. All untouched coordinates remain independent Gaussians. The values and addresses of the chunk's writes are thus fixed given its initial state and transcript. It is important that the initial state is fixed; the actual state will be handled later by union over configurations.

Mark an A row heavy if at least n/2 distinct entries of that row were queried in this window; similarly mark a B column heavy. There are at most 2Q/n heavy rows and at most 2Q/n heavy columns. Hence ≤4Q²/n²≤k/64 of the k output positions can have both heavy endpoints. At least (63/128)k outputs have either light A row (all on one side) or light B column (all on the other side). Choose the larger of the two sets deterministically, using only the transcript. In the first case, retain for each row at most floor(n/16) output columns from that set; the retain fraction is at least 1/32 for n≥32 since each row originally has ≤n candidates. Thus the resulting set F has |F|≥alpha k, and each row has at most floor(n/16) columns. In the second case transpose the roles and apply the same selection to columns. Values are still fixed based on the transcript. If the original chunk contains ≥(1−gamma)k good entries, then at least (3/4)|F| of F are good, since gamma=alpha/4.

For the light-A-row case, now reveal the complete continuous B, and impose the B part of G. After this extra reveal the unqueried continuous A entries are still independent Gaussians: an adaptive transcript condition depends only on the previously exposed A/B values, and the extra reveal is in the independent opposite bank. The chosen subset F and estimates remain fixed. For any subset H⊆F of candidate good positions, within each row i the unknown contribution to the output vector is Gaussian linear image by (B_{I_i,J_i})^T, where I_i is the untouched inner-index set of that row, |I_i|≥n/2, J_i the columns of H in that row. Its covariance is ≥ eta² n I by G. Different rows use disjoint unqueried Gaussians; joint covariance therefore also ≥ eta² n I. The conditional joint density has supremum at most (sqrt(2π n) eta)^(-|H|). The cube of side 2delta sqrt n around the fixed estimates has probability at most

    (2delta/(sqrt(2π) eta))^|H| ≤ 2^(−L |H|/2).

The last holds because 2D0/eta≤2^31 and epsilon≤2^-80. Union over possible subsets H⊆F of size ceil(3|F|/4) costs ≤2^|F|, and yields ≤2^(−L |F|/4)≤2^(−L k/1024). For the light-B-column case reveal full A and use the transpose covariance bound. Integrate the conditional estimates, splitting by the chosen side (safe factor two). We included the relevant opposite-bank property of G before using the density; there is NO exp(−Omega(n)) additive event in (3). We did not condition on actual algorithm success or the product norm within this small-ball calculation.

## 4. Variable-state slice counting

We provide a strong pathwise cumulative conclusion; the simpler worst-case S version follows immediately. Fix worst-case cap T and deterministic seed. Padding with zero-state dummy queries after halt is permitted. If T≥n³, (2) is immediate from T² L≥n^6 L, so assume T<n³ (a polynomial number of query starts, lengths and output offsets).

Let any integers k≥1 and Q=floor(n sqrt(k)/16) with 1≤Q≤n³ be considered. At any fixed query boundary t with configuration length s, define

    K(s) = k + ceil(4096(s+20h)/L).

For K(s)≤n², the first K(s)-chunk or ANY consecutive K(s)-chunk in the next ≤Q queries satisfies (3) from a FIXED configuration, since Q≤n sqrt(K(s))/16. Enumerate at most 2^s binary strings of length s (or ≤2^(s+1) harmlessly), and simulate the window from each. If actual configuration has length s and contents one such string, the actual slice agrees with that simulation. Initial state is never conditioned on input; this is a union bound, costing at most 2^(s+1). The rare probability is at most 2·2^(−4s−80h), so summing over all nonnegative s retains O(2^(−80h)). For configurations with K(s)>n² there are no such distinct chunks to check. For first slice starting at input-independent initial state use K=k+ceil(81920h/L), with no state cost. From a simulated unreachable state, impose at most n² outputs within the window and only test chunks with distinct indices; this never excludes a valid run. Union over all starts and lengths Q≤T, all integer k≤n² and at most n² chunk offsets stays o(1), uniformly over seeds. Also allow shorter last/first windows: union over their lengths or use initial segment of the simulated window. For Q>T choose the special case one initial window, if needed. Thus with probability 1−o(1) on the hard distribution, on G there is NO actual window/chunk obeying the query constraint with ≥(1−gamma)K good distinct estimates.

For any successful path on the global norm+G events and this no-large-chunk event, let C=C_cum along the path and choose

    k = ceil(1+(C/T+h)/L).

Use the offset modulo Q chosen to minimize sum of s_t at its noninitial slice starts: average over Q residues is at most C/Q, since every query boundary is counted once. This choice may depend on the path, and k may depend on C; previous union already covered all integer starts/lengths/k, so it causes no probability-conditioning problem. Slice into a first partial window from the beginning, then Q-query windows at the offset, with final partial window. Write J for number of slices, J≤T/Q+2. Across each noninitial slice partition its consecutive output writes into full chunks of K(s_t) and a leftover shorter than K(s_t); first slice uses the no-state-cost size. If K>n² the entire slice is a leftover. No full chunk may have ≥(1−gamma) fraction good. Total number good is therefore ≤(1−gamma)n²+gamma times total leftover size. Global success forces total leftover size ≥3n²/4, hence

    sum_j K(s_j) ≥ 3n²/4.

On the other hand this sum is O(J k + C/(QL)) = O(T sqrt(k)/n + k), with absolute constants (since h/L≤k, C/(TL)≤k and Q=Omega(n sqrt(k))). If k is a sufficiently small absolute fraction of n², absorb O(k), obtaining T² k = Omega(n^6). Since k≤2+(C/T+h)/L, this proves T(C+T(h+L))=Omega(n^6 L).

We also have T=Omega(n²) on any successful run outside the o(1) exceptional event: if its total reads are ≤floor(c n sqrt(floor(n²/2))) (c≤1/16), consider the initial window containing the full run with k0=floor(n²/2), no state guessing. A first k0 consecutive outputs must be ≥(1−gamma) good since global bad count ≤gamma n²/4≤gamma k0; apply (3), a contradiction. This initial-window claim uses one fixed k0 (the first-window threshold with an extra O(h/L) is immaterial, or union this explicit event). Thus T≥c n² for algorithms achieving success on this distribution. If k≥a n² for a fixed sufficiently small a>0, the bound T²k≥c n^6 follows directly from T≥c n², and again proves (2). This also covers k>n² (no need to invoke (3)). Averaging over independent random seeds preserves the failure o(1). The Gaussian norm+G events hold w.h.p., so pointwise success ≥2/3 on the promise provides sufficient successful runs. If S bounds all configurations, C≤TS and (1) follows after rounding and adjusting absolute constants, including very large S and very small epsilon.

For query upper comparison, on the finite dyadic grid a standard square output tile of side w≈sqrt(W) is accumulated from k=n inner steps, each reading its w A and w B entries, retaining O(W) accumulators of O(L+h) bits. Each tile is emitted once. Total reads O(n²+n³/sqrt(W)). For L≥Omega(h) and S≥Theta(L+h) this matches (1) in order with W=Theta(S/(L+h)); fixed L gives at most square-root word-log gap. No claim of equally fast arbitrary gate computation between queries, nor of bit/time bound tightness outside the query model.

## 5. Prior and scope

Fresh Dec24 primary prior gate across arXiv/GitHub/2025–26: [Quantum Time-Space Tradeoffs for Matrix Problems](https://arxiv.org/html/2401.05321v3), especially §4 Theorem 4.1 (exact linear algebra, D-valued finite-field inputs, adaptive production) and §6.2 query upper, builds on Abrahamson 1991; exact T=Theta(n³ sqrt(log|D|/S)) already known even quantum. We credit its window/space methodology; the new proof is a different conditional Gaussian small-ball extension to OUTPUT-RELATIVE approximate real matrix multiplication under a polynomial cancellation promise, with quantized inputs and adaptive finite-bit/cumulative model. No quantum approximation claim. [Drineas–Kannan–Mahoney](https://epubs.siam.org/doi/abs/10.1137/S0097539704442684) two-pass sampling controls INPUT-norm additive error, not this output-relative criterion when K grows like sqrt n; [MFCS 2026 randomized and quantum AMM](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.77/LIPIcs.MFCS.2026.77.html), Feb2025 sliding-window AMM 2502.17940/2502.18830, and ESA2026 sparse output algorithms use different error/resource scopes. No matching relative-error query–cumulative-bit lower found. This proof assumes no unrefereed ω result and makes no inference about arbitrary unbounded-word rational arithmetic. In particular it coexists with the [bounded-cancellation real-word upper bound](UPPER.md).

Replay checks exact constants, heavy-endpoint/subset cap combinatorics in generated small windows, and state/slicing/count ledger. It does not replace the Gaussian proof by finite sampling or benchmark.


# Extension to every fixed relative tolerance ε<1

This strengthens the preceding low-error precision-sensitive lower, removing the tiny-error restriction for a fixed target epsilon<1; constants may depend on epsilon. The preceding theorem retains its sharper dependence on log(1/epsilon) at small error.

For every fixed 0<epsilon<1, randomized classical matrix multiplication with relative Frobenius error ≤epsilon and success probability ≥2/3 for every pair with ||A||_F ||B||_F / ||AB||_F ≤30 sqrt(n) requires

    T = Omega_epsilon(n² + n³ / sqrt(S+log(n+2)))

scalar-entry reads with S writable bits. The complete model is as in the earlier packet: arbitrary classical processing, adaptive input queries and output ordering, immutable inputs, write-once never-read outputs, space measured at query boundaries, independent randomness fixed as a layered query seed. For variable state length, on successful runs on the explicit random distribution, outside an o(1) probability event,

    T(C_cum + T log(n+2)) = Omega_epsilon(n^6).

O(log n)-bit dyadic input entries suffice. T is a worst-case cap; C_cum can depend on path. Finite-bit capacity is essential; no unbounded-real-word lower, arithmetic exponent or hardware speed claim. Together with the small-epsilon precision theorem and the [constant-real-word bounded-cancellation upper bound](UPPER.md), this separates the two memory models.

## 1. Hard source, sharper good event, and covariance

Set gap = g = 1−epsilon² in (0,1). Use the same independent standard Gaussian A,B followed by grid quantization (round to multiple h0≤epsilon/n^4, clip to [−n,n]). As before, clipping does not occur w.h.p., input norm ratio is ≤30 sqrt(n), and the rounded product differs in Frobenius norm from AB by ≤5epsilon/n². The product squared norm is (1+o(1))n³ w.h.p. by conditional mean/variance (relative variance ≤2/n). Thus on success and the norm event, for large n,

    ||C−AB||²_F ≤ (epsilon²+g/100)n³.                    (A)

We use a stronger global matrix event G_g. Choose delta=g⁴ 2^(−80), q0=floor(delta n), and lambda=1−g/8. For sufficiently large n, q0≥1. For every row subset I of size at least (1−delta)n and every nonempty column subset J of size at most q0, require that both B_{I,J} and (A^T)_{I,J} have smallest singular value squared ≥lambda n.

This event holds with probability 1−exp(−Omega_g(n)). Here are explicit constants. The full operator norm is at most 10 sqrt n with exponentially high probability as before. Use a sphere net of radius g/320; its size is at most (1+640/g)^|J|. Failure implies a net vector whose image norm is at most (sqrt(1−g/8)+g/32) sqrt n ≤(1−g/32)sqrt n, whose square is ≤(1−g/32)n. There are r=|I|≥(1−delta)n independent Gaussian coordinates, so the ratio of this threshold to r is ≤1−g/64, since delta≤g/64. For chi-square_r, the bound P(chi-square_r≤t r)≤exp(−r(t−1−ln t)/2) gives ≤exp(−g² n / 32768). Number of subsets I,J is at most exp(2 H(delta)n), with H binary entropy (natural log); use union over missing rows and over at most delta n columns. Indeed sum of binomial coefficients up to delta n is at most exp(n H(delta)), by the binomial theorem and weights delta^j(1−delta)^(n−j). We have

    2H(delta)+delta ln(1+640/g) ≤ delta [120+9 ln(1/g)] < g²/65536,

using H(delta)≤delta ln(e/delta), ln641<7, ln2<0.7, and g² ln(1/g)≤1. This proves G_g, also for A^T, by union bound. All constants are allowed to depend on g; delta n need not be large at small n.

## 2. Output-window bound without individual near-correct entries

For any query window with a FIXED input-independent initial configuration and at most

    Q ≤ (delta sqrt(g)/16) n sqrt(k)

adaptive queries, fix a starting position of a consecutive k-output chunk (distinct output indices required). Set theta=epsilon²+g/4=1−3g/4. We show

    P( G_g AND the chunk squared error w.r.t. AB is ≤ theta n k )
           ≤ (4/delta) exp(−c_g k).                     (B)

This probability statement has no conditioning on success or the norm event. Use heavy A-row/B-column thresholds delta n distinct queries in the window. Their counts are each ≤Q/(delta n). Thus ≤(Q/(delta n))²≤gk/256 of the chunk's positions have both endpoints heavy. For all other outputs, choose A side if its row is light, else B side (its column is then light). These disjoint classes are determined solely by the query transcript and chunk indices.

Within the A class order its outputs per row and divide into consecutive batches of at most q0 columns. Combine batches with the same ordinal across rows (ignore exhausted rows). Likewise for the B class by column. At most 4/delta groups in total are produced, for n sufficiently large that q0≥delta n/2. Every group is light on its designated side and has ≤q0 opposite-axis indices per associated row/column. Discard all groups of cardinality less than a k, a=g delta/512, losing ≤gk/128 more positions. Total retained is ≥(1−g/32)k. If the chunk's average squared error is ≤theta n, some retained group F has average squared error ≤theta/(1−g/32)·n≤(1−g/2)n. This uses all group errors nonnegative and theta≤(1−g/2)(1−g/32). The good group has |F|≥a k. No arbitrary subsets of good indices selected: grouping, sides, and the large-group condition depend only on the transcript under the fixed starting state.

For any particular A-light group reveal the full continuous opposite bank B after conditioning on the transcript. Unqueried continuous A coordinates are still independent standard Gaussians, including when queried input answers only expose quantized values; a fixed transcript of adaptive queries imposes conditions only on exposed coordinates, as in the predecessor proof. Conditional group true outputs are a Gaussian vector with any mean but covariance Σ≥lambda n I by the B part of G_g and per-row cap. Outputs of different rows depend on disjoint unknown A coordinates. Predictions are fixed by the transcript. For any positive t, the Laplace transform of a Gaussian squared distance to a fixed prediction y is

    E exp(−t||X−y||²)
      = det(I+2tΣ)^(-1/2)
          exp(−t(mu−y)^T(I+2tΣ)^(-1)(mu−y)).

Diagonalize Σ and complete the square in each 1-D normal integral to see this formula; the quadratic exponential is ≤1. Consequently a squared-error threshold (1−g/2)n|F| has probability at most

    exp(−|F| (r−1−ln r)/2) ≤ exp(−9g² |F|/256),

where r=(1−g/2)/lambda ≤1−3g/8. The first is the usual central lower-tail optimization (take 2t lambda n=1/r−1); second uses −ln(1−x)−x≥x²/2. Integrate over fixed transcript and full B, including its good covariance property; do NOT add the probability of a bad B to this estimate. For B-light groups reverse A/B transpose. Union over the at most 4/delta deterministic group ordinals proves (B) with c_g=9g² a/256. Unlike a result assuming all entries individually accurate, this establishes the whole L² window estimate for any fixed epsilon<1. Fixed seeds, arbitrary outputs, and arbitrary input addresses all allowed.

## 3. Use exactly the cumulative configuration argument

Let T<n³ (else the result is automatic), fix a random seed independent of input, and union (B) over all query starts and window lengths ≤T, over integer k≤n² and chunk offsets ≤n². For a configuration with s bits, set chunk size K(s)=k+ceil(C_g(s+20 log_2(n+2))), choosing absolute-for-fixed-g C_g sufficiently large (e.g. such that c_g C_g≥4 and per-window 4/delta absorbed for all sufficiently large n). For Q≤(delta sqrt(g)/16)n sqrt(k), (B) applies to K(s) as well if K(s)≤n²; if K(s)>n² all slice outputs fit a leftover. A given actual state is one of at most 2^(s+1) fixed strings, so union over these and s≥0 sums a geometric tail times a sufficiently negative polynomial of n. A simulation starting from an unreachable configuration may repeat output indices; test only distinct-index chunks and at most n² outputs, which never excludes a valid run. For initial state no input-dependent contents and no state-count cost. No condition on actual prior state, actual successful run, or actual input-dependent output order was used in (B). Hence with probability 1−o(1), none of these actual chunks have average error squared ≤theta n on G_g.

On any successful run outside this event, write C=C_cum actual sum of live bit lengths after query boundaries and let k=ceil(1+C/T+log₂(n+2)). If k≤a_g n² for sufficiently small absolute-for-gap a_g, choose Q=floor((delta sqrt(g)/16)n sqrt(k)). Offset the fixed query windows modulo Q to make sum of s_t at noninitial starts ≤C/Q (average over residues). k and offset may depend on this very path because the preceding union covered all integer choices. Partition each window's consecutive writes into chunks of K(s_t) and a leftover; first partial window from initial input-independent configuration uses K(0). Each full chunk has squared error >theta n times its size. Let M_left be total leftover positions. Global (A) implies

    theta n(n²−M_left) ≤ (epsilon²+g/100)n³,

so M_left ≥ (g/5)n² (theta≤1). Since M_left≤sum_j K(s_j), the same size calculation as before gives

    (g/5)n² ≤ O_g((T/Q+2)k + C/Q)
             = O_g(T sqrt(k)/n + k).

Absorb the k term with sufficiently small a_g, obtaining T²k≥Omega_g(n^6), i.e. T(C+T log(n+2))≥Omega_g(n^6). If k≥a_g n², use T=Omega_g(n²): otherwise a single initial window having k0=n² outputs and ≤(delta sqrt(g)/16)n² queries would itself have average error <theta n by (A), contradicting (B). This initial-window event may be included in the union directly and works also for padded early termination. Probability of G_g and norm event tends one, so success probability on hard promised inputs is bounded below. Fixing and then averaging random seeds is legitimate for all bounds. This proves both asserted bounds in the same model as the precision-sensitive predecessor.

## 4. Prior, scope, reproducibility

Same fresh Dec24 primary gate as predecessor: 2401.05321v3 exact finite-field query theorem §4.1 and §6.2 classical query upper; Drineas–Kannan–Mahoney two-pass and 2025 sliding-window / MFCS2026 approximate errors controlled against input norms; no matching output-relative promise theorem found. Neither known ω exponent nor a recent unrefereed spectral theorem is required. This result is solely about finite-bit state/query count, not actual GPU performance or a general arithmetic lower in unit-cost exact real words.

Run bash replay.sh. Exact rational fixtures verify all gap-dependent comparisons, groups and threshold/cumulative constants; the probabilistic argument is analytical.
