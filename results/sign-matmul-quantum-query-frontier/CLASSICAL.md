# Classical sign-input query and cumulative-space lower

24 December 2026. This is the iid-sign distributional lower used in the complete cancellation-dependent theorem. The proof uses literal ±1 matrices, arbitrary adaptive read and write orders, finite writable bits and no readable outputs. It does not rely on a Gaussian input or unbounded real words.

Let A in {−1,+1}^{m×k}, B in {−1,+1}^{k×l}, with immutable raw input, append-only unread outputs in arbitrary order, and all live writable classical bits counted. The ordinary real product must be approximated in Frobenius norm to any fixed epsilon<1 relative to ||AB||F on the promise K<=30 sqrt(k) and AB!=0, with per-input success >=2/3. Put N=max(m,k,l)+2, k/log N→infinity, ml/log N→infinity for the main cumulative statement (includes every fixed positive polynomial aspect). Classical computation and adaptivity between queries arbitrary. Write t raw-entry reads on a path, C cumulative incoming bit lengths over read boundaries, and U=C+t log N. On successful paths under **independent actual uniform input signs**, outside o(1) probability,

      t=Omega_epsilon(mk+kl),         t U + U²/k² = Omega_epsilon((mkl)²).        (1)

Hence peak S classical bits and worst-case T satisfy

      T=Omega_epsilon(mk+kl + mkl/(sqrt(S+log N)+(S+log N)/k)).                (2)

The input alphabet is literally two signs, with no hidden precision. Upper classical exact tiling matches exponents up to log-sized accumulators; in the large-space short-inner regime panels themselves are one-bit and exact accumulators need O(log k) temporary bits.

**Quantum separation on the same one-bit inputs and bounded cancellation:** with a coherent read-only entry oracle, total O(log² N) writable bits/qubits and distinct write-only classical outputs, amplitude estimation gives O(ml min(k,sqrt k/epsilon) log N) raw queries for K<=30 sqrt(k) (fixed epsilon, high overall accuracy). In square shape this is O(n^{5/2} log n) vs classical Ω_epsilon(n³/log n) at the same O(log² n) total writable state, including adaptive classical output order. Thus an asymptotic n^{1/2}/polylog polynomial quantum query advantage, even on a distribution of exact one-bit inputs on which the classical bound is distributional. This is not a comparison to unrestricted-memory algorithms and does not remove the need for an ideal coherent input oracle. The quantum upper moreover holds for each promised sign input, not only iid signs.

## 1. Exact sign norm and rectangular spectral event

Both input squared Frobenius norms are deterministic mk,kl. Conditional on B each A row is independent Rademacher; the conditional product squared norm expectation is m tr(B B^T)=mkl, its variance <=2m||B B^T||F² by expanding independent signs (diagonal terms deterministic, off-diagonal terms pair). Exact fourth-moment expansion gives E||B B^T||F²=kl(k+l−1). Hence relative variance <=2(k+l−1)/(mkl)=o(1) under the growth assumptions, so ||AB||F²=(1+o(1))mkl in probability. The promise holds with probability 1−o(1), and successful predictions Z have squared error <=(1−g+g/100)mkl on these norm events for large N, where g=1−epsilon².

Use a spectral trace-pruning argument for the actual Rademacher matrices. For either bank M=B or M=A^T (k rows, w columns), every submatrix H=M[I,J] with |I|≥(1−delta)k and d=|J|≥1 has exact tr(H^T H)=|I|d≥(1−delta)kd. Choose delta>0 small relative to g. For q=floor(tau min(k,d))≥1 the function f_q(H)=(sum_{j=1}^q sigma_j(H)^2)^1/2 is **convex**, 1-Lipschitz in all H entries in Euclidean metric: it is max_{V^T V=I_q}||HV||F, a maximum of norms of linear maps. For a fixed I,J, E||H||op<=C sqrt(k+d) via the two 1/4 nets and subgaussian Rademacher linear forms, hence Ef_q<=C sqrt(2tau kd). Choose tau>0 sufficiently small depending only on g, so Ef_q<=sqrt(gkd/256). The classical Talagrand convex-Lipschitz concentration inequality on the independent product cube gives

      Pr[f_q(H) >= sqrt(gkd/16)] <= exp(-c_g k d)

for sufficiently large k. Explicitly one may use the version centered at a median with absolute constants; mean differs by O(1) via integration, which is absorbed in the sqrt(kd) threshold. This applies to the actual product sign distribution with its independence, not to an approximate Gaussian model. Classical source: Talagrand, Concentration of measure and isoperimetric inequalities in product spaces (Publ. Math. IHES 81, 1995); modern derivation in the discussion of convex Lipschitz concentration in Rudelson–Vershynin, arXiv:1306.2872.

Union over all choices I omitting at most delta k rows and all J size d: count exp(k Hbin(delta)) N^d. Shrink delta so Hbin(delta)<c_g/4 (tau and c_g previously fixed) and k/logN sufficiently large. The resulting sum over d and both banks is exp(−Omega_g(k)) (up to absolute factors). On this simultaneous good event G, remove q largest eigendirections of H^TH if q>=1. Their total energy <=g kd/16. For q=0 remove none. Since delta<=g/16, the projected covariance Gamma_H obeys

      tr Gamma_H >= (1−g/8)kd,      ||Gamma_H||op<=L_g(k+d).

Indeed when q>=1, q>=tau min(k,d)/2, so the largest remaining eigenvalue <=(gkd/16)/q<=g max(k,d)/(8tau). For q=0 the trace<=kd≤max(k,d)/tau. This is exactly the full-rectangle spectral property, including d≫k where there is no full-rank lower singular bound. Also both whole banks obey op norm²<=C(k+w) with probability 1−o(1), by the same 1/4 net argument; intersect this into G for use in compulsory reads (or use it separately).

## 2. Affine Rademacher lower-tail substitute

Let ξ have independent signs, M any real matrix independent of ξ (possibly rectangular and singular), and a any fixed prediction shift vector. Write t0=||M||F², lambda=||M||op². For fixed 0<eta<1 and t0>0,

      Pr[||M ξ+a||² < (1−2eta)t0]
               <= 3 exp(−c_eta t0/lambda).

To prove, E||Mξ||²=t0. Apply Hanson–Wright to ξ^TM^TM ξ, with ||M^TM||F²<=lambda t0 and ||M^TM||op=lambda, obtaining lower deviation by eta t0 probability <=2 exp(−c eta² t0/lambda). If a=0 this suffices. Otherwise the linear sign sum 2 a^TMξ is centered subgaussian with variance proxy 4||M^T a||²<=4lambda||a||². Probability it is below −||a||²−eta t0 is <=exp(−(||a||²+eta t0)²/(8lambda ||a||²)) <=exp(−eta t0/(2lambda)), using (x+y)²/x>=4y. When neither event holds, expanding norm square yields >=(1−2eta)t0. This proves the asserted uniform shifted small-ball estimate without independent rounding errors, and includes all possible means. Primary Hanson–Wright statement: Rudelson & Vershynin, Hanson-Wright inequality and sub-gaussian concentration, arXiv:1306.2872v3, Theorem 1.1.

Use the query-window combinatorial partition in Appendix A below (same physical signs, arbitrary chosen query transcript). Fixed input-independent guessed configuration/seed, Q<=c_g k sqrt(r) reads, r distinct consecutive output chunk. Mark bad endpoint if >=delta k queries to its row/col or if degree>D=ceil(64 sqrt(r)/sqrt(g)); see Appendix A for all constants. Both-bad edges tiny; orient remainder to good endpoint and discard tiny of two classes. If chunk error²<=theta k r, theta=1−3g/4, one retained class F has |F|>=g r/128 and average error²<=(1−g/2)k. Conditional on complete query transcript and full opposite bank, unqueried signs on chosen side remain independent actual signs. The event that the opposite bank satisfies Section 1 is included inside the rare success probability. Project each row's d_i<=D selected output coordinates by G's high-spectrum deletion projection. Define M as the block diagonal linear map from whole unqueried-row sign vectors to these projected coordinates. Then t0>= (1−g/8)k|F| and lambda<=L_g(k+D). With eta=g/16, (1−2eta)t0 >= (1−g/8)² k|F| > (1−g/2)k|F|. Section 2's bound gives rare probability exp(−c_g k |F|/(k+D))<=exp(−c'_g min(r,k sqrt(r))). Union the two possible classes. This holds uniformly over guessed independent initial configurations and seeds, and all legal r,Q. The opposite bank conditioned event is used inside the rare bound; the exceptional probability of G is never multiplied by the number of guesses.

Thus the state-union and reverse greedy partition of Appendix A applies (large-space short-inner charge included). For completeness the reverse cuts use u_a=s_a+20log N, phi=k sqrt(u)+u; latest start a with phi(u_a)<=b-a for ending b; all intermediate states violate this condition, so ell²<=4 sum phi along window. Full chunk length ceil(C(ell/k)^2) suffices for rare-state union, one leftover per window. Initial known-state prefix costs O(log N); errors on all full chunks >theta k times chunk cardinality, success total error <=(1−g+g/100)mkl so leftover count Ω_g(ml), forcing ml<=O(log N+sqrt(tU)/k+U/k²). Absorb initial term and square to get (1)'s cumulative assertion. This argument's union over starts/lengths/output offsets/sizes and guessed state strings is valid for adaptive output order; Appendix A gives the polynomial test count and geometric state-count tail.

## 3. Compulsory reads on the SAME sign distribution

Every input entry is ±1, including the compulsory-read hard distribution. Fix the initial independent seed and condition on complete query transcript. Suppose at most delta_1 mk distinct A entries were read, with delta_1<=g/32. Reveal the entire opposite B after that transcript. Each row's unqueried A variables remain independent signs; product error across all ml outputs has affine-sign form. Its full covariance linear map has trace t0 exactly l times the unqueried A-entry count (every B entry squared equals one), so >=(1−delta_1)mkl, and its maximum squared singular value lambda<=||B||op²<=C(k+l) on the opposite bank good event. Use Section 2 with eta=g/16. Successful error threshold (1−g+g/100)mkl is strictly less than (1−2eta)t0. Conditional probability of that small error while B good is <=3 exp(−c_g mkl/(k+l)). Since both ml and mk grow, mkl/(k+l) grows; integrate conditional transcript including B's good event, and add its exceptional probability just ONCE for this whole-run argument (no guessed-state union). Hence successful runs read at least delta_1 mk distinct A entries outside o(1) probability. Reverse roles for kl. This completes the compulsory floor on the same distribution, not just another promise witness. Average independent seeds, and use worst-case t<=T, C<=t S to obtain (2). 

Classical exact bit-space upper: output tiles side b require O(b² log k + b + log N) bits including integer partial sums, with reads O(mk+kl+mkl/b). Alternatively input row/column panels complete in inner dimension require only O(k b + log N) bits because each raw stored sign takes one bit; one O(log k) accumulator gives each tile output. Thus upper query exponents match (2); the high-space short-inner regime S≫k² and feasible at least O(log N) control overhead matches raw read-cap constants in bit units. No actual bit arithmetic runtime claim.

## 4. Quantum upper with actual one-bit signs, no heavy enumeration

For each (i,j), z_h=A_ih B_hj is exactly ±1; querying z_h costs a constant number of input-sign oracle calls (calculate sign XOR and uncompute two bits). Prepare uniform inner address and mark z_h=+1. Let a be the fraction plus marks. Product entry = k(2a−1). Standard amplitude estimation on this Bernoulli event with q applications achieves |a_est−a|<=2pi sqrt(a(1−a))/q+pi²/q²<=pi/q+pi²/q² with probability >=8/pi². Take q=C K0/epsilon (or exact dot if this exceeds k) for sufficiently large C. Then the entry error <=epsilon k/K0, including rounding reserve. Repeat O(log N) times with median phase integer, using O(log² N) bits/qubits for amplification plus address/counters. With K0=30 sqrt(k) and fixed epsilon, q=O(sqrt k); output one classical scalar estimate, discard state, then next entry. No prior output is read. Simultaneous high-probability correctness follows by union bound after boosting each cell failure to O(N^-6). On any promised sign inputs the norm product ||A||F²||B||F²=m l k², so exact scalar budget gives

      sum_ij error² <= ml (epsilon k/K0)²
                     <= epsilon²||AB||F².

No rescaling or heavy-term enumeration required; no approximation of real-valued oracle entries. For square n and S=O(log² n), classical T>=Ω(n³/log n) while quantum O(n^{5/2}log n) queries. This separation applies to actual one-bit stored arrays. Its source is the new robust distributional classical lower, not a purported improvement of old quantum scalar counting.

## 5. Prior and exact replay

Primary fresh Dec24 arXiv/GitHub/2025–26 gates: exact quantum binary MM time-space 2401.05321v3/SIAM2026 is for **exact field** output (not relative Frobenius norm of real product, so its no-advantage result does not contradict this separation). Chen–Gilyén–de Wolf 2405.14765 approximate vector/product time with other error guarantees and intermediate memory; MFCS2026 AMM max-norm/data access; 2602.04386 output-relative AMM non-space runtime; 2612.16272 quantum MM verification under sparsity, not full classical output. Scalar amplitude estimation from BHMT quant-ph/0005055 explicitly known. No equal-scope relative real-product state/query lower and quantum advantage for actual finite stored one-bit matrices found. Not a hardware result, not a new scalar arithmetic exponent.

Run bash replay.sh. Exact integer/rational controls verify trace/variance moments of literal sign matrices, affine-shift inequality and sparse-query covariance trace, and scalar-to-global error budget. The tail probability estimates use the stated concentration theorems, not simulation.

## Appendix A. Shared combinatorial and charging argument

Fix error gap g=1−epsilon² and theta=1−3g/4. Use the constants delta from the sign spectral event in Section 1 and c_g sufficiently small.

For the literal query transcript and chunk output indices, mark an A-row or B-column bad if it received >=delta k distinct queries in the window, OR its degree in the chunk's simple bipartite graph exceeds D=ceil(64 sqrt(r)/sqrt(g)). Each side has at most Q/(delta k)+r/D bad vertices. Set c_g<=delta sqrt(g)/64. Hence both-bad edges are at most (Q/(delta k)+r/D)^2<=g r/1024. Assign every remaining edge to its good A endpoint if present, otherwise its good B endpoint. There are exactly two disjoint classes, F_A and F_B, with read-light designated endpoints of degree <=D. Discard classes of size <g r/128, losing <g r/64, so retained edges total >=(1-g/32)r. If the total chunk error is <=theta k r, some retained class F has average squared error <=theta k/(1-g/32) <=(1-g/2)k, and |F|>=g r/128. Sides and class sizes are deterministic given the query transcript; no postselection using errors.

### Reverse greedy query windows

First fix a seed. We may restrict attention to actual runs with t<=N³ queries; longer runs already satisfy (1) because U>=t log_2 N and mkl<=N³. All query starts, lengths, r<=ml, and chunk offsets<=ml can therefore be unioned over polynomially many tests. A guessed start of length s has at most 2^{s+1} possibilities, including machine control (the independent random seed and read index may be fixed additionally). If a guessed start is unreachable, run the prescribed window anyway; the rare-chunk estimate proved in Section 2 tests only existing distinct-output chunks. Use only tests with Q<=c_g k sqrt(r) and

        min(r,k sqrt(r)) >= M_g(s+20 log_2 N).

Choose M_g large enough that the state-count geometric sum converges and the polynomial union is o(1). For example take c'_g M_g sufficiently large (>=10) and increase it to absorb the fixed number of polynomially many tests. This shows simultaneously, with probability 1-o(1) on G, that every such actual chunk has squared error >theta k times its size. This is a union over independent guessed starts, not conditioning on the actual input-dependent state. The conclusion persists on averaging independent seeds. No t cap beyond N³ on the analyzed paths is necessary.

We describe the reverse window partition; it is chosen in the proof after observing the path, legal because all tests were unioned. Index boundaries a=0,...,t-1 immediately before each read; the outputs of the time before/after reads may be assigned consistently to one contiguous query interval, attaching all outputs preceding the first read to its first interval and the post-last-read outputs to the last. The incoming initial state is input-independent. Write u_a=s_a+20 log_2 N and phi(u)=k sqrt(u)+u. Starting at b=t, find the LATEST a<b such that phi(u_a)<=b-a. If it exists choose window [a,b), length ell=b-a, and set its chunk length

        r=ceil(D_g (ell/k)^2),

where D_g is a sufficiently large gap-dependent constant. It satisfies ell<=c_g k sqrt(r) and min(r,k sqrt(r))>=M_g u_a, since ell>=k sqrt(u_a)+u_a. If r>ml just regard the whole interval's output as a leftover, of size <r. Otherwise split its consecutive distinct outputs into full r-chunks and one leftover. Continue with b=a.

For each such interval and every a<c<b, maximality of a gives phi(u_c)>b-c. Thus ell>=2 for large k and

        ell² <= 4 sum_{c=a}^{b-1} phi(u_c).

The total leftover capacity of these windows is O_g(sum_a phi(u_a)/k²); ceilings absorbed since ell>=k. This is the essential difference from simply applying a fixed-length offset to a nonlinear r(s): isolated large states cannot be charged quadratically without charging the long preceding state-boundary region. If no qualifying a exists, the remaining initial prefix [0,b) is handled using the known initial configuration, not its state size. For the initial known state use union tests with state-count zero and threshold M_g 20 log_2 N, and note b<phi(u_0). To ensure b=O(k sqrt(log N)+log N), set u_0=20 log_2 N in the backward search, regardless of actual known constant initial state's storage. This never changes the legitimate union count or increases C. The final prefix therefore takes chunk size

        ceil(D_g[(b/k)^2+20 log_2 N+(20 log_2 N/k)^2]),

which satisfies the test conditions and costs O_g(log N) leftover under k/log N→infinity. If t=0, test the whole output with fixed initial state, Q=0 and r=ml (ml/log N→infinity); it is excluded by the successful global error bound stated in Section 1 and the rare-chunk estimate proved in Section 2. Initial outputs can also be attached to a zero-length prefix, applying the same known-state test.

On a successful path on the good norm and union events, the successful global error bound stated in Section 1 and the fact every full chunk has error squared >theta k times size imply that the total leftovers contain at least (g/5) ml positions. Combining the window lengths and Cauchy–Schwarz,

        ml <= O_g( log N + k^{-2} sum_a phi(u_a))
           <= O_g(log N + sqrt(t(C+t log N))/k + (C+t log N)/k²).

Under ml/log N→infinity absorb the additive term. Squaring and using (x+y)^2<=2(x²+y²) proves (1), with log base absorbed into constants. The good norm event and G occur with probability 1-o(1), as does the fixed-state union (uniform in seed). The input distribution is iid literal signs; the uniform per-input success hypothesis provides nonvanishing probability of successful promised runs outside the negligible exceptions. In particular with t<=T, C<=t S, (1) implies the interaction term in (2).

