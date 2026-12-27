# The sharp logarithmic sparsity lower bound for unrestricted oblivious subspace embeddings

27 December 2026. **Classical randomized numerical linear algebra.** We close the logarithmic lower-bound gap for fixed-distortion two-sided oblivious subspace embeddings (OSEs), at linear embedding dimension, in the unrestricted distribution model. No independence, equal magnitudes, isotropy, support-overlap assumption, or sign symmetry is imposed. The result even applies to the expected average column sparsity, rather than the maximum column sparsity. We also obtain a precision/dimension/confidence tradeoff with an explicit finite capture bound and with ambient dimension only a constant multiple of the embedding dimension.

We use the squared singular-value formulation. For fixed numbers 0<a<b, an OSE of rank r, failure δ, is a distribution of k-by-n real or complex matrices S such that for every fixed n-by-r isometry Q,

    Pr{ a I_r <= Q* S* S Q <= b I_r } >= 1-delta.             (A)

In the complex case it is enough for the lower bound to assume (A) on coordinate isometries, interpreted as complex subspaces. Put τ=(b-a)/b; all unnamed constants in the following theorem depend only on b/a. For the usual (1±ε) norm distortion take a=(1−ε)^2 and b=(1+ε)^2, so τ=4ε/(1+ε)^2.

**Theorem.** Suppose r<=k, n>=ceil(32 b k/a), and T is any fixed k-by-n matrix with average column sparsity at most s, with s>=1. Let R be a uniform r-subset of input coordinate labels, and let T_R denote its column restriction. There exist constants c,C>0, depending only on b/a, such that if 2+C τ s<=r/2, then

    Pr_R{ T_R* T_R is NOT in [a I_r,b I_r] }
       >= c min(1, [k/(s(1+τ s))] (r/(C k))^(2+C τ s)).    (1)

The proof gives a stronger explicit formula (6) below. In particular at fixed a,b, fixed K>=1, k<=Kr and s<=c' log r, the failure probability tends to ONE, uniformly in T. Consequently for any random S satisfying (A), even if only E[nnz(S)]/n<=s is required, at fixed a,b, k=Θ(r), and δ<=1/5,

    s >= c_{a,b,K} min(r,log(r/δ)).                          (2)

The fixed-confidence bound is Ω(log r), removing the known loglog loss, even without isotropy or any regularity. At sufficiently large fixed k/r the previously known real SparseStack upper bound of Heidary gives O(log(r/δ)) at fixed accuracy. In the range log(1/δ)=O(r) this matches (2). More generally at fixed a,b, for any k>=r and the same ambient requirement, the unrestricted expected sparsity obeys

    s >= c_{a,b} min(r, log(r/δ)/log(e k/r)).                 (2a)

Counted sparsity is that of the literal matrix, not its arithmetic circuit.

For variable precision, the finite bound (1) is uniform for all 0<ε<=1/8 (a,b as above). One explicit consequence is: fix K,B>0 and 0<h<1/3. If r^(-h)<=ε<=1/8, r^{-B}<=δ<=1/5, k<=K r/ε², and n>=ceil(32 b k/a), then every distribution in (A) requires

    E[nnz(S)]/n >= c_{K,B,h} log(r/δ)/(ε log(e/ε)).           (3)

Do not remove the denominator in (3). At polynomially small ε the earlier independent-block SparseStack precision lower can be stronger for THAT distribution, and the newly proved two-sided upper at polynomial precision has square-root-log sparsity. This is a general lower bound, not an unrestricted matching upper throughout the variable-precision range.

## 1. Deterministic mass groups with small total incidence

Work with a fixed T. Call a label good-norm if a<=||T_i||²<=b, where T_i is its actual column. If at least n/4 labels are not good-norm, a uniform r-subset avoids all these labels with probability at most (3/4)^r. Every set containing one fails (A) on a coordinate vector. Otherwise more than 3n/4 labels are good-norm. By the assumed total number of nonzeros at most sn, at most n/4 labels have support cardinality greater than 4s. Hence at least n/2 labels satisfy BOTH conditions, and call these good labels.

Put N=ceil(32 b k/a). Sample uniformly an intermediate N-subset V of the n input labels, then uniformly an r-subset R of V. The marginal R is uniform among all r-subsets of the actual n input coordinates. The good-label count in V has mean at least N/2, variance at most N (hypergeometric negative dependence), so with probability at least 1−16/N the good label count is at least N/4. This intermediate sample is independent of the later choice of R. It is not assumed to be a balanced submatrix of T.

Fix any intermediate V with at least N/4 good labels. For each physical output coordinate j=1,...,k, list its nonzero squared entries w_{ji}=|T_{ji}|² for GOOD labels i in V, in any order. Greedily accumulate a new group of labels until the accumulated mass strictly exceeds 2b; then close the group and start another. A closed group has mass W in (2b,3b], because each individual w_{ji}<=b. The terminal, unclosed group has mass at most 2b. Each group consists of source labels in a single actual output coordinate; the grouping does not alter any coefficient or eliminate other coordinates.

Total mass in the good labels is at least aN/4>=8bk. At most 2bk is discarded in the terminal groups. Each closed group has mass at most 3b, implying at least 2k closed groups. Their total number of label incidences is at most 4sN, even if a single source participates in groups from many coordinates. Put

    L=ceil(4sN/k).

At most k closed groups can have cardinality >L (indeed fewer than k by strictness). Consequently at least k closed groups have cardinality <=L. Also each good label belongs to at most 4s closed groups, because different groups in the same physical coordinate are disjoint, and the actual source support is at most 4s. No control of pairwise intersections between supports is needed.

## 2. Short weighted Rayleigh witnesses, without sign or overlap hypotheses

Fix one of the retained groups G in coordinate j and write m=|G|<=L, W=sum_{i in G}|T_{ji}|²>2b. Necessarily m>=3. For each subset J of G, let x_J be the vector in the column-label space with entries conj(T_{ji}) on J and zero elsewhere. All its nonzero-labelled coefficients are physical conjugated entries. In particular its squared norm is the sum of those weights. Define the shifted quadratic

    F(J)=||T x_J||²-b||x_J||².

On G, the output coordinate j of T x_G equals W literally, so ||T x_G||²>=W². Its diagonal contribution D=sum_{i in G}||T_i||² |T_{ji}|² is in [a W,b W]. Thus the sum of ALL ordered off-diagonal terms of the quadratic on G is at least W²−bW=W(W−b), even when actual columns have arbitrarily correlated signs and many shared support positions.

Draw J uniformly among t-subsets of G, with 1<=t<=m. Diagonal terms enter with probability t/m and every ordered off-diagonal term enters with probability t(t−1)/(m(m−1)). Taking the literal finite expectation gives

    E F(J) >= W (t/m) [ a−b + (t−1)(W−b)/(m−1) ].            (4)

Take t=min(m, floor(τ(m−1))+2). If t<m, then t−1>τ(m−1); since W−b>b, the bracket in (4) is strictly positive. If t=m, it is at least a−b+W−b>0 because W>2b and a>0. Therefore there exists a concrete J with F(J)>0, and with

    |J|=t <= H:=floor(τ(L−1))+2 <= 2+C0 τ s,                (5)

where C0=4(32b/a+1) suffices since N/k<=32b/a+1 and L−1<4sN/k. This is an upper singular-value witness on the actual subspace of coordinates J. Every larger R containing J also fails (A), by padding the witness with zero coefficients. It is not necessary to know which J maximizes F: its existence is enough for the lower bound. If desired, one can produce such a J in polynomial time in the literal group size by conditional expectations: expose its elements one at a time in a uniform sample without replacement, compute the conditional expectation using the remaining pair probabilities, and choose a next element at least as good as the current mean. Unlike using only the actual physical row norm of the full group, (4) selects a much shorter witness at low distortion.

Choose one such J in each of the at least k retained groups, deterministically given T,V. Count even identical J from different groups separately for the next greedy procedure. Each label occurs in at most 4s chosen witnesses (the original group incidence bound). Select witnesses greedily and delete all others intersecting a selected one. One chosen set deletes at most 4sH sets including itself. There are thus at least k/(4sH) pairwise label-disjoint actual witnesses. This count uses SHORT sets, not whole groups or their numerical output-coordinate supports.

## 3. Exact uniform-subset capture and confidence

Assume H<=r/2. For every fixed short witness J, of cardinality t<=H, the conditional probability of J being included in the uniformly selected r-subset of V is

    (r)_t/(N)_t >= (r/(2N))^t >= (r/(2N))^H,

where (u)_t=u(u−1)...(u−t+1). For two DISJOINT J,J' of sizes t,t', the capture events have nonpositive covariance: conditional on J being included, the remaining r−t labels form a uniform subset of the remaining N−t labels, and (r−t)_{t'}/(N−t)_{t'} <= (r)_{t'}/(N)_{t'}. This includes the case t+t'>r, with joint probability zero.

If Z counts captured witnesses from the disjoint list, E Z>=μ with

    μ=(k/(4sH))(r/(2N))^H.
    Pr_R{failure} >= (1−16/N) μ/(1+μ).                       (6)

Indeed Var Z<=E Z by pairwise nonpositive covariance; Cauchy–Schwarz on Z 1_{Z>0} proves Pr(Z>0)>=(E Z)^2/E Z²>=E Z/(1+E Z). Multiply by the good-intermediate-pool probability. In the alternative many bad-norm-labels case, failure probability is at least 1−(3/4)^r. Thus the unconditional fixed-matrix lower is the smaller of these two bounds. This argument makes no independence assertion for uniform sampling and subtracts no additive small error from a rare successful witness. Together (5),(6) imply (1), with constants adjusted and sufficiently large r.

For fixed a,b, k<=Kr, if s<=c' log r with c' sufficiently small, H<=2+C0τ c' log r and μ grows at least as a positive constant times r^(1/2)/(log r)^2. The good-pool bound tends to one, proving the claimed uniform near-certain failure. For all 0<δ<=1/5, (6) and even a single short witness also imply H log(2N/r)>=log(1/δ)−O(1) whenever H<=r/2 and the average failure is at most δ. If H>r/2 then s>=c r for fixed a,b. Combining with the constant-confidence lower gives (2) for fixed T's averaged failure, allowing distribution by the argument below. All logarithms are natural.

## 4. Distribution and near-isometric tradeoff

Uniform coordinate subspaces are a distribution independent of the sketch. In (A), their average failure probability, also over S, is at most δ. If only E[nnz(S)]/n<=s is assumed, Markov gives Pr{nnz(S)/n<=10s}>=9/10. Apply the fixed-matrix bound with this enlarged sparsity budget to every realization in that event. (If s<1, use max(1,10s); for nontrivial asymptotic ranges no change.) The failure averages over both sources of randomness, so the fixed-matrix lower multiplied by 9/10 is a necessary bound for any such OSE. The proof of (2) follows exactly as above; constants absorb the enlarged sparsity and a factor 9/10 in confidence, and expected sparsity less than one is ruled out in the growing lower-bound regime. This is a Yao averaging argument on one common uniform coordinate-subspace distribution, not an input chosen after drawing S. Nothing assumes E[S*S]=I.

For completeness, (2a) follows from the same estimates with no restriction on k/r. Set D=log(e k/r)>=1; then log(2N/r)<=C D at fixed a,b. The expected average sparsity is at least 1−δ, since each single coordinate must have a nonzero column with probability at least 1−δ. If D>=c1 log r for any fixed sufficiently small c1>0, this already gives s>=c2 log(r)/D. Otherwise, supposing s<=c3 log(r)/D, use s'=max(1,10s) on the Markov event. Then H<=2+C0 τ s' and μ>=c k/(s'H) exp(−C D H). Choose c1 and then c3 sufficiently small so C D H<=(log r)/2; since s'H=O((log r)^2), μ→∞. This contradicts δ<=1/5 and gives the constant-confidence term. For the confidence term, whenever H<=r/2 we have at least one short witness on the good intermediate pool. Its capture probability at least exp(−C D H), times at least a constant for the intermediate pool and Markov event, implies D H>=c4 log(1/δ)−O(1). The alternate many bad-norm-labels event is even stronger. With H<=C5(s+1) and s>=1−δ, absorb the additive one and bounded logarithms to get s>=c6 log(1/δ)/D. If instead H>r/2 then s>=c7 r. Combining the two terms proves (2a).

For (3), a,b are the usual squared distortion bounds, so all b/a and C0 constants are absolutely bounded in 0<ε<=1/8, and H<=2+C1 ε s. Suppose for contradiction the expected sparsity is at most c log(r/δ)/(ε log(e/ε)), with c a sufficiently small fixed constant depending on K,B,h. On the Markov event use the enlarged s'=max(1,10s). For this s', H<=2+C1 ε s', so H=O(log r), and s'=O_B(log r/ε). Using (6) and N<=C2 k,

    μ >= c2 [r²/(k s' H)] (r/(2C2 k))^(C1 ε s')
       >= c3 [r ε³/(log r)^2] exp(−C3 ε s' log(e/ε))
       >= c4 r^(1−3h−C4 c(B+1))/(log r)^2.

In the second line use k<=Kr/ε² and s' H<=C_B(log r)^2/ε, and in the last line absorb the max(1,10s) case into constants. Choose c so 1−3h−C4 c(B+1)>0. Then μ→∞ uniformly in the stated ε,δ range, so average failure over S,R is at least (9/10)(1−o(1)), contradicting δ<=1/5. This proves (3). The 1/3 precision exponent limit in this particular corollary is not claimed intrinsic; (1) and (6) remain valid wherever their finite witness-size condition holds.

**Prior and novelty gate.** Nelson–Nguyen, [arXiv:1308.3280v1](https://arxiv.org/html/1308.3280), Theorems 10 and 13, already use same-output-coordinate large entry collisions and aligned sums; their stated γ lower cutoff 10 loglog(r)/(α log r) gives the familiar Ω(log r/loglog r) necessary sparsity at k=O(r), for fixed ε and n>=100r². We explicitly credit those mechanisms and do not claim first OSE sparsity lower bound. Li–Liu, [arXiv:2212.02913](https://arxiv.org/html/2212.02913), Theorem 3, improves the joint precision/dimension powers and includes sparsity-dependent denominators; at fixed distortion/constant failure it does not yield Ω(log r) at k=O(r). Their stronger low-sparsity quadratic-dimension regimes are not superseded by this note. The new mechanism is intermediate sampling at dimension scale, mass-based grouping of all entries irrespective of magnitudes, deterministic short weighted Rayleigh witnesses by finite subset averaging, and exact hypergeometric capture across disjoint short sets. This removes the loglog cutoff and works even for expected average sparsity. It is not just the iid bucket maximum. The November Beretta et al. [Optimal Injectivity of the SparseStack, arXiv:2611.12867v1](https://arxiv.org/html/2611.12867v1), §1.4 and its announced two-sided comparison (lines 186 and 231), likewise cite the general Ω(log r/loglog r) lower; the abstract’s Ω(log r) phrasing is not accompanied by a stronger unrestricted lower theorem. The October 2026 Acta Numerica survey [Epperly–Kressner–Nakatsukasa, arXiv:2610.38157v2, §3.4 p.27](https://arxiv.org/pdf/2610.38157v2) explicitly reports the same general lower in its sparse-embedding discussion. Heidary [arXiv:2609.02978v2](https://arxiv.org/html/2609.02978v2) provides the matching linear-dimension real upper at fixed ε; Mai–Rao [2609.22548v1](https://arxiv.org/abs/2609.22548) independently claim optimal general SparseStack upper parameters. Neither upper proves the general lower here. Current 2025–26 arXiv/GitHub searches and direct prior comparisons found no equal-scope general lower already eliminating the loglog cutoff at fixed distortion.

The previous public [independent-block precision lower and overlap-class injectivity lower](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/332df2f8a2dde6b975c3bc105fb8dbfa32dbf7f5/results/sparse-one-sided-injectivity-sharp-sparsity) concern the MINIMUM singular value; this new theorem bounds failure of two-sided OSE through an UPPER singular-value certificate with lower column-norm guards. No unrestricted one-sided injectivity claim follows. The [high-polynomial-precision SparseStack upper](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/37ae9b4ebe595b987be20e8ef7187f350a178673/results/sharp-high-precision-sparsestack-two-sided-embedding) is compatible with (3), which is weaker in that regime. No ordinary MM exponent, hardware, or cryptographic claim.

The exact verifier constructs actual sparse signed and complex rational matrices with unequal supports and magnitudes, partitions literal physical row entries, computes weighted witness image and every finite t-subset expectation, verifies exact hypergeometric probabilities and nonpositive covariance, and checks the greedy incidence ledger and explicit parameter constraints. Finite tests are not a substitute for the asymptotic proof above.
