# The dense binade-boundary pure RNE spectrum is not quarter-circle

Take n×w and w×n positive stored mantissa matrices with all entries independent. The two populations are uniform on variable-endpoint intervals of their [1,2) grid with limiting widths positive. Let H=2^(p−1), w dyadic, w→∞, w≤n^A for some fixed A, and log H/log n→∞. Tune their exact stored product mean μ_H so √w(μ_H−2)/σ→τ finite, where σ is the limiting standard deviation of one product. Compute each output with actual p-bit nearest-even products and a balanced nearest-even addition tree (no exact seed, artificial randomized rounding, or phase-word replacement in the real computation). Let E be the error from the exact stored-operand matrix product and Δ=2w/H.

**The empirical singular-value law of E/(Δ√n) converges in probability to a deterministic compactly supported law ν_τ. For every finite τ, this law is not quarter-circle at any scale.** In particular its fourth moment strictly exceeds twice the square of its second moment. The mechanism is not nonzero entrywise error covariance: it is a nonconstant variance profile carried by shared input row/column macroscopic sums. The same distinct outputs have **zero limiting covariance**, but outputs sharing either endpoint have **strictly positive limiting covariance of their squared normalized errors**. Interior means in 3ab0ec99… give a constant profile and the ordinary quarter-circle. This theorem concerns the empirical law, not its sharp largest-singular-value limit, nor a practical p threshold.

## 1. Explicit random-variance kernel from shared operands

Use a Gaussian dyadic tree X, with independent standard normal variables on every fixed depth and upward normalized addition (g_parent=(g_left+g_right)/√2); use one independent copy X_i per active input row, Y_j per active input column, and Z_ij per active edge. If the limiting means and variances of the two operands are m_a,m_b and v_a,v_b, respectively, put

    σ²=m_b² v_a + m_a² v_b + v_a v_b,
    a=m_b√v_a/σ,   b=m_a√v_b/σ,   c=√(v_a v_b)/σ.

All three coefficients are positive and a²+b²+c²=1. For edge (i,j) the joint Gaussian macro limit at node v of depth d is the sign of

    a X_i(v)+b Y_j(v)+c Z_ij(v)+τ·2^(−d/2).

Indeed expand each centered product into the three orthogonal centered terms m_b·(A−m_a), m_a·(B−m_b), (A−m_a)(B−m_b), first with their true stored means. Across any fixed family the last terms have exactly zero cross covariance between distinct edges, even those sharing an endpoint; they also have zero covariance with each row and column term. Independent lanes and a bounded triangular CLT give joint Gaussian convergence on every finite dyadic macro tree (apply CLT at the joint finest fixed depth). Thus independent Gaussian roles here describe a limit, not the original product lattice.

For a fixed resulting color geometry G, let V(G) denote the variance of the conditional arithmetic parity-tree law of 05b1c493… §§2–3. This is a bounded measurable function on the color tree, using uniform phase bits conditional on G. Explicitly it is the sum of the direct conditional variances at all nodes. A node at depth d has squared-grid weight 4^−d if U and 4^−d/4 if L; its local variance is T/4+J/16 in its own grid units, with q's, T and J specified in that source. Conditional covariances between distinct direct errors are zero because the martingale reveal order exposes only lower transcripts before each local mean calculation; it does not condition independently on all internal states of a branching tree. The per-node variance at U or L in common above-grid units is at most 15/128 after parity washout; thus 0<V(G)≤15/64. Fixed-depth plus finite-washout truncations approximate V uniformly: the missing direct levels contribute O(2^−h), and the starting parity bias incurs O(2^−t) on the weighted retained variances.

For independent Gaussian dyadic trees X,Y,Z define the bipartite kernel

    W_τ(X,Y) = E_Z [ V(color(aX+bY+cZ+τ·2^(−depth/2))) ].

An equivalent definition of ν_τ uses only its even moments. For each rooted ordered tree T with k edges, assign independent X's to its even-distance vertices and independent Y's to its odd-distance vertices. Give each edge W_τ of its endpoint pair. Then

    M_(2k)(ν_τ) = Σ_{ordered rooted T with k edges} E ∏_{uv∈T} W_τ(X_even,Y_odd).     (1)

The convention roots at an input row, as in trace(EEᵀ)^k. Formula (1) is the standard bipartite variance-profile trace expression (cf. [Zhu, Theorem 3.2 and Gram applications](https://arxiv.org/abs/1806.11246)); the new step is identifying and transferring a nonconstant profile from the physical deterministic rounding operator, not the graphon probability theorem. Moments bound by Catalan_k(15/64)^k, so any such limit is supported on [0,2√(15/64)] and is determined by these moments.

## 2. Transfer trace moments without assuming finite-precision independent entries

Freeze the coarse operand labels simultaneously for the matrix, with η≈H^−1/16 and comparable bucket sizes as in 05b1c493…. Match all physical grids to exact lower-corner macro schedules except on an event of probability O(n² w(ηw+H^−1)); this estimate uses no cross-output independence. Every input interval length has a fixed positive lower bound asymptotically. Because H is superpolynomial in n and w≤n^A, this failure is smaller than any fixed inverse power of n. Also each actual normalized error is bounded deterministically by C(1+log w). There are no macro anomalies after replacing the physical tree by the frozen fixed-grid tree, even if a root crosses the boundary; all color information is kept, unlike an interior-mean deterministic schedule.

For a fixed trace moment and its square, use a dyadic mesh of H-unit spacing ρ≤n^−(2k+4) on period M=16w, with separate singleton endpoint labels. The actual raw product modulo M is X_i Y_j/H in H-units (here X_i,Y_j denote raw mantissas in a lane). Mesh midpoint replacement leaves every rounded leaf counter unchanged and moves the root error by at most ρ/4 in normalized units. A trace of degree 2k or its square has normalized number of words at most n^(2k); their values and absolute differences are bounded by the fixed powers of C(1+log w), times the appropriate mesh perturbation for a difference. Thus this deterministic perturbation is negligible. The endpoint treatment preserves ties exactly, and odd reflection preserves the quantized reference.

On any fixed list of d≤4k distinct edges in one lane, conditioned on all coarse labels, the joint phase distribution has TV from independent uniform-phase mesh labels bounded by H^(−c_d) for some c_d>0. To check the dependence among actual edges, in a nonzero character choose a participating edge (i,j), condition on all other fine variables, and retain the bilinear phase θ X_iY_j+αX_i+βY_j+γ with θ=h_ij/(MH), exactly as §2 of 3ab0ec99…. Uniform clipping bound O(H^−1/4) for |h|≤H^(1/4) follows from ℓ≈H^(15/16), M=H^o(1); arbitrary α,β are permitted. Independent Fejér ramps in the fixed d dimensions give rectangle discrepancy O_d(H^−1/12+H^−1/4 log^d H), including atoms. The O((M/ρ)^d) mesh boxes are polynomial in n, hence H^o(1). The bound is uniform conditional on labels. Lanes then add at most w H^(−c_d) TV. A trace expectation or its square uses only n^O(k) monomials, and each is bounded by the fixed powers of C(1+log w); all comparisons therefore vanish. This is a short-list argument, not TV for the entire matrix. It needs only log H/log n→∞ for fixed k and does not make a logarithmic-order-moment claim.

The reference uses independent quantized continuous raw phases for all edges conditional on exactly those shared coarse operands. Every reference entry is conditionally centered by phase negation (including the independent leaf errors), and has all fixed conditional moments bounded uniformly. For the latter, each level has independent disjoint nodes, each direct error is centered by phase negation and bounded by C·2^−d normalized units; its sum has L^r norm O(√r 2^−d/2). Sum this geometric sequence over depths, with no cross-level independence needed. Its conditional variance differs uniformly from the finite color approximation to V by g(h,t)=O(2^−h+2^−t) if the leaf term is excluded and h,t are fixed, by the mixed-grid finite-phase arithmetic. Including the aggregate leaf error costs O(w^−1/2) in variance by the L² triangle bound and uniform second moments (leaf error may correlate with future errors). The mesh does not change any higher transcripts; exact reflection and the uniform continuous-phase counter experiment apply. Thus for every fixed finite list of edges, products of their conditional variances converge in expectation to products of V(G_ij) with the joint macros in §1 (fix h,t, take n→∞, then t,h→∞). Given X_i,Y_j the separate Z_ij are independent, yielding precisely the W_τ product in (1). The same proof gives the finite-edge error moments stated above, without treating any fixed entry as Gaussian.

Expand n^(−k−1) trace[(E Eᵀ/Δ²)^k]. Reference words with any edge traversed once vanish by conditional centering. The support graph of a word is connected; if every edge appears at least twice there are at most k distinct edges and at most k+1 vertices. Words with fewer than k+1 vertices vanish after summing because of the uniform moment bound. Equality means a tree with each edge used exactly twice, and contours are counted once by the rooted ordered trees of (1). For variance, two words on vertex-disjoint graphs are independent even unconditionally: they use disjoint operand row and column arrays, as well as independent mesh phases. For words sharing a vertex the union is connected. Nonzero terms in either covariance summand have no singleton edge in the union, hence at most 2k+1 vertices for length 4k. The normalized total is then O_k(n^−1). This proves convergence in probability of all fixed even empirical moments. Tightness and moment determinacy for the squared singular values give the asserted law (higher even moments prevent escape in each fixed moment). No theorem for independent entries was applied directly to the physical matrix.

## 3. Strict failure of the quarter-circle and the visible correlation signature

Put

    d_A(X)=E_Y W_τ(X,Y),   d_B(Y)=E_X W_τ(X,Y),   M_2=E W_τ(X,Y).

The first two tree shapes yield exactly M_4=E d_A(X)^2+E d_B(Y)^2. Thus

    M_4−2 M_2² = Var[d_A(X)] + Var[d_B(Y)].                    (2)

The two summands are the limiting squared-error covariances of a pair sharing a row and a pair sharing a column, respectively. Their ordinary covariance tends to zero by centered phases conditional on the macro labels, not by treating the errors' magnitudes as independent.

To show d_A is nonconstant, condition on X(root)=x. Conditional every fixed finite array X(v) is x·2^(−depth/2) plus a centered Gaussian tree bridge independent of x, while the other Gaussian roles are unchanged. Sending x→+∞ (respectively −∞) makes all colors in any fixed finite portion U (L) with probability→1 because a>0. The uniform variance cutoffs then give

    E[d_A(X)|X(root)=x] → (√2−1)/2           as x→+∞,
    E[d_A(X)|X(root)=x] → (√2−1)/8           as x→−∞.

This version of the conditional expectation is continuous in x, again by finite-depth no-atom thresholds and uniform approximation; independent cZ already supplies nondegenerate variance even at the root. Thus it cannot be a.e. constant for Gaussian x. Repeat using b>0 for d_B. Both terms in (2) are strictly positive. A quarter-circle of any scale has M_4=2 M_2², so no rescaling by the entry variance can fix the law. This is an averaged spectral effect of genuine operand sharing: replacing each edge's macro tree by an iid copy of the same single-entry macro law would keep M_2 but erroneously force M_4=2M_2².

## 4. Replay and scope

Run python3 verify_dense_pairwise_rne_binade_boundary_nonquarter_graphon.py. The replay uses literal stored product and pairwise RNE arithmetic on matrices and separate Gaussian shared-edge variance tests; no diagnostic at small precision asserts the high-precision theorem's asymptotics. This theorem does not establish a local law or exact norm, extend to FMA or cancellation, or prove that general variance-profile random matrix theory is new.

Saved replay: 44,168 canonical walk shapes through k=6 with exact Catalan counts and a rational 2×2 kernel identity. The independent finite-depth Gaussian profile (12,288 samples) found positive square covariance ≈0.000975 (shared row), 0.001613 (shared column), versus −0.000026 for the reshuffled no-sharing mutant. Its M_4/M_2² estimate is 2.1551. Across 12,582,912 actual rounded products (n64,w512,p20), the ratio averaged 2.1997 at the boundary versus 2.0083 inside the binade, with the physical squared-error covariance matching the predicted direction and approximate scales. This is diagnostic only; strictness is analytic.
