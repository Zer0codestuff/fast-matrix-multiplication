# The exact sparsity order of independent SparseStack injectivity, and a precision-dependent lower frontier

27 December 2026. **Classical numerical linear algebra.** This note closes the remaining logarithmic lower-bound gap for the ACTUAL fully independent SparseStack distribution, and gives a stronger precision/confidence obstruction for near-isometric one-sided injectivity. Unlike the prior general sparse-matrix lower bound, no ambient-to-rank ratio, arbitrary-overlap hypothesis, deterministic tree packing, or nonuniform entry magnitude issue occurs.

Let \(\zeta,b\) be positive integers, \(k=\zeta b\). Each of the \(r\) columns of the restricted \(k\)-by-\(r\) sketch \(S\) has one entry of magnitude \(1/\sqrt{\zeta}\) in each of \(\zeta\) disjoint blocks of \(b\) rows. Its position in each block is uniform, independently across all columns/blocks, and signs are independent (indeed all lower bounds below allow arbitrary signs). This is exactly the transpose of the fully independent SparseStack applied to ANY fixed \(r\)-coordinate subspace of any ambient \(n\ge r\). We measure injectivity by \(\lambda_{\min}(S^*S)=\sigma_{\min}(S)^2\); \(k<r\) is trivial failure.

**A. Exact constant-order threshold for SparseStack.** For each fixed \(K\ge1\) and \(\alpha\in(0,1)\), there is \(c_{K,\alpha}>0\) such that at \(r\le k\le Kr\), \(\zeta\le c_{K,\alpha}\sqrt{\log r}\) implies

    Pr{sigma_min(S)^2 < alpha} = 1-o(1).

In particular, \(\zeta=o(\sqrt{\log r})\) forces the minimum squared singular value to vanish in probability. Combining with Beretta et al. 2611.12867v1 Theorem 1.1 at a sufficiently large constant \(k/r\), the actual iid SparseStack model requires and admits \(\Theta(\sqrt{\log r})\) sparsity for constant one-sided injectivity at linear embedding dimension. We do not settle the critical CONSTANT in this order, or the general sparse-distribution overlap-model lower bound.

**B. Precision and polynomial confidence.** Fix \(K\ge1,\ a\in(0,1/2)\), and a constant \(A>0\). Uniformly over

    r^(-a) <= eps <= 1/8,       r <= k <= K r/eps^2,
    1 <= zeta <= A sqrt(log r)/eps,

there are constants \(c_K,C_K>0\) such that for sufficiently large \(r\) (depending also on \(A,a\)),

    Pr{sigma_min(S)^2 < 1-eps}
          >= c_K min(1, r exp(-C_K eps^2 zeta^2)).                 (T)

For \(\zeta\le c_K'\sqrt{\log r}/\varepsilon\) the failure probability in fact tends to one uniformly in the stated precision window. Consequently, for every fixed \(B>0\), demanding failure probability at most \(\delta\) with \(r^{-B}\le\delta\le 1/20\) and \(k\le Kr/\varepsilon^2\) requires

    zeta >= c_{K,a,B} sqrt(log(r/delta))/eps.                       (L)

This is a necessary bound, not a matching near-isometric upper bound for arbitrary subspaces, or for general sparse distributions. The \(\varepsilon^{-1}\) dependence is genuine and uses optimized partial cancellation rather than cancellation to nearly zero. These statements also hold for complex signs/phases of unit modulus. All logarithms are natural. No result about ordinary matrix multiplication exponent, cryptography, or measured hardware speed.

## 1. Exact clean-star model and Rayleigh witnesses

Select one root column and in each block \(g=1,\ldots,\zeta\) select \(q_g\) distinct leaf columns whose entry is in the root's bucket in that block. Assume the leaves assigned to different blocks are distinct, and the only collisions among selected columns in any block are those between root and its \(q_g\) designated leaves (including collisions between those designated leaves). This is a purely support condition; all unselected columns are immaterial. Put \(D=\sum_g q_g>0\).

Independent column sign or phase changes make every root-leaf Gram entry \(1/\zeta\) and every distinct same-branch leaf-leaf Gram entry \(1/\zeta\); diagonal entries are one and other entries are zero. Indeed each selected leaf collides with the root in only its parent block, so choose the unique scalar phase that aligns that leaf with the root there. Same-branch leaf phases then automatically align with each other. In the two-dimensional span of the root vector and the signed normalized degree-\(D\) leaf indicator, the actual Gram compression is

    [ 1              sqrt(D)/zeta ; 
      sqrt(D)/zeta   1 + sum_g q_g(q_g-1)/(D zeta) ].              (1)

Consequently at a threshold \(1-\varepsilon\), a sufficient and exact sign test for a negative shifted determinant is

    D > eps^2 zeta^2 + eps zeta * (sum_g q_g(q_g-1)/D).            (2)

This is a Rayleigh obstruction to the full sketched subspace, even with arbitrary phases. For equal nonzero branch sizes \(q_g=q\), (2) reduces to \(D>\varepsilon^2\zeta^2+\varepsilon\zeta(q-1)\). Equivalently a rational-coefficient test vector in the oriented support takes root coefficient 1 and each chosen leaf coefficient \(-1/(\varepsilon\zeta+q-1)\), whose exact quadratic form for \(S^*S-(1-\varepsilon)I\) is negative by the same inequality. This is not a small perturbation expansion.

For part A take \(q_g=q=\lceil 2\zeta/\alpha\rceil\) in all blocks. The old full-cancellation vector has root coefficient one, leaf coefficient \(-1/q\); it cancels each root bucket exactly. Outer entries do not collide, so its squared output divided by input squared norm is exactly

    ((zeta-1)/q)/(1+zeta/q) = (zeta-1)/(q+zeta) < alpha.         (3)

For part B write \(\theta=\varepsilon^2\zeta,\ h=\varepsilon^2\zeta^2\). If \(\theta\ge1/16\), use \(q=\lceil16\theta\rceil\) in EVERY block. Then \(D=\zeta q\le32h\); (2) holds strictly since \(q(1-\varepsilon)>\varepsilon^2\zeta\). If \(\theta<1/16\), use \(q_g=1\) on exactly \(D=\lceil16h\rceil\) blocks and zero elsewhere. Now \(D\le\zeta\), \(D\le16h+1\), and (2) holds strictly. Thus only \(O(1+\varepsilon^2\zeta^2)\) actual auxiliary columns suffice; requiring a full cancellation star with order \(\zeta^2\) leaves would miss the precision frontier.

The geometric cancellation skeleton (3) is prior: Huang–Rudelson–Tikhomirov 2607.05384v2 and Beretta et al. 2611.12867v1 §2.2.2 Eq.(12)–(14), also Holden TR-08 solution §6.1 for uniform subsets. It is not claimed new. The new material is the exact partial-cancellation precision calculation and its iid block-dependent, uniform high-confidence certificate below.

## 2. Reservoir occupancies and independent test roots

Divide the coordinate columns into a reservoir of \(N=\lfloor r/2\rfloor\) leaves and \(r-N\) independent test-root columns. In each block expose the reservoir BUCKET COUNTS only, NOT their labelled assignments. Let \(c_{g,i}\) be the number of reservoir columns landing in bucket \(i\) of block \(g\). Each count has marginal \({\rm Bin}(N,1/b)\). A good bucket is one with at least \(q\) reservoir columns.

For part A, \(q=\lceil 2\zeta/\alpha\rceil\), \(b\le Kr/\zeta\); the marginal probability of good is at least \(e^{-C_{K,\alpha}\zeta}\). Proof: stochastically compare to \({\rm Bin}(N,p_0)\), \(p_0=\zeta/(Kr)\), and lower-bound its probability at \(q\) by

    (N p_0/q)^q exp(-2 N p_0)

using \({N\choose q}\ge(N/q)^q\) and \(p_0\le1/2\). The latter holds eventually in the claimed small-sparsity regime, as does \(q\le N\). Since \(N\ge r/3\), \(q\le C_\alpha\zeta\), the displayed exponential estimate follows.

For part B in the high-\(\theta\) case, \(q=\lceil16\theta\rceil\le32\theta\), \(b\le Kr/(\varepsilon^2\zeta)\); use \(p_0=\theta/(Kr)\) in the same bound. The marginal probability is at least \(e^{-C_K q}\). For small \(\theta\) with \(q=1\), the marginal probability \(1-(1-1/b)^N\) is at least \(c\min(1,N/b)\); in particular it is at least \(c_K\theta\).

We require these fractions to hold simultaneously in all blocks. Denote the number of good buckets in block \(g\) by \(G_g\). Its expectation is \(b\) times the marginal probability. Changing any one of the \(N\) independent reservoir entries can change \(G_g\) by at most two; bounded differences therefore gives

    Pr{G_g < E G_g/2} <= exp(- (E G_g)^2/(8N)).                (4)

(The constant 8 is the usual McDiarmid bound with deviation half and \(N\) squared sensitivities \(4\).) In fact this constant can be weakened harmlessly. In B, \(\zeta\le A r^a\sqrt{\log r}\), \(b\ge r/\zeta\), \(q\le32\varepsilon^2\zeta\) in the high-\(\theta\) case, hence \(q=O_A(\sqrt{\log r})\); \(E G_g\ge r^{1-a-o(1)}\). In the low-\(\theta\) case use \(E G_g\ge c\min(N,b)\ge c r/\zeta\), which remains true if \(k\) is much smaller than its cap. Thus (4) and a union bound over \(\zeta\) show, uniformly, that with probability \(1-o(1)\), the actual good fraction in every block is at least half the marginal lower bound. Part A is the same argument with \(\zeta=O(\sqrt{\log r})\).

Also on an event of probability \(1-o(1)\) we have

    max_{g,i} c_{g,i} <= U := ceil(C(zeta + log r)),              (5)

uniformly, with \(C=C_a\) sufficiently large (and also depending on fixed \(K,A\) if necessary). The mean count is at most \(\zeta\) since \(k\ge r\); the total number of buckets is \(k\le K r^{1+2a}\) in B, or \(Kr\) in A. The elementary binomial upper tail at \(U\), at least a constant multiple of mean plus logarithm, and union bound prove (5). Importantly (4),(5) involve ONLY counts and no labels, and these events tend to one even where the eventual test-root success probability is extremely small.

Conditional on these count vectors, an independent root column has independent uniform buckets across all blocks. In A, the probability every bucket is good is at least \(e^{-C_{K,\alpha}\zeta^2}\). In the high-\(\theta\) case of B, the same probability is at least

    exp(-C_K zeta q) >= exp(-C_K' h).                            (6)

In the low-\(\theta\) case, its count of blocks with a good bucket stochastically dominates \({\rm Bin}(\zeta,p_1)\), \(p_1=c_K\theta\). For \(D=\lceil16h\rceil\ge2\) the same binomial-at-\(D\) estimate gives probability at least \(\exp(-C_K' D)\ge\exp(-C_K'' h)\), because \(16h\le D\le32h\), \(\zeta p_1=c_K h\), and \(p_1\le1/2\); \(D\le\zeta\) as noted earlier. If \(D=1\), the probability of at least one good bucket is at least \(c_K h\) (use \(h\le1/16\)). When successful, take the first required \(D\) good blocks. For A and the high-\(\theta\) case take all blocks. This specifies root choice and number of leaves without examining any reservoir labels.

The test columns have independent positions conditional on counts. Choose the first successful one if any. In A probability of at least one success tends to one for sufficiently small \(c_{K,\alpha}\) in the theorem. In B when \(D\ge2\) or all blocks are required, conditional probability of a successful test root is at least

    1 - exp(- (r-N) exp(-C_K h)).                               (7)

For \(D=1\) the bound is \(1-\exp(-c_K(r-N)h)\), tending to one uniformly because \(h=\varepsilon^2\zeta^2\ge r^{-2a}\). For fixed \(\varepsilon,\zeta\) these calculations use the exact finite iid model; no Poisson replacement is needed.

## 3. Complete cleaning conditional on success, without paying its rarity

The hard point is to avoid subtracting an unconditional small bad-event probability from the arbitrarily rare event (7). Given *all* reservoir counts, *all* test-root bucket positions, and the first successful root and chosen block list as above, the labelled reservoir assignments remain independent across blocks, uniformly allocated with the specified count vectors. This follows directly by independence and permutation symmetry of the original iid hash choices; nothing in the root selection used the reservoir labels or any signs.

For each required block \(g\) choose uniformly \(q_g\) distinct occupants in the selected good bucket, independently using auxiliary sampling. Given the above counts and root positions the chosen labelled subsets \(L_g\) are independent uniform subsets of the ENTIRE reservoir of the respective sizes \(q_g\). The probability of any cross-block duplicate among them is at most \(D^2/(2N)\) by the union bound on pairs; each within-block list is already disjoint. Conditional on the exact disjoint sets \(L_g\), the assignments of all other reservoir labels in block \(g\) are still uniform given the reduced counts (subtract the known \(q_g\) occupants from the selected root bucket). This is because choosing the subset uniformly inside a given bucket introduces a constant factor depending only on its count; conditioning on the occurrence of those selected labels imposes no distinctions among the remaining labels. Other blocks' chosen sets do not affect this conditional statement, by the original independent partitions.

Fix any block \(g\) and two distinct selected leaves outside \(L_g\). Probability their positions coincide is at most \((U-1)/(N-q_g-1)\), by summing \(c'_i(c'_i-1)/[(N-q_g)(N-q_g-1)]\). For any one selected leaf outside \(L_g\), probability its position meets the actual root bucket is at most \(U/(N-q_g)\). This latter event includes any collision of such external leaves with the intentional designated leaves. All pairs involving the root or designated leaves that should intentionally collide are already correct; every other possible extra collision belongs to one of these two failure types. Therefore, conditional on the successful root and the exact chosen sets being disjoint, the failure probability of the clean-star condition of §1 is at most

    C zeta (D+D^2) U/(N-max_g q_g-1).                           (8)

Combine with the duplicate bound. In A \(q=O_{K,\alpha}(\zeta)\), \(D=O_\alpha(\log r)\); in B \(D\le32h+1=O_A(\log r)\), \(\zeta\le A r^a\sqrt{\log r}\), \(U=O(\zeta+\log r)\). Thus both errors are \(o(1)\) UNIFORMLY over every acceptable exposed count vector and every successful root choice: the bound is \(O_{K,A,\alpha}(r^{2a-1}\operatorname{polylog}r)\) in B. This is a multiplicative \(1-o(1)\) conditional success factor, even if the test-root success event itself has tiny probability. An unconditional collision estimate would not suffice for the confidence result.

We can reveal all phases/signs at the end; the algebra in §1 works for every realization. The auxiliary occupant choices witness the existence of a bad vector and do not change the law of \(S\).

On the count event, multiply the conditional root-success probability by the conditional clean-star factor. Part A and the small-sparsity statement in B now follow from (3),(2) by choosing \(c_{K,\alpha},c_K'\) small enough. For general B, (7) and \(1-e^{-x}\ge(1-e^{-1})\min(1,x)\) give (T), adjusting constants. Since \(D=1\) already gives failure tending to one uniformly, it also satisfies (T). This proves the claimed finite-asymptotic probability scale and the stronger necessary confidence bound (L). For the latter, if \(\zeta>A\sqrt{\log r}/\varepsilon\) it already obeys (L) for suitably small constant depending on \(B,A\). Otherwise use (T) at a small multiple of the right side of (L) (so \(r\exp[-C_K h]\) is asymptotically larger than \(\delta\)); when this term exceeds one, the count and root-success proof in fact gives failure tending to one. Thus all \(\delta\in[r^{-B},1/20]\) are covered without requiring the constant \(c_K\) in the min bound to exceed \(1/20\).

## 4. Prior, distinction and limits

Direct prior: Beretta–Bombari–Glasgow–Meyer–Shin–Woodruff, [Optimal Injectivity of the SparseStack, arXiv:2611.12867v1](https://arxiv.org/html/2611.12867v1), Theorem 1.1 gives upper \(O(\sqrt{\log r})\) sparsity at constant injectivity and linear embedding dimension. Their Theorem 1.3 gives lower \(\Omega(\sqrt{\log r/\log\log r})\) under a broader overlap model and an ambient-size condition; the full cancellation mechanism is their Eq.(12)–(14), descended from Huang–Rudelson–Tikhomirov [2607.05384v2](https://arxiv.org/html/2607.05384v2). Remark 2.6 explicitly leaves near-\(1-\varepsilon\) injectivity beyond their constant lower bound proof. We close the logarithmic gap for **this model's fully independent blocks**, not the arbitrary overlap-class lower bound. We also obtain the near-isometric lower at the conjecturally natural precision-dependent scale (L), not the matching upper.

Direct related prior: Holden's 12 September 2026 [TR-08 solution](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/TR-08), Theorem 1.1 and §6, proves the full square-root-logarithmic sequence criterion for **uniform fixed-cardinality supports across all rows**, NOT independent one-hot choices in every block. His lower also uses a reservoir of high-degree rows and a full-cancellation graph witness. We explicitly credit the reservoir method and the prior model's exact threshold. The block-independent conditioning at arbitrary rare root success, the variable-size partial-cancellation witness, and the precision/confidence lower here are distinct. No novelty is claimed for a uniform-subset constant threshold. Recent Heidary [2609.02978](https://arxiv.org/abs/2609.02978) and Mai–Rao [2609.22548](https://arxiv.org/abs/2609.22548) claim the optimal two-sided SparseStack OSE parameters; we do not reprove Nelson–Nguyen. Direct current arXiv/GitHub/2025–26 searches found no equal-scope lower proof of (T)/(L) or same-model sharp no-loglog constant threshold. All stated results concern an ordinary exact random numerical sketch.

The verifier uses exact rational sparse Gram matrices, physical signed root/leaf matrices, exact Rayleigh/Schur determinant guards in both regimes including nonintegral thresholds, exact finite binomial/occupancy and conditional partition-count identities, and duplicate/outer-collision checks. The analytic tail estimates are proved above and not inferred from the finite checks.

