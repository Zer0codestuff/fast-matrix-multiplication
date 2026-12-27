# Computationally efficient adaptive spectral reconstruction from bounded matrix entries

December 27, 2026.

**Theorem.** For any \(m\times n\) real or complex matrix \(A\), \(m\le n\), \(|A_{ij}|\le1\), any \(1\le p\le2\), and \(0<\epsilon\le1/8\), a randomized adaptive algorithm using only physical entry queries returns \(B\) with probability at least .99 satisfying
\[
 \|A-B\|_2\le\epsilon\max\{\sqrt{mn},\|A\|_{S_p}\}.
\]
It uses \(\widetilde O(\min(mn,n\epsilon^{-p}))\) queries on every random tape. Except in the saturation path reading the whole input, it returns an actual rank-\(O(\epsilon^{-p})\) factorization and never needs to know \(\|A\|_{S_p}\). Put \(R=\lceil\epsilon^{-p}\rceil\). For any admitted square multiplication exponent \(2<\omega'\le3\), its exact-real arithmetic complexity is
\[
 \widetilde O\left(n R^{\omega'-1}
          +\min(R\epsilon^{-2},\,mn R^{\omega'-2})\right)
 \le \widetilde O\left(n[R^{\omega'-1}+
                       \epsilon^{-1}R^{(\omega'-1)/2}]\right),       \tag{0}
\]
and the exact-input saturation branch takes \(O(mn)\). Polylogarithms are in \(m+n+2,1/\epsilon\); absolute constants can be chosen uniformly in \(p\). This is an actual arithmetic algorithm, including sampling plans, low-rank reconstruction and small spectral computations; NOT an unrestricted completion or oracle for a convex optimization problem. All sampled entries and factor coordinates are ordinary real/complex arithmetic; no bit/range bound or native-hardware speed claim is made.

In particular the nuclear-normalized task \(p=1\) requires only \(\widetilde O(n/\epsilon)\) physical queries and \(\widetilde O(n\epsilon^{-(\omega'+1)/2})\) arithmetic. Even any fixed classical Strassen-type exponent \(\omega'<3\) gives a polynomial saving over the standard \(\widetilde O(n/\epsilon^2)\) randomized spectral sparsifier, while improving its information cost by a factor approximately \(1/\epsilon\). This comparison is for tolerance \(\epsilon\max(\sqrt{mn},\|A\|_*)\), NOT the more stringent \(\epsilon\sqrt{mn}\) for arbitrary \(A\).

## 0. Direct prior and limit of novelty

Bhattacharjee et al., ITCS24 [arXiv:2305.05826](https://arxiv.org/abs/2305.05826) introduced general nuclear-normalized spectral error and deterministic universal masks, and prove the stronger absolute spectral-error randomized entry lower bound. Their PSD Nyström special case and ordinary \(\epsilon\sqrt{mn}\)-scaled randomized sampling are not the arbitrary nonsymmetric adaptive Schatten-scaled task. The [preceding independent query-frontier proof](../randomized-adaptive/README.md) already establishes the optimal information rate up to logs in this same model, via bounded minimum-Schatten completion with unrestricted computation. Its latent-sign information lower bound gives \(\Omega(\min(mn,n\epsilon^{-p}))\). We do not claim new priority for that query exponent or its nonadaptive counterpart.

Classical length-square covariance and approximate matrix-product sampling are known (Drineas–Kannan–Mahoney; Magen–Zouzias; Braverman et al. [COLT21 entrywise sampling](https://proceedings.mlr.press/v134/braverman21b.html)). Standard randomized QB and adaptive low-rank cross approximation have different access/error objectives; see direct current [2607.06758](https://arxiv.org/abs/2607.06758), [2609.17947](https://arxiv.org/abs/2609.17947), [2609.35840v2](https://arxiv.org/abs/2609.35840v2). The distinct novelty is global residual-energy thinning with a known low-rank reference, **actual** row/column-bank correction, and spectral shrinkage maintaining the singular-value ledger, giving both query and arithmetic bounds (0) without observing the unknown norm. Direct current arXiv/GitHub/2025–26 searches of nuclear-scaled spectral entry reconstruction, adaptive thresholding/matrix completion, and input-sparsity spectral LRA did not identify this combined equal-scope bound. No claim is made for optimal arithmetic exponent, ordinary MM, relative spectral LRA from full input, incoherent matrix completion, or all-p native precision. This proof uses actual selected column/row banks rather than sparse-residual materialization.

## 1. Invariants and exact global residual thinning

Write \(H=\sqrt{mn}\), \(K=\max(H,\|A\|_{S_p})\). Maintain \(B=L V^*\) with \(V^*V=I\) (possibly zero columns), rank \(r_B=O(R)\), ordered singular values \(s_i(B)\le s_i(A)\), and \(\|A-B\|_2\le tH\). Initially \(B=0,t=1\); set \(\tau=tH\), \(E=A-B\), \(F^2=\|E\|_F^2\). The good-event invariant gives
\[
 W=\sum_{ij}(1+|B_{ij}|^2)=H^2+\|L\|_F^2\le2H^2,\qquad
 F^2\le \tau^{2-p}\|E\|_{S_p}^{p}\le \tau^{2-p}(2K)^p.        \tag{1}
\]
Abort if the **known** Frobenius or rank bound fails; this is only a guard on bad events. Stop whenever \(t\le\epsilon\).

In one independent proposal draw the index \((i,j)\) with probability
\[
 w_{ij}/W,\qquad w_{ij}=1+|B_{ij}|^2.
\]
Query that entry of \(A\), evaluate the known \(B_{ij}\), and accept with probability \(|E_{ij}|^2/(2w_{ij})\in[0,1]\), since \(|A_{ij}|\le1\). This *thinning* has accepted-cell probability \(|E_{ij}|^2/(2W)\). In particular the accepted column \(j\) has probability \(c_j/(2W)\), \(c_j=\|E_{:,j}\|^2\), and the accepted row \(i\) has probability \(e_i/(2W)\), \(e_i=\|E_{i,:}\|^2\). Rejection is an explicit additional outcome. The calculation does not assume bounded entries of \(B\), does not use unknown \(F\), and never gives the algorithm free access to an actual residual entry. Section 5 implements the known proposal distribution without dense enumeration.

## 2. First correction bank: actual column span, and unknown-scale stop

Cache every previously read entry; duplicates in any phase are answered from this table, so the count of physical queries never exceeds \(mn\). Take \(J_0=\lceil\log_2(1/\epsilon)\rceil+1\), let \(\ell=\Theta(\log(100(m+n+2)J_0))\) be sufficiently large, and \(C\) a sufficiently large absolute constant. Execute \(M=\lceil C\ell W/\tau^2\rceil\) proposals. Conditional on the fixed current \(B\) the accepted count has binomial mean \(MF^2/(2W)\). Store accepted column labels; before reading full columns, stop and return current \(B\) if their number exceeds \(32C\ell R\). With conditional failure at most \(1/(1000J_0)\), Chernoff gives both:
* if stopped then \(F^2>4\tau^2 R\);
* if continued then \(F^2\le128\tau^2 R\).

Indeed \(M\) lies between \(C\ell W/\tau^2\) and \(2C\ell W/\tau^2\); the respective binomial means are at most \(4C\ell R\) and at least \(64C\ell R\) in the two excluded regimes. Since \(2^p\le4\) and \(R\ge\epsilon^{-p}\), (1) shows every correct stop implies \(K>\tau/\epsilon\), hence the current \(B\) already satisfies the requested tolerance. This tests energy using only proposal counts, not a norm oracle.

If continued, read the full actual columns with accepted labels (duplicate reads may be reused), evaluate \(E_{:,j}\) by subtracting the known \(B\), and form an exact orthonormal basis \(Q\) of their span. Its rank \(r\le32C\ell R\). For the proof only, the covariance estimator is
\[
 C_M=\frac1M\sum_{\text{accepted trials }j}
            \frac{2W}{c_j}E_{:,j}E_{:,j}^*.
\]
It is supported on \(\operatorname{ran}Q\). Unconditionally on the count (but conditional on \(B\)), each raw summand \(X\) has expectation \(EE^*\), norm \(\le2W\) and \(\mathbb E X^2=2W EE^*\). Matrix Bernstein therefore gives
\[
 \|C_M-EE^*\|\le (\tau/128)^2
\]
with failure at most \(1/(1000J_0)\) by enlarging \(C\). In detail the unnormalized variance of each centered summand is at most \(2W\tau^2\), centered norm at most \(3W\), and \(M\delta^4\tau^2/W\) is a large multiple of \(\ell\) for the fixed \(\delta=1/128\). No inverse of a tiny \(c_j\) is formed in the algorithm. It follows directly that
\[
 \|(I-QQ^*)E\|_2\le\tau/128.                                  \tag{2}
\]
This uses the actual sampled **columns**, not a sketch of a hidden matrix or a fictitious rank limit, and no spectral separation. The covariance event is asserted for all trials before imposing the count cap, so conditioning on continuation is unnecessary.

## 3. Second correction bank: actual row cross moment

If \(r=0\), (2) already guarantees an adequate residual; leave \(B\) unchanged and halve \(t\). Otherwise put \(q_i=Q_{i,:}^*\in\mathbb F^r\), \(\lambda_i=\|q_i\|^2\), so \(\sum_i\lambda_i=r\) and \(\sum_i q_i q_i^*=I\).
Set \(D=2W+\tau^2r\). In each of \(M'=\lceil C'\ell D/\tau^2\rceil\) independent trials, with probability \(2W/D\) execute the global residual proposal/thinning of §1 and take its accepted row, if any. With the complementary probability \(\tau^2r/D\), draw row \(i\) with probability \(\lambda_i/r\) (no rejection). Thus the actual probability of returning row \(i\) in one trial is
\[
 \pi_i=(e_i+\tau^2\lambda_i)/D.
\]
Store the row labels of accepted trials. Abort before full-row reads if the accepted count exceeds a sufficiently large constant times \(\ell^2 R\). In the preceding good continued branch its mean is \(M'(F^2+\tau^2 r)/D=O(\ell^2R)\), so the probability of this abort is at most \(1/(1000J_0)\). This holds conditional on the column data and the known \(Q\), with fresh samples and independent randomness.

Read the full actual rows, form their residuals \(E_{i,:}\), and compute the exact \(r\)-by-\(n\) estimator
\[
 T=\frac1{M'}\sum_{\text{accepted trials }i} q_i E_{i,:}/\pi_i .
\]
Each denominator is known from the **queried full row**, never from an unknown energy; rows with zero probability are never returned. Zero factors contribute zero. Each raw summand \(Y\) has expectation \(Q^*E\), norm at most \(D/(2\tau)\) by AM-GM, and
\[
 \mathbb EY Y^*\preceq D I_r,\qquad
 \mathbb EY^*Y\preceq (D/\tau^2)E^*E\preceq D I_n .
\]
For example \(e_i/\pi_i\le D\) in the first moment and \(\lambda_i/\pi_i\le D/\tau^2\) in the second. Centered variance is no larger, centered norm at most \(D/(2\tau)+\tau\le D/\tau\) because \(D\ge2H^2\ge2\tau^2\). Rectangular matrix Bernstein gives \(\|T-Q^*E\|\le\tau/128\) with conditional failure at most \(1/(1000J_0)\) for sufficiently large \(C'\). The proof again applies before truncating the count. By (2) the actual factored matrix
\[
 A_0=B+QT
\]
satisfies \(\|A_0-A\|\le\tau/64\). Its factor width is \(O(\ell R)\), and it need not be bounded entrywise. This is a separate cross estimator, not a sparse Hadamard residual or a near-full-matrix completion.

## 4. Gap-free actual low-rank shrink and rank certificate

Write \(A_0=F_0 G_0^*\), \(F_0=[L,Q]\), \(G_0=[V,T^*]\). Use exact thin orthonormal bases \(U_0,V_0\) for the two factor spans, with corresponding small rectangular core \(M_0=U_0^* A_0 V_0\) (computed as two small factors). Such bases and the complete rectangular factor coefficients can be found by exact Gram factorization: find independent columns by a recursive PSD Schur elimination on \(F_0^*F_0\), Cholesky its positive definite selected principal matrix, and multiply by the inverse Cholesky. No rank or condition promise. For an order \(h\) Gram, split into halves, recursively choose a basis for the first half, subtract its Schur product on the second half, then recurse on the latter. Discarded first-half rows have zero residual, so the concatenated labels span the whole bank. This costs \(O(h^{\omega'})\) by balanced recursion. Tall Gram formation, basis application, and factor-coordinate products cost \(O(nh^{\omega'-1})\) by blocks of width \(h\). Standard exact square-root arithmetic is allowed. Identically zero core permits \(B'=0\).

It suffices to approximate the Hermitian core \(M_0^*M_0\) by a diagonal similarity; **no exact general SVD/root primitive is required.** Take \(a=\tau/256\), \(\theta=\tau/8\). Compute an exact unitary \(Z\) and actual nonnegative Rayleigh diagonals \(d_i\), ordered decreasingly, so that
\[
 \|Z^*M_0^*M_0 Z-\operatorname{diag}(d_i)\|\le a^2.            \tag{3}
\]
In exact-real arithmetic this is available at \(\widetilde O(h^{\omega'})\) work by the deterministic Hermitian diagonalization Corollary 2.4 of [A. Sobczyk, ICALP 2025, arXiv:2410.21550v2](https://arxiv.org/abs/2410.21550): use target error \(a^2/\operatorname{poly}(h)\) after normalization by \(4hH^2\). That primary theorem uses fast multipole evaluation (ordinary arithmetic and comparisons) and returns an approximately unitary factor and backward approximation. To obtain exact unitary \(Z\), take the exact QR of that near-unitary factor. Explicitly if its Gram differs from identity by \(E\) with \(\|E\|\le\nu\le1/2\), along the positive Cholesky path \(R(s)^*R(s)=I+sE\) the upper triangular factor satisfies
\[
 X+X^*=R(s)^{-*} E R(s)^{-1},\quad X=R'(s)R(s)^{-1}.
\]
Hence \(\|X\|_F\le2\|E\|_F\), \(\|R(s)-I\|_F\le3\|E\|_F\), so exact QR changes the factor by \(O(\sqrt h\,\nu)\) in norm. Request polynomially smaller tolerance to absorb this in (3); recompute actual diagonal of the normalized conjugate (nonnegative), doubling the prior error at most. The logarithm in arithmetic depends only on \(h,1/t\), not gaps or conditioning. Enforce the known Frobenius cap \(\|M_0\|_F\le2H\sqrt h\) (abort if not); it holds on good events because \(\|A_0-A\|\le\tau/64\). Primary EVD is explicitly credited; no new eigenalgorithm claimed. A classical Jacobi variant gives a polynomial arithmetic implementation if fast EVD is not used; the advertised fast work uses the cited primary result.

Retain the set \(I=\{i:\sqrt{d_i}>\theta\}\). If \(|I|>\lceil(16/\epsilon)^p\rceil\), stop and return the **previous** \(B\). Otherwise put \(f_i=1-\theta/\sqrt{d_i}\) on \(I\) and zero off \(I\), and return internally
\[
 B'=U_0 M_0 Z_I\operatorname{diag}(f_i:i\in I)(V_0 Z_I)^*.
\]
The right factor is exactly orthonormal. This is a guarded singular soft threshold on the actual low-rank correction, not an unconstrained approximate projection. By Weyl in (3), \(|\sqrt{d_i}-s_i(A_0)|\le a\) in sorted correspondence; thus on the rank-stop branch each of the retained actual singular values of \(A\) exceeds \(\theta-a-\tau/64>\tau/16\). Therefore \(K\ge\|A\|_p>\tau/\epsilon\) and that stop is valid.

For continuation, the exact new squared Gram in the right coordinates is \(F_d(Z^*M_0^*M_0 Z)F_d\), where \(F_d=\operatorname{diag}(f_i)\). By (3) and \(\|F_d\|\le1\) this differs from the diagonal \(\operatorname{diag}((\sqrt{d_i}-\theta)_+^2)\) by at most \(a^2\). Its nonzero singular values thus satisfy, for \(i\le |I|\),
\[
 s_i(B')\le \sqrt{d_i}-\theta+a
      \le s_i(A_0)+2a-\theta\le s_i(A).
\]
Its remaining singulars are literal zeros. Similarly the Gram of \(A_0-B'\) uses \(I-F_d\); diagonal singulars at most \(\theta\) give \(\|A_0-B'\|\le\sqrt{\theta^2+a^2}\le\theta+a\). Consequently \(\|A-B'\|\le \tau/64+\theta+a<\tau/2\). The rank, Frobenius, and Schatten invariants are preserved *exactly*. Set \(B=B',t=t/2\) and repeat. No knowledge of \(\|A\|_p\) or any spectrum of \(A\) has been used. Cap and check the new factor rank and actual Frobenius squared at every stage even on failures.

## 5. Fast exact proposal law for an implicit low-rank reference

We give two choices for evaluating known \(B\) and its global proposal lottery, always without extra physical queries to \(A\).

The dense option materializes the **known** \(B=L V^*\) by block matrix multiplication, in \(O(mn\max(1,r_B)^{\omega'-2})\) operations when \(r_B\le m\). A weighted cumulative table for \(w\) then costs \(O(mn)\) and each proposal entry/weight is known. This option is useful only when energy proposals are numerous relative to the ambient size; physical queried entries still follow the same caps.

In the implicit option compute \(S_i=n+\|L_{i,:}\|^2=\sum_j w_{ij}\) using \(V^*V=I\). First draw row \(i\) with exact probability \(S_i/W\) using a cumulative table. Conditional on it, sample the columns by a known balanced binary interval tree and rejection correction. Set \(d=\lceil\log_2(n+1)\rceil\), \(\eta=1/(100(d+1))\). For each interval \(I\) precompute a polylogarithmic bank of independent Rademacher sums
\[
 h_{I,\ell}=\sum_{j\in I}V_{j,:}^*\xi_{j,\ell}.
\]
Separate signs may be used for each node. For any fixed actual row of \(L\), the nonnegative scalar \(|L_{i,:}h_{I,\ell}|^2\) has mean \(\mu_{iI}=\sum_{j\in I}|B_{ij}|^2\) and second moment at most \(3\mu_{iI}^2\), including complex entries (split real and imaginary parts, use real fourth-moment expansion and Cauchy). A median of \(O(\ell)\) group averages of \(O(\eta^{-2})\) independent samples gives a \(1\pm\eta\) approximation to each \(\mu_{iI}\) simultaneously for every actual row and interval with failure at most \(1/(1000J_0)\); zero mean is exact. This follows by Chebyshev and binomial Chernoff followed by a union bound over at most \(2mn\) pairs. The bank is fresh at each stage, conditional on its known \(B\), so all such rows are fixed. Precomputation takes \(O((m+n)r_B\,\operatorname{polylog}(nJ_0))\) work since intervals at each tree depth are disjoint. The interval weight estimate is \(|I|+\widehat\mu_{iI}\).

Descend the tree using the two estimated child weights; alongside the path compute the product \(P_{ij}\) of the actual chosen branching probabilities. On the good bank event the ratio of \(P_{ij}\) to the true conditional probability \(w_{ij}/S_i\) lies between \(((1-\eta)/(1+\eta))^d\) and its reciprocal, hence in \([1/2,2]\). At a leaf evaluate the **literal** known factor dot product \(B_{ij}\), giving \(w_{ij}\). Accept this candidate with probability \(w_{ij}/(2S_i P_{ij})\). The accepted label has exactly the desired conditional law, and each attempt succeeds with probability exactly \(1/2\). If the bank is bad a probability may be outside \([0,1]\); abort in that case. Cap the attempts per requested sample at \(O(\log((m+n)J_0/\epsilon))\), charging negligible probability of exhaustion. On the good bank event all accepted draws have the exact intended distribution and can be coupled to independent uncapped draws (each requested sample uses fresh independent random numbers; conditioning on the fixed bank is legitimate). This gives \(O(r_B\operatorname{polylog}(nJ_0/\epsilon))\) arithmetic per requested global proposal, not quadratic in rank. Uniform component is essential to positivity; \(r_B=0\) just uses uniform cells. The leverage component of §3 samples from an ordinary known finite probability table. All random draws in this proof are in the exact-real sampling model (unbounded random bits not counted); elementary finite-distribution arithmetic/comparisons are counted.

## 6. Actual query and arithmetic ledger

Take \(L\) in (0)'s soft bound to include all displayed logarithms and fixed constants. If \(m\le C_0 \ell^2 R\) for sufficiently large absolute \(C_0\), read the input and return it, costing \(mn\le C_0 n\ell^2 R\). Otherwise every capped bank width below is \(O(\ell^2R)<m\) (increase \(C_0\)). On each phase:
* The first and second proposal counts are \(O(\ell/t^2+\ell^2R)\) by \(W\le2H^2, D=2W+\tau^2 r\). This remains true on bad tapes by explicit guards. Each proposal costs one physical entry at most. Over all continued/stop phases the geometric series and \(t>\epsilon\) give \(\widetilde O(\epsilon^{-2})\) proposals. Since \(\epsilon^{-p}<m\le n\) and \(2-p\le p\) we have \(\epsilon^{-2}\le n\epsilon^{-p}\). This is the key absence of an \(n/t\) score bank.
* The capped number of full columns and rows is \(O(\ell^2 R)\), and their physical queries cost \(O(n\ell^2 R)\) per phase, even on failure. If a count exceeds its cap, do not read those labels. The actual residual values of these full banks are computed by batching known \(B\) factor products at \(O(nh^{\omega'-1})\) work, for \(h=O(\ell^2R)\). Repeated row/column labels can be aggregated. Their exact covariance-span orthonormalization, weighted row cross sum \(T\), small-core factorization and actual shrink likewise cost \(\widetilde O(nR^{\omega'-1})\) by §4; matrix multiplication pads only the width and uses blocks of width \(h\) on the tall dimension.
* Choose between the two known-proposal implementations of §5 by comparing deterministic upper cost bounds (dimensions, known rank, and maximum remaining proposals). The implicit path costs \(\widetilde O(n R+R/t^2)\) and the dense path costs \(\widetilde O(mn R^{\omega'-2})\) plus the same proposal count. Thus combined over all phases the extra cost is \(\widetilde O(\min(R\epsilon^{-2},mn R^{\omega'-2}))\) plus the dominated \(\widetilde O(n R^{\omega'-1})\) term. A common deterministic choice based on the worst \(t\) bound \(\epsilon\) suffices. Caps on all individual sampling and computation loops preserve the hard arithmetic/query budget.

Use union bound over the conditional good-proposal-bank, count, covariance and cross-moment events per phase; all constants can give total failure less than .01. The halving loop has at most \(J_0\) phases. Hard rank and Frobenius guards and small-core scale ensure no longer computation on bad events. The estimate \(\min(x,y)\le\sqrt{xy}\) and \(m\le n\) give (0)'s uniform exponent. Arithmetic comparison for \(p=1\) uses only any admitted exponent \(\omega'<3\); no new ordinary MM bound. The output is stored as actual factors except full-input saturation; materializing all entries is neither requested nor counted.

## 7. Exact evidence

The standard-library replay verifies actual rational complex thinning marginal/moment identities, both covariance and cross variance matrix inequalities, exact weighted selected banks and residual projection, implicit sampling/rejection normalization and probability caps, literal rank-threshold and physical factored soft-shrink algebra, and arithmetic/query exponents at rational parameter specializations. Concentration bounds and the fast Hermitian primitive are mathematical/theoretical ingredients, not empirical timing claims. The tests do not pretend to run the very large absolute asymptotic sampling budgets on small matrices or implement the cited FMM eigensolver: they test the exact algebraic identities and the local certificate. No native precision, hardware, or fully log-free adaptive claim.
