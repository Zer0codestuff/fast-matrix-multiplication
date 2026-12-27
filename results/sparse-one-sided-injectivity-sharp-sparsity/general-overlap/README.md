# Closing the sparse one-sided injectivity sparsity gap for the full overlap class

27 December 2026. **Classical numerical linear algebra.** We prove an order-sharp lower bound on the row sparsity in the general isotropic sparse sketch class of Beretta–Bombari–Glasgow–Meyer–Shin–Woodruff, [Optimal Injectivity of the SparseStack, arXiv:2611.12867v1](https://arxiv.org/html/2611.12867v1), Definition 1.2 and Theorem 1.3. Their lower bound is \(\Omega(\sqrt{\log r/\log\log r})\), their iid SparseStack upper bound \(O(\sqrt{\log r})\). This note closes the logarithmic gap in the ENTIRE stated overlap class, not merely a particular independent distribution. The proof permits arbitrary nonuniform entries, arbitrary within-/between-row correlations, and unequal row support cardinalities. It does not cover sketches without the stated overlap condition.

## Theorem

Fix \(K\ge1\), \(\alpha\in(0,1)\). There are constants \(c,C,c_0>0\) depending only on \(K,\alpha\) with the following property. Let \(r\) tend to infinity, \(r\le k\le Kr\), positive integer \(s\le c\sqrt{\log r}\), and let \(n\ge C r(s+1)^2\). An isotropic distribution of real or complex \(n\)-by-\(k\) matrices \(\Omega\), each row with at most \(s\) nonzeros, has

    E[Omega Omega*] = I_n.

Suppose with probability at least \(9/10\) it satisfies the global overlap condition

    #{u<v : |supp(omega_u) intersect supp(omega_v)| >= 2}
          <= eta n^2/k,       eta (s+1)^2 <= c_0.                 (O)

Then for some fixed coordinate subset \(R\subset[n]\) of size \(r\),

    Pr[sigma_min(Omega_R*)^2 < alpha] > 1/2

for sufficiently large \(r\). In particular this is not an \((r,\alpha)\)-one-sided injective sketch (OSI, which in the cited paper requires success probability at least 19/20 for every fixed \(r\)-subspace). If \(k<r\), rank gives failure immediately.

For the exact assumptions of their Theorem 1.3, \(n\ge\Omega(r\log^3r)\), \(\eta=O((\log\log r/\log r)^3)\), this proves the required row sparsity is \(\Omega(\sqrt{\log r})\), matching their Theorem 1.1 upper bound when the linear embedding dimension constant is sufficiently large. Indeed for \(s\le c\sqrt{\log r}\), \((s+1)^2=O(\log r)\), and the overlap product is \(O((\log\log r)^3/(\log r)^2)=o(1)\). Their iid upper construction also satisfies the overlap assumption at that sparsity by its elementary expected overlap bound and Markov. The new proof even permits ambient \(n\ge C' r\log r\) and overlap \(\eta\le c'(\log r)^{-1}\) with suitable constants in this sparsity regime. This is a fixed-constant injectivity result, not a matching near-isometry upper or a theorem for every sparse embedding matrix absent (O).

The full-cancellation star witness, intermediate random pruning of double collisions, virtual column splitting and averaging reduction are from the cited paper (and Huang–Rudelson–Tikhomirov [2607.05384v2](https://arxiv.org/html/2607.05384v2), their antecedent). Our new mechanism is to replace predetermined leaves and their \(\log\log r\) capture cost by a distribution of independently sampled, rank-weighted reservoirs. The sum of log deficits is bounded by an integral of \(\log(T/x)\), controlling the product of branch probability costs for many roots. The proof below explicitly treats the actual row weights and permits arbitrary collisions between the outer supports of different branches: their expected residual interference has a dimension-free bound. No ordinary MM exponent, cryptographic or hardware claim.

## 1. Deterministic reduction and a large C4-free pool (credited preprocessing)

We show for any fixed \(S\in\mathbb C^{n\times k}\) satisfying (O), row sparsity \(s\), and \(\|S\|_F^2\le10n\), that a uniform random \(r\)-row subset fails at threshold \(\alpha\) with probability at least \(7/8-o(1)\), uniformly in \(S\). Put \(M=160\), \(q=\lceil8Ms/\alpha\rceil\), and

    L = ceil(8M(s+1)^2/alpha),       n0 = ceil(64 K r (L+1)).      (1)

Both \(L=O_\alpha((s+1)^2)\), \(n_0=O_{K,\alpha}(r(s+1)^2)\). The constants of the theorem ensure \(n_0\le n\). Pick a uniform intermediate set \(V_0\subset[n]\) of size \(n_0\). Sampling a uniform \(r\)-subset of it is marginally uniform over all \([n]\). At most \(n/16\) rows have squared norm greater than \(M\). A hypergeometric concentration bound (even Chebyshev) shows with probability \(1-o(1)\) at most \(n_0/8\) such rows are in \(V_0\).

By (O) the expected number of pairs of rows in \(V_0\) sharing two or more columns is at most

    eta n0^2/k.

Since \(n_0/k\le O_{K,\alpha}((s+1)^2)\), our choice of \(c_0\) makes the probability this number exceeds \(n_0/8\) at most \(1/16\) (Markov). Delete the heavy rows and one endpoint of every double-overlap pair (deleting endpoints even if already removed is harmless). On this event the remaining set \(V\) has size at least \(3n_0/4\), row norms squared at most \(M\), and no two distinct rows share more than one actual column. This is the literal C4-free property of the bipartite support graph on the actual rows and columns. We need neither a lower bound on row norms nor an exact positive row support size.

If a row of \(V\) is zero, it will be allowed as a root with no branches. For each nonzero row \(i\), let \(w_{ij}=|S_{ij}|^2/\|S_{i,:}\|_2^2\) on its actual support, so \(\sum_jw_{ij}=1\). Split the rows incident to each actual column into arbitrary groups of size at most \(\Delta=\lceil s n_0/k\rceil\), viewing the groups as virtual columns. Their number \(k'\) is at most \(k+s n_0/\Delta\le2k\), and each row has the same number of virtual incidences as actual incidences. This is ONLY a partition of candidate lists, not an alteration to the numerical sketch. A given row meets at most one group of any actual column; distinct rows sharing two virtual columns would also share two actual columns, which has already been excluded.

In every virtual column \(j'\) coming from actual column \(j\), sort the incident rows by nonincreasing \(w_{ij}\), breaking ties arbitrarily. For an incident row \(i\), define its reservoir \(F_{ij'}\) to be all rows strictly before it in this list, and \(m_{ij'}=|F_{ij'}|\). Each preceding row is guaranteed to have relative weight at least the root's on that ACTUAL column. As the root ranges through a virtual column of degree \(d\), the reservoir sizes are exactly \(0,1,\ldots,d-1\).

## 2. Global log-rank ledger and many independent root neighborhoods

Introduce an independent Bernoulli sample of probability \(p=r/(2n_0)\) on the rows of \(V_0\) (including deleted rows). Let \(T=q/p\). For a nonnegative real number \(x\), \(\log_+(x)=\max(0,\log x)\) for \(x>0\). Across any virtual column the sum of branch deficits over positive reservoir sizes is bounded by

    sum_{l=1}^{d-1} log_+(T/l) <= integral_0^T log(T/x) dx = T. (2)

This follows from monotonicity of the integrand on \((0,T]\); the logarithmic singularity at zero is integrable. Thus the total over all incidences with \(m_{ij'}\ge1\) is at most \(k'T\le4 K n_0 q\). It follows that at most \(n_0/16\) rows have their positive-reservoir log deficits sum greater than \(64Kq\). Exclude these rows. Separately exclude any row with even one \(m_{ij'}<L\); at most \(k'L\le2KrL\le n_0/32\) rows are so excluded by (1). We have a set \(U\) of size at least \(n_0/2\) satisfying all of:

    ||S_i||^2 <= M,
    each incident reservoir has size m_ij' >= L,
    sum_j' log_+(q/(p m_ij')) <= 64 K q.                       (3)

For a zero row the last two requirements are vacuous. No regularity of the individual row weights, of the column degrees, or of the hash distribution has been assumed. Equation (2), a global ranking identity, is what eliminates the loglog factor: even if some individual branch reservoirs are very small, the total log deficit of each retained root is controlled.

Let \(C_i\) be the root \(i\) and all rows sharing any one of its virtual columns (possibly later than it). It contains all its preceding reservoirs. Its cardinality is at most \(1+s\Delta\); the membership relation \(u\in C_i\) is symmetric. Each \(C_i\) can intersect \(C_j\) for at most \((1+s\Delta)^2\) choices of \(j\) including itself. Greedy deletion thus extracts a family of roots \(I\subset U\) with pairwise disjoint FULL neighborhoods \(C_i\), of cardinality at least

    |I| >= |U|/(1+s Delta)^2 >= n0/(2(1+s Delta)^2).            (4)

All rows and roots in (4) are fixed before the Bernoulli sample. For \(s\le c\sqrt{\log r}\), \(\Delta=O_{K,\alpha}((s+1)^3)\) since \(k\ge r\); the denominator in (4) is polynomial in \(s+1\). In particular \(p|I|\ge c_{K,\alpha}r/(s+1)^8\). This disjointness is about row labels, and is enough for exact independence of all sample indicators used by different root tests. The numerical output coordinates of different neighborhoods need not be disjoint; their witnesses are used one at a time.

## 3. Random reservoirs: enough witnesses with a small expected physical residual

For each root \(i\in I\) test whether the root was sampled, and whether in EVERY incident reservoir \(F_{ij'}\) at least \(q\) rows were sampled. Within one root, its reservoirs are disjoint: any row in two would share two actual columns with the root. Hence these events are independent, including the root's own sample. For a reservoir of size \(m\ge L\ge q\), monotone thinning to \(p'=\min(p,q/m)\le1/2\) and the binomial mass at \(q\) give

    Pr[Bin(m,p) >= q] >= (mp'/q)^q exp(-2mp')
          >= exp(-2q - q log_+(q/(mp))).                     (5)

Here \({m\choose q}\ge(m/q)^q\) and \((1-p')^{m-q}\ge(1-p')^m\ge e^{-2mp'}\). The exact root test probability is therefore at least

    p exp(-2sq - 64 K q^2) >= p exp(-C1 s^2)                 (6)

by (3) and \(q=O_\alpha(s)\). This is a lower bound for each individual root, including roots of degree zero whose test consists just of the root inclusion. The factor \(\log(s)\) no longer occurs in the exponent. The preceding reservoirs can be large and of very unequal sizes.

Conditional on each root test succeeding, choose \(q\) of the sampled members uniformly in each reservoir, independently across its branches. Conditional on the exact counts of sampled rows the chosen set in a given reservoir is a uniform \(q\)-subset of that ENTIRE reservoir, by exchangeability of independent equal-probability Bernoulli indicators. Because the reservoirs are disjoint and conditioning is separately on counts in each, the chosen sets across different branches are independent. Distinct candidate rows within one branch cannot share any outer actual column (by C4-freeness), and no candidate row can meet another root branch column. Candidates in DISTINCT branches may have overlapping outer supports; we do NOT need to eliminate these collisions.

For a successful root of positive degree take the exact cancellation witness

    x_i=1,   x_l = -conj(S_ij)/(q conj(S_lj))
             for l attached to actual column j,    x_u=0 otherwise.

(For real matrices remove complex conjugation.) For every branch coordinate the contribution to \(S^*x\) cancels exactly, and no leaf contributes to a different root branch. For each actual branch \(j\) define, BEFORE selecting the leaves, the fixed vector \(z_{j\ell}\) for EVERY candidate \(\ell\) in that branch's virtual reservoir: it is \(-\overline{S_{ij}}/(q\overline{S_{\ell j}})\) times the conjugate column vector of the candidate row, with its coordinate \(j\) set to zero. Then the actual output for the chosen subsets is

    S*x = sum_j sum_{l in L_j} z_jl.

Within any one reservoir these fixed vectors have disjoint support, and relative weights give the literal norm bound

    ||z_jl||^2 = (|S_ij|^2/(q^2 |S_lj|^2)) sum_{c!=j}|S_lc|^2
                <= ||S_i||^2/q^2 <= M/q^2.                  (7)

Write \(Z_j=\sum_{\ell\in L_j}z_{j\ell}\) and \(m_j\) for this branch reservoir's full size. Conditional on every successful count, the \(Z_j\) are independent; their actual squared norm is at most \(M/q\) by disjointness. Their mean vectors satisfy

    E Z_j = (q/m_j) sum_{l in F_j} z_jl,
    ||E Z_j||^2 <= (q/m_j)^2 (m_j M/q^2) = M/m_j <= M/L.

The second line uses disjointness throughout the FULL reservoir, not merely its random sample. Independence gives the cross expectations exactly, even with arbitrary complex phases. Bounding their real parts by Cauchy yields the following nonnegative quantity on the root test, including the case of severe cross-branch outer collisions:

    E ||S*x||^2 = sum_j E||Z_j||^2 + 2 Re sum_{a<b}<E Z_a,E Z_b>
                <= s M/q + s(s-1) M/L <= alpha/4.            (8)

Here (1) with \(q\ge8Ms/\alpha\) and \(L\ge8M(s+1)^2/\alpha\) gives each term at most \(\alpha/8\). Markov's inequality on the actual total squared norm shows \(\Pr\{\|S^*x\|^2<\alpha\}\ge3/4\) conditional on the successful root test (even on every exact count). Since \(\|x\|^2\ge1\), every such outcome is a literal failed injectivity witness supported on sampled rows. A zero root alone gives a zero image with certainty. This argument makes the small residual a multiplicative constant-probability event on the possibly exponentially rare test success, not an unconditional bad probability subtracted from it.

The augmented experiments (test plus independent auxiliary leaf choices) are mutually independent for roots in (4), because they depend on disjoint actual row neighborhoods and independent auxiliary choices. Their numerical output coordinates need not be disjoint; we require just one witness. By (4), (6), and (8) the probability no such success occurs on a good intermediate pool is at most

    exp[-(3/4) |I| p exp(-C1 s^2)]
      <= exp[-c2 r (s+1)^(-8) exp(-C1 s^2)] = o(1)           (9)

uniformly when \(s\le c\sqrt{\log r}\) with \(c\) sufficiently small (for example so \(C_1 c^2<1/2\)). All independence here is supplied by the sampling of a FIXED matrix; no property of the original sketch distribution apart from (O), isotropy and sparsity is used.

The Bernoulli-selected subset of \(V_0\) has expected size \(r/2\) and size at most \(r\) with probability \(1-e^{-\Omega(r)}\). When it has size at most \(r\), enlarge it by uniformly choosing the needed additional rows from its complement in \(V_0\); on the remaining event, one may take a fresh uniform \(r\)-subset. By permutation invariance this final set is uniform among \(r\)-subsets of \(V_0\) (the actual numerical entries, pruning, root choices and leaf witnesses have no role in this enlargement rule). Any witness from the original Bernoulli subset stays valid after enlargement. Coupling with the first random intermediate pool, the resulting \(R\) is uniform among \(r\)-subsets of \([n]\), as required. Equations (1)–(9) and the initial good-pool probability prove the deterministic failure bound at least \(7/8-o(1)\).

## 4. General isotropic distributions and the exact prior gap

For isotropic \(\Omega\), \(\mathbb E\|\Omega\|_F^2=n\), and Markov gives \(\|\Omega\|_F^2\le10n\) with probability at least 9/10. Intersect with (O), obtaining probability at least 4/5. For all such fixed matrices the uniform-random-coordinate failure probability is at least \(7/8-o(1)\) by the deterministic argument. Hence

    E_R Pr_Omega[sigma_min(Omega_R*)^2 < alpha]
          >= (4/5)(7/8-o(1)) = 7/10-o(1) > 1/2.

There is thus a fixed \(R\) with failure probability greater than 1/2. This is the cited paper's averaging principle; the improvement is solely the stronger deterministic bound, now with \(\exp[-O(s^2)]\) root costs rather than \(\exp[-O(s^2\log s)]\).

**Prior and scope.** Beretta et al. 2611.12867v1 §§8–10 (notably Lemma 9.1, Lemma 9.4, Theorem 9.7 and Lemma 10.1) give the old general-overlap proof using a fixed forest, whose capture incurs the extra loglog loss. Their Definition 1.2 and Theorem 1.3 are the exact model and lower gap closed here. The virtual split and row-weight ordering are already in their §9.2. Our rank-deficit integration, independent random leaf choices and conditional cross-branch expectation are alternatives to their fixed-tree capture, and conditional expected-residual bound (8) permits the much smaller pool \(r(s+1)^2\). The sparse-support-independent theorem of Holden's [TR-08 solution, 12 September 2026](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/TR-08), applies to uniform fixed-cardinality supports, not arbitrary isotropic distributions with the global overlap condition. Its use of a uniform-support reservoir is credited as related; we do not claim priority for that probabilistic idea or the star witness. Direct current arXiv/GitHub/2025–26 searches found no equal-scope general overlap improvement. The separate iid precision/confidence result is not used in the theorem above. This establishes the full order-optimality claimed by neither prior lower in this general class. The exact constant and near-isometric upper remain open.

The base verifier checks literal weighted complex/real sparse matrices, exact cancellation and squared-image bounds in the special clean-support case, virtual-column rank lists and log-deficit product bounds using rational integer powers, disjoint full neighborhoods, and finite conditional reservoir selection and collision counts. The additional verifier checks the stronger actual (possibly colliding) outer-coordinate residuals, mean inner products and exact conditional expected-norm identity (8). The asymptotic probability bounds are mathematical proofs and are not inferred from finite fixtures.
