# Rank two is already NP-hard for generalized KL matrix approximation

28 December 2026. **Theorem.** For positive rational A, write

    K(A,X)=sum_ij [A_ij log(A_ij/X_ij)−A_ij+X_ij],   X≥0, rank(X)≤2,

with infinite loss when a positive A entry has X entry zero. The problem of deciding whether the global minimum is at most a rational threshold is NP-hard under deterministic polynomial-time many-one reductions. In fact there are strictly positive symmetric diagonally dominant positive definite integer inputs, with equal row and column sums and polynomial encoding length, on which a promised additive error of even ONE in this objective is NP-hard. The same holds for rank-two NMF (nonnegative factors) and for the variant X=WW^T with W≥0 and two columns. For symmetric positive doubly stochastic rational inputs, the result gives an explicit gap of size 2^(-poly(n)) and remains true if the approximant must itself be doubly stochastic. Thus polynomial time at arbitrary precision poly(log(1/epsilon)) is impossible unless P=NP, even at the first nontrivial rank. No claim of strong NP-hardness (the integer magnitudes grow exponentially), fixed relative approximation hardness, reverse KL divergence, or hardness of the rank-one problem.

**Stronger companion.** [STRONG.md](STRONG.md) proves strong NP-hardness with polynomially bounded positive integer inputs and integer thresholds, conditional on Bonnet’s December 2026 Minimum Bisection gap theorem (which builds on the recent OpenAI Uniform Sparsest Cut result). It also gives an inverse-polynomial gap for normalized probability tables and excludes an FPTAS under that named premise. The independent theorem below needs only classical Simple Max Cut. Both proofs and exact fixtures were independently audited; replay both with `bash replay.sh` and `bash replay_strong.sh`.

**Prior gate.** [Gillis–Shitov, Low-Rank Matrix Approximation in the Infinity Norm, arXiv:1706.00078 and published article §1](https://arxiv.org/abs/1706.00078) explicitly lists KL divergence as the exception where NP-hardness of ordinary low-rank approximation was not known. [Huang–Sidiropoulos, arXiv:1711.07925](https://arxiv.org/abs/1711.07925) establish the closed-form globally optimal rank-ONE generalized KL approximation, with higher-rank latent-variable likelihood and an iterative method. [Algorithms for Nonnegative Matrix Factorization with the Kullback–Leibler Divergence, arXiv:2010.01935](https://arxiv.org/abs/2010.01935) gives practical iterative nonsmooth/nonconvex optimization algorithms, not this fixed-rank complexity result. Crucially, [Arnaud Vandaele, October 2026, arXiv:2610.21874v1](https://arxiv.org/abs/2610.21874) already proved strong NP-hardness of rank-two FROBENIUS NMF, even symmetric completely positive integer input. We make NO new claim for that solved question (and do not use that proof). Ordinary rank and nonnegative rank coincide at rank at most two, by the elementary two-dimensional pointed-cone argument; general exact NMF hardness does not give the present result. Current targeted arXiv/GitHub/2025–26 searches found no equal-scope rank-two generalized KL hardness theorem. The sole standard complexity input below is Simple Max Cut (Garey–Johnson–Stockmeyer, 1976, [DOI](https://doi.org/10.1016/0304-3975(76)90059-1)). This is a general matrix approximation/likelihood optimization result.

## 1. Actual minimizers and the quantitative rank-two stochastic rigidity lemma

First assume A is strictly positive and doubly stochastic of order n, n even and n≥4. The global minimum over nonnegative rank at most two matrices exists: a positive rank-one candidate has finite loss, each scalar summand is nonnegative, and as X_ij tends to zero or infinity its summand tends to infinity. Thus a sublevel containing an optimizer is compact in strictly positive matrices, and rank at most two is closed. Every global optimizer X is doubly stochastic. Indeed if a row sum is s>0, replace that row by itself divided by s; the rank constraint is preserved and the exact change in K is log s+1−s≤0, strictly negative unless s=1. The analogous column scaling proves the column condition too. This argument concerns an unrestricted optimum, not an assumption of provided marginals or a symmetric optimizer.

For any positive doubly stochastic X put d_i=X_ii,

    L0(X)=−sum_i log d_i,   L*=n log(n/2).

Since X−J/n kills the constant vector on both sides, rank(X)≤2 gives rank(X−J/n)≤1 (use the decomposition into the constant line and its orthogonal complement). Write X=J/n+σuv^T, with σ≥0, u,v real unit vectors of zero sum, unless X=J/n which is covered by σ=0. Doubly stochasticity gives ||X||_2≤1 by rowwise Jensen followed by the column sums; hence σ≤1. Therefore tr X=1+σ u^T v≤2. AM–GM gives L0≥L*. We need a stronger stability statement than merely continuity near the two-block maximizers.

**Rigidity lemma.** Let 0≤ε=L0(X)−L*≤1/(10^4 n^10). There is a balanced bipartition S,T of the n indices such that every cross-block X_ij (in EITHER direction) is at most 20 n ε.

Proof. The rank-one case is excluded by L0−L*=n log 2. Since −log t has second derivative ≥1 on (0,1] and every d_i≤1, expansion at 2/n gives

    ε ≥ (n/2)(2−tr X)+(1/2)sum_i(d_i−2/n)^2.               (1)

Write e=2ε/n. Thus σu^T v≥1−e, 1−σ≤e, 1−u^T v≤e and ||u−v||_2≤sqrt(2e). Denote M=max_i u_i, m=−min_i u_i, P=max_i v_i, q=−min_i v_i. These four extrema are positive, at most one, and satisfy

    n M m−1 = sum_i (M−u_i)(u_i+m) ≥0,
    n P q−1 = sum_i (P−v_i)(v_i+q) ≥0.                     (2)

In particular all extrema are ≥1/n. Entrywise nonnegativity in the actual rank-one factor gives the two constraints σ M q≤1/n and σ m P≤1/n. Multiplying them and using (2) yields M m≤1/(σ² n), and the same for Pq. Since e≤.1, σ^(-2)−1≤4e. If a number t is between −m and M, its distance to the closer endpoint times (M+m)/2 is at most (M−t)(t+m). Consequently (2), and M+m≥2/sqrt n, show

    sum_i dist(u_i,{M,−m}) ≤ 4e sqrt n,
    sum_i dist(v_i,{P,−q}) ≤ 4e sqrt n.                     (3)

At the stated ε, these distances are <1/(4n), so all coordinates have magnitude≥3/(4n) and their nearest-endpoint signs equal their actual signs. Also sqrt(2e)<1/n, so u and v have exactly the SAME sign pattern. Let S be the positive group, p=|S|. Both groups are nonempty.

From σ M q · σ m P≥σ²/n² and each factor≤1/n we obtain σ M q≥σ²/n, likewise σ m P≥σ²/n. For i in S, j in T, put a_i=M−u_i, b_j=v_j+q. Then

    X_ij=1/n−σ M q+σ(M b_j+q a_i−a_i b_j)
        ≤ 2e/n+a_i+b_j ≤10e sqrt n.                       (4)

The same calculation interchanging the signs handles the other cross direction. This is LINEAR in the trace-loss scale, not a square-root closeness bound: it is needed to preserve the first-order logarithmic coefficient. For i,j∈S, (3) implies |X_ij−X_ii|≤8e sqrt n. Sum row i∈S: |1−p d_i|≤18 n^(3/2)e by (4) and this difference bound. Combining with (1),

    |1−2p/n| ≤18 n^(3/2)e+n sqrt(2ε) <1/n.

The last inequality follows from ε≤1/(10^4 n^10), n≥4. Since n is even, p=n/2 exactly. Equation (4) is ≤20nε, as asserted. All arguments apply to an arbitrary nonsymmetric optimizer, including arbitrarily small positive entries. No spectral gap of the input is assumed. The zero ε limit gives exact balanced projectors.

## 2. A positive dyadic likelihood perturbation that detects Minimum Bisection

Minimum Bisection is NP-hard already on ordinary unweighted even-order graphs: take Simple Max Cut on an m-vertex graph, append m isolates so any cut of the original extends to a bisection and vice versa, then complement the resulting graph. Each bisection crosses exactly m² potential vertex pairs, so minimizing complement crossings is equivalent to maximizing the original cut. This elementary reduction uses only the cited Simple Max Cut theorem.

Let G be an n-vertex simple graph with n even, n≥4; let c* be its minimum bisection edge count. Set H=1000 n^4 (integer), δ=2^(−H), S0=log(1/δ)=H log 2. Define the actual symmetric input A by

    A_ij=δ 1_{ij edge}+δ²  (i≠j),
    A_ii=1−sum_(j≠i) A_ij.

All entries are strictly positive. A is doubly stochastic, diagonally dominant, and SPD (it is I minus the weighted Laplacian with max weighted degree ≤2nδ, whose spectral norm is ≤4nδ<1). Rational bits O(H) per entry are polynomial. The δ² background, even at missing edges, ensures positivity without changing the leading graph coefficient. Put C(A)=sum A_ij log A_ij. For any doubly stochastic approximant, K(A,X)=C(A)+L(X) with L(X)=−sum A_ij log X_ij. The ordinary unrestricted optimizer from §1 is of this form.

For any balanced partition of vertex set into two equal parts, let P be its actual block-averaging orthogonal projector, with within-group entries 2/n and cross entries zero. The matrix

    X_δ=(1−δ)P+δ J/n

is positive doubly stochastic, rank two and PSD. Within each group, including diagonals, its entries are (2−δ)/n, and between groups δ/n. Thus if c is the cut size of this partition its literal negative log-likelihood is

    L(X_δ)=n log(n/(2−δ))
             +2(δ c+δ² n²/4) log((2−δ)/δ).                 (5)

In particular, using c*, −log(1−δ/2)≤δ and log(2−δ)≤log2<1,

    L_opt ≤ L*+2δ c* S0+3δ n².                            (6)

Here δ(S0+1)≤1 and n≥4 suffice for the constant. More coarsely, L_opt≤L*+3δ n²(S0+1), since c*≤n²/4.

For its actual unrestricted optimizer, row deficits on the input diagonal are at most 2nδ. As all X entries≤1, the off-diagonal terms of L are nonnegative, so

    L(X)≥(1−2nδ)L0(X).

Using the coarse upper bound, L*≤n², S0≥n and 1−2nδ≥1/2, gives

    0≤ε=L0(X)−L*≤20δ n² S0=:ε0.                          (7)

For the explicit H this ε0 is ≤1/(10^4 n^10): from H≥8, 2^H≥binom(H,4)≥H^4/384, and S0≤H, whence ε0≤7680 n²/H³=0.00000768/n^10. Apply the rigidity lemma to X. Its balanced sign partition cuts at least c* original edges, and each cross entry is at most 20n ε0≤400 δ n³ S0. Set E0=log(400 n³ S0), so the negative logarithm of every cross entry is at least S0−E0>0. We can ignore all other off-diagonal contributions (including the positive background). The maximum loss from the diagonal weights versus L0 is at most 2nδ L0≤2n³δ, because (7) gives L0≤n² for n≥4 (L*≤n log n and ε0<1). Therefore

    L_opt ≥ L*+2δ c* S0−δ n² E0−2δ n³.                    (8)

Indeed use 2 directed entries per undirected crossing, S0−E0 positive, and 2c*≤n².

The error terms in (6) and (8) are both ≤δ S0/4. Explicitly H=1000 n⁴, H/2≤S0≤H, and E0≤log(400000 n⁷)≤20+7n; hence n² E0+2n³≤14 n³≤S0/4 for n≥4, as is 3n². Also S0>E0. We have the uniform narrow intervals

    C(A)+L*+2δ c* S0−δ S0/4 ≤ K_opt
      ≤ C(A)+L*+2δ c* S0+δ S0/4.                         (9)

In particular this distinguishes adjacent integer bisection counts. The finite positive perturbation, not an unquantified asymptotic likelihood expansion, establishes the decision reduction.

## 3. Rational decision, high-accuracy gap, integer and symmetric variants

Given a minimum-bisection threshold k, choose a rational threshold T within δ S0/8 of

    C(A)+L*+(2k+1)δ S0.

This precision needs O(H+polylog n) bits. It is obtainable in polynomial bit work: for positive rational x use power-of-two range reduction x=2^a u with 1≤u<2; the convergent series log u=2 sum_(j≥0) ((u−1)/(u+1))^(2j+1)/(2j+1) has ratio bounded by 1/9, and the same scheme computes log2. Each rational sum/product and a sufficient number of terms have polynomial bit length. Apply to the finite positive input entries, n/2, and 2. The exact strict interval separation (9) gives yes/no gap around T at least δ S0/2 on both sides. A one-sided objective estimate within δ S0/4, or a two-sided estimate with that absolute error, decides Minimum Bisection. This is a usual finite rational promise reduction with transcendental objective values, not an assumption of exact comparisons of arbitrary logarithmic expressions. It rules out a global optimizer with time polynomial in the input bits and log(1/epsilon) for arbitrary additive accuracy.

To obtain positive INTEGER input, scale both banks by c0=δ^(−2), so B=c0 A is integer: each off-diagonal is 1 or 1+δ^(-1), diagonal is c0 minus their row sum. B has equal row/column sums c0, is SPD and strictly diagonally dominant. It is even completely positive: write it as the sum of nonnegative rank-one outer products B_ij(e_i+e_j)(e_i+e_j)^T for i<j, plus diagonal outer products with coefficients B_ii−sum_(j≠i)B_ij>0. The generalized KL loss is positively homogeneous, K(c0 A,c0 X)=c0 K(A,X), so the same rational threshold multiplied by c0 has gap at least S0/(2δ)>2. Absolute additive error one is NP-hard. All integers and the scaled threshold have polynomial binary length, but their values are exponentially large, so this is not a strong NP-hardness assertion. One may also normalize A to total mass one, dividing the gap by n; the high-accuracy version remains NP-hard for genuine probability tables.

For ordinary nonnegative rank-two NMF, every nonnegative matrix of ordinary rank at most two admits a nonnegative factorization of inner dimension at most two: the nonnegative intersection of its two-dimensional column space is a closed pointed polyhedral cone, with at most two boundary rays (or dimension at most one). Every column is a nonnegative combination of these ray vectors. Conversely any such NMF has ordinary rank≤2. Thus the same unrestricted optimum and both decision inequalities apply.

For the symmetric factor restriction X=WW^T with W≥0 and two columns, the lower bound is automatic from the unrestricted ordinary-rank problem. Every candidate in (5) is feasible: writing a=(2−δ)/n and b=δ/n, assign the row (sqrt a,0) on one group and (b/sqrt a,sqrt(a−b²/a)) on the other. The actual row inner products are a within group and b across. Scaling W by sqrt(c0) handles B. Consequently the same upper and lower value intervals and the same hardness gap hold, without imposing symmetry on an unrestricted optimizer. All bounds also apply if we require X itself doubly stochastic (or row/column sums c0 after scaling), since the candidate is so and the unrestricted optimum already had that property.

The polynomial-bit high-accuracy complexity boundary of this loss is thus rank one versus rank two. This does not claim that common moderate-accuracy iterative methods fail, nor that the reduction uses small integer magnitudes or supplies hardness at a constant relative error. It answers the previously unresolved NP-hardness question for the ordinary rank-constrained generalized KL loss, at the smallest possible nontrivial rank and already under highly structured strictly positive input.

## Reproduction scope

The exact checker verifies the rigidity algebra on actual rational (not merely diagonal) rank-two stochastic matrices, their physical sign partition and both cross directions, the linear trace-deficit control and endpoint identities. It also checks actual positive graph matrices and balanced rank-two candidates, their precise likelihood coefficient identities, and rational constant/gap guards. It is not a numerical optimizer or an empirical proof of the general theorem; the NP-hardness reduction is the analytic argument above.
