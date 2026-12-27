# Deterministic near-MM signed Hermitian eigendecomposition with two-sided relative action, independent of all scales

**Theorem.** For any real symmetric or complex Hermitian A of order n, any 0<ε<1/2, in the square-root Real RAM deterministically compute an exactly orthogonal/unitary Q and signed real diagonal D of literal Rayleigh values D_ii=(Q*A Q)_ii such that B=Q D Q* has exactly the same nullspace as A and

    ||(A−B)x||₂ ≤ ε ||A x||₂                  (every x),
    ||A†(A−B)||₂ ≤ ε,    ||(A−B)A†||₂ ≤ ε.

In particular inertia and zeros are exact, all positive and negative eigenvalues individually approximate multiplicatively when separately sorted, and

    (1−ε)|A| ≼ |B| ≼ (1+ε)|A|,
    −ε |A| ≼ B−A ≼ ε |A|.

On the exact active space B† also approximates the actual action of A† relatively within ε/(1−ε). For each fixed feasible MM exponent ω'>2 the arithmetic cost is O(n^{ω'} polylog(n/ε)); classical O(n³ polylog(n/ε)) is also possible. There is no condition number, initial bit-height, spectral range, or minimum spectral gap dependence. This is an exact-arithmetic theorem, not a finite-word stability or bit-cost theorem.

**Prior and precise extension.** We explicitly build on the [deterministic relative-Loewner PSD eigendecomposition for arbitrary exact-real/complex inputs](../psd-real-ram/README.md) (Diakonikolas–Tzamos–Kane STOC 2023 [2212.03008](https://arxiv.org/abs/2212.03008), §8 open arithmetic problem), especially its median-scale bounded spectral separation. Sobczyk [2410.21550](https://arxiv.org/abs/2410.21550), ICALP 2025, gives the bounded-additive eigensolver used below. Classical relative Hermitian perturbation theory, e.g. [Weyl-type relative perturbation bounds for eigensystems of Hermitian matrices](https://doi.org/10.1016/S0024-3795(00)00018-5), concerns perturbation guarantees, not this arithmetic algorithm. Direct current searches for deterministic strongly polynomial indefinite Hermitian eigenproblem, arbitrary-scale relative EVD and 2025–26 Jacobi/relative algorithms found no equal-scope strongly polynomial signed action-relative algorithm. Our proof does not claim that Loewner-comparing A² alone implies a literal signed EVD; the weighted projector argument below achieves it. It is also stronger than relative eigenvalues alone.

The earlier published [a9b2d1a1](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/a9b2d1a1), [12a23edf](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/12a23edf), [3bc6381d](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/3bc6381d), [b6f7e1ae](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/b6f7e1ae), and [09ec4a7e](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/09ec4a7e) have fixed-grid integer/dyadic high-relative eigensystems, SVD, PSD/signed pencils and exact infinite chains, including stronger finite-bit interfaces in those scopes. Those are credited, not rebuilt. New here is arbitrary exact-real/complex input, deterministic exact nullspace and actual unitary basis, signed relative action of both operators with no encoded scale parameter. No first signed EVD, first high-relative fixed-grid result, new ordinary MM exponent, or general nonnormal EVD claimed.

## 1. Balanced magnitude split

Separate ker A and its perpendicular by exact rank elimination and Gram Cholesky. Process only the invertible active Hermitian blocks H; singletons are exact. Let m be a block size and use the exact PSD matrix H². Apply the preceding PSD median-scale and bounded additive separation construction (its §1) to H². Explicitly, if j=floor(m/2)+1 and e_i are the positive elementary symmetric eigenvalue functions of H², μ=e_j/e_{j−1} approximates its j-th largest eigenvalue within factors m. Compute F=H²(H²+μ I)^−1, bounded in (0,I), and an exactly unitary Z with offdiagonal Frobenius residual ν=2^−20 δ/m³, where δ=ε/[10000(1+ceil(log₂ n))]. This uses the bounded additive solver, exact Gram Cholesky, and inverse-polynomial tolerance, not a relative inverse of F. The preceding PSD theorem's §1 gives gap-midpoint thresholds in [1/(32m+1),1/(16m+1)] and [16m/(16m+1),32m/(32m+1)] after sorting actual diagonal values of Z*FZ. The thresholds are at distance at least 1/[200m(m+1)] from all approximate labels. Thus the approximate high/low banks U_+,U_- are exactly perpendicular and have dimensions at most floor(m/2) each, the same as the corresponding true magnitude eigenspaces of H. Each is a graph with norm at most δ over its true space (true F-eigenvalue leakage by the gap, followed by inversion of the projected bank). The true magnitude cutoffs are

    a ∈ [sqrt(μ/(32m)), sqrt(μ/(16m))],
    b ∈ [sqrt(16m μ), sqrt(32m μ)],

so b/a≤32m. No ordering by signed value is made; large negative and large positive values are both in the high bank. Empty banks are allowed.

## 2. Weighted orthogonal projector correction

Correct exactly as actual *physical* spaces,

    W_+=ran(H U_+),      W_−=ran(H^−1 U_−).

They are mutually orthogonal since H=H* and U_+*U_−=0. Form exact orthonormal bases for these banks and their common perpendicular W₀ using Gram Cholesky and exact rank. To bound the real block pinching, work in a true eigenbasis H=diag(L,R) for one bank. L and R are invertible signed Hermitian matrices, with disjoint coordinates. The original approximate bank is graph [I;T] with ||T||≤δ. At high magnitudes ||R||·||L^−1||≤1, and its corrected graph is B_g=R T L^−1. At low magnitudes ||L||·||R^−1||≤1, corrected graph is B_g=R^−1 T L. In either case ||B_g||≤δ and, crucially,

    C=R B_g L^−1,          D_g=L B_g* R^−1
    satisfy ||C||≤δ,       ||D_g||≤δ.

For the high bank C=R²T L^−2 and D_g=T*; for the low bank C=T and D_g=L²T* R^−2. These bounds use just the ordered magnitudes and submultiplicativity, not positivity of either signed block.

Let P be the exact orthogonal projector onto the corrected graph and P_* the true bank projector diag(I,0). Using the literal formula P=[I;B_g](I+B_g*B_g)^−1[I,B_g*], one obtains

    H P H^−1=[I; C](I+D_g C)^−1[I,D_g].

This similarity is not necessarily an orthogonal projector, and we bound it directly. Since ||D_g C||≤δ², its inverse block has norm≤1/(1−δ²) and differs from I by at most δ²/(1−δ²). The four block differences from P_* (upper-left, upper-right, lower-left, lower-right) have total norm at most (2δ+2δ²)/(1−δ²) = 2δ/(1−δ)≤3δ for δ≤1/3. The same bound holds for the unweighted graph by substituting C=B_g,D_g=B_g*. Hence

    ||P−P_*||≤3δ,       ||H(P−P_*)H^−1||≤3δ.          (1)

Since P_* exactly commutes with H, the actual commutator satisfies ||[H,P]H^−1||≤6δ. This holds for each corrected high and low bank, including an empty one (zero commutator). For their actual orthogonal complement P₀=I−P_+−P_−, the bound is ≤12δ. Let

    H_pin=Σ_{i∈{+,0,−}} P_i H P_i.

The identity H_pin−H=Σ_i P_i[H,P_i] gives

    ||(H_pin−H)H^−1|| ≤24δ.                           (2)

The adjoint gives the same left action bound because all actual matrices are Hermitian. In particular H_pin is invertible when 24δ<1, so *every* nonempty actual compressed block is invertible regardless of sign cancellation. There is no use of positive-definite Loewner order on an indefinite block.

## 3. The actual middle is safely scaled, and recursion preserves both actions

Take x∈W₀. By (1) with the true low bank, ||P_{−,*}x||≤3δ||x|| because P_−x=0. On its true perpendicular every H-eigenvalue has magnitude≥a. Orthogonality in the true eigenbasis then implies ||Hx||≥a sqrt(1−9δ²)||x||. For the upper bound, since P_+ x=0, (1) with the true high bank gives

    ||H P_{+,*} x|| ≤3δ ||Hx||,

where we apply its weighted difference to Hx. The remainder H(I−P_{+,*}) has operator norm≤b. Thus ||Hx||≤b||x||/(1−3δ). These statements also hold with empty bank because in that case the true cutoff applies to the whole space. H_pin x=P₀Hx; by (2),

    (1−24δ)||Hx||≤||P₀Hx||≤||Hx||.

Consequently the ACTUAL middle compressed Hermitian matrix H₀ has all singular values in [a/2, 2b], condition number ≤4b/a≤128m, irrespective of how signs are distributed. Middle bounded additive EVD (rescale by 2b) followed by exact Gram reorthogonalization as in the preceding PSD theorem delivers Frobenius offdiagonal at most δ a/2, and all returned diagonals are actual Rayleigh values. Its pinched diagonal approximation has relative action error≤δ using ||H₀^−1||≤2/a. It also has exact same inertia by nonsingularity of the interpolation.

Recurse on the actual high and low Hermitian compressed blocks, each of size at most floor(m/2). At every level the literal orthogonal block transformation and the diagonals inside blocks are retained. For any approximation B' of H_pin with relative action error e', use

    (B'−H)H^−1=(B'−H_pin)H_pin^−1·H_pin H^−1
                 +(H_pin−H)H^−1.

Its norm is at most (1+24δ)(1+e')−1. Block direct sums take the maximum action norm; orthogonal coordinate changes preserve it. Hence by depth≤1+ceil(log₂ n) and middle tolerance δ, the total error is ≤(1+24δ)^{2+2ceil(log₂ n)}−1≤ε with our generous δ. The adjoint yields the left action bound globally. The diagonal is literal Rayleigh because rotations in later steps occur inside already split physical orthogonal banks, leaving their diagonal block forms equal to the true compressed forms. Nullspace was separated initially; all remaining approximate blocks invertible.

Work per node is a constant number of MM, inverse, Gram factor, rank, characteristic polynomial and bounded additive EVD computations at inverse-polynomial normalized accuracy. Characteristic polynomial is obtained by the same Keller-Gehrig algorithm cited in the PSD proof. Sum per depth m^{ω'}≤n^{ω'}2^{−(ω'−1)depth} for the recursively retained high/low sizes. The middle is finished once; classical median bracketing and additive Jacobi give the stated cubic polylog alternative by the preceding PSD theorem, applied to H². No spectral-precision parameter from the original H is used, even if it is indefinite with highly disparate scales.

## 4. Inertia, signed eigenvalues, absolute value and inverses

On the exact active space let E=B−A. From ||EA^−1||≤ε and Hermitianness, E²≼ε²A² by congruence. Taking PSD square root (operator monotone), |E|≼ε|A|; since −|E|≼E≼|E| this proves the signed form bound. Both endpoint matrices A±ε|A| share its eigenbasis and scale each positive and negative eigenvalue by 1±ε in the appropriate orientation. Weyl minmax bounds the correspondingly sorted signed eigenvalues of B between those endpoints. Inertia and zero labels follow; the nullspace is also already literal. Similarly the action inequality (1−ε)||Ax||≤||Bx||≤(1+ε)||Ax|| yields (1−ε)² A²≼B²≼(1+ε)² A² and therefore the absolute-value bound by square root monotonicity.

On the active space B A^−1=I+EA^−1 has inverse norm≤1/(1−ε). The identities (B^−1−A^−1)A=−B^−1 E and A(B^−1−A^−1)=−E B^−1, together with both original relative action bounds and Neumann estimates, give both inverse relative action errors ≤ε/(1−ε). Extend on the common exact kernel by zero. The same theorem by Cholesky whitening applies to ordinary definite-mass Hermitian generalized eigensystems in the whitened coordinates; it is not an unwhitened relative-action or semidefinite infinite-chain claim. This is the new arbitrary exact-real arithmetic interface, distinct from the prior fixed-grid signed pencil bit algorithms.

The exact replay exercises signed weighted projectors, orthogonal high/low physical banks, actual pinch identities and middle-scale guards on rational witnesses with enormous magnitude spread, including complex Hermitian via exact realification. It is finite algebra testing, not empirical proof of the algorithmic theorem.
