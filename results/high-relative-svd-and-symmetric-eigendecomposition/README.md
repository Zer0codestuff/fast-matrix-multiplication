# High-relative-accuracy SVD and signed symmetric eigendecomposition in finite-bit arithmetic

December 25, 2026. Three complementary independently audited results, with exact finite controls.

## General integer or common-grid fixed-point matrices

For an arbitrary real integer matrix of size at most N in each dimension and entries of at most s bits, put b=s+O(log N) and p=O(log(1/epsilon)). The algorithm computes the exact rank and every nonzero singular value to relative error epsilon, with actual short dyadic left/right frames and an exact factorized two-sided multiplicative backward representation

    Uhat Sigmahat Vhat^T = (I+E_L) A (I+E_R)^T,
    ||E_L||, ||E_R|| <= epsilon.

The symmetric signed analogue preserves positive and negative eigenvalue counts and has one near-identity congruence. It is deterministic at promised full rank and Las Vegas for arbitrary rank. No input condition-number or supplied decomposition promise is needed. The ordinary square-only cost is soft-O(N^(a+1/2) b+N^a p); batched exact rational inverse-bank access replaces the first exponent by

    max(a+1-beta, R(beta), 2+beta(a-1)),

where R(beta) is an admitted rational exponent for N-by-N times N-by-N^(1+beta) multiplication. Using only the published SODA 2025 square and rectangular bounds gives actual bit work soft-O(N^(2.831339+xi)b+N^(2.371339+xi)p), for every fixed positive slack xi. The named late-2026 exact rational square/rectangular hypotheses give the conditional numerical specialization 2.706+xi (with 9/4+xi on the p term). Both bounds are subcubic for ordinary compact input and inverse-polynomial relative accuracy. The key is that integrality bounds the total logarithmic spectral height: only a skinny nonzero tail needs long coefficient arithmetic. A high-precision normwise kernel, exact integer inverse-bank access and inverse (not forward) opposite-space transport isolate the tiny singular directions.

Proofs: [integer theorem](integer/PROOF.md), [batched refinement](batched/PROOF.md).

## Rank-sensitive integer input: near-input high-relative accuracy

For arbitrary integer rank r, the complementary rank-sensitive Las Vegas algorithm costs

    soft-O(N^2 b + T(N,max(1,r)) b + r^a(r b+p)
             + N max(1,r)^(a-1)(b+p)),

with T the admitted compact square-times-thin product cost. If the true rank is supplied as a promise, the T term is unnecessary. With the published rational square exponent, known-rank matrices attain near-input-size actual bit work up to rank N^(2/(a+1)), about N^0.593 with published arithmetic and fixed slack. For unknown rank the same near-input-size conclusion throughout the square-root rank range uses the explicitly named December 2026 exact thin-product upper; the generic Las Vegas bound above is independent of it. Both variants return the same complete relative SVD and signed symmetric multiplicative backward factors. A checked compact scalar residual certificate establishes the unknown rank. All long precision stays in an r-by-r core: since the physical frame lift has a rigorously bounded result, a centered modular lift can discard huge integer parts of coefficients after sufficiently fine absolute fractional rounding, while exactly preserving the bounded product. The output is a thin nonzero frame, not a full nullspace basis.

Proof: [rank-sensitive theorem](rank-sensitive/PROOF.md).

## Arbitrary compact scales supplied as a rank-revealing decomposition

For A=X D Y* with supplied full-column-rank well-conditioned outer factors X,Y, nonzero signed compact dyadic middle diagonal D, and arbitrary independent encoded exponents, the algorithm computes complete relative nonzero singular values, exact zero count, true paired relative-gap cluster frames and a multiplicative backward factorized reconstruction. Actual deterministic bit work is (m+n) r^(a-1+xi) times polynomial factors in the encoded widths and logarithms of the requested tolerances and outer-factor condition bounds. The working ordinary fixed-grid precision is logarithmic in these parameters (compact exponent fields counted separately), independent of the condition or exponent spread of A, even its logarithm. The signed Hermitian X D X* and bounded SPD-metric signed/block-diagonal pencil forms are also covered. This is a supplied-factor theorem, not a claim that arbitrary ill-scaled input has a cheaply obtainable such decomposition.

Proof: [supplied RRD theorem](rrd/PROOF.md).

## Literature and evidence

The proofs explicitly credit classical high-relative RRD theory (Demmel et al., LAA 1999), the deterministic tridiagonal eigenvalue-only bit algorithm of Sobczyk (ICALP 2025), the exact deterministic integer solve of Birmpilis–Labahn–Storjohann (ISSAC 2019), and actual finite-field column basis acquisition of Cheung–Kwok–Lau (JACM 2013). Current primary comparators include Zhou–Tisseur–Webb's 2026 mixed-precision Jacobi error bounds, Demmel–Luo–Schneider–Wang's fast Jacobi sweep complexity, and DBDSVDMR3 for bidiagonal matrices (December 2026). Their scopes differ from a complete, condition-unrestricted fixed-grid relative SVD or deterministic near-MM supplied-RRD multiplicative backward factorization. The published subcubic exponent uses Alman et al., SODA 2025; conditional arithmetic bounds explicitly name the recent rational preprints. No formal new matrix multiplication exponent, arbitrary separate exponent promise for the unstructured integer theorem, arbitrary nonnormal diagonalization, fixed IEEE implementation, hardware performance, or measured runtime is asserted.

Run `bash replay.sh` with Python 3 and SHA-256 tools. Each exact verifier/reference pair is preserved literally from the independently reproduced source. The tests execute finite rounded-grid kernels, exact rational identities, tiny-mode and cluster controls; published subroutine algorithms are invoked analytically, not reimplemented for asymptotic performance in the checker. The witnesses in the theorem need not be output. Finite tests complement the analytic proofs and are not benchmark claims.
