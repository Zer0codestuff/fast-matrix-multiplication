# Complete high-relative spectral decomposition at the matrix multiplication bit rate

For arbitrary fixed-grid real integer/dyadic matrices, with dimensions at most N and input width b, the algorithms compute all nonzero spectral magnitudes relatively to epsilon, even when singular values or eigenvalues are exponentially tiny. The bit bound is

    O~(N^a (b + log(1/epsilon)))

where a is any admitted exact bounded-integer matrix multiplication exponent (fixed positive arithmetic slack and polylogarithmic factors allowed). Thus the published SODA 2025 arithmetic bound gives exponent 2.371339 + slack; the named later 9/4 exact arithmetic bound gives 2.25 + slack conditionally. No lower bound on SVD or eigendecomposition, new ordinary MM exponent, or hardware timing is claimed.

## Results

* [Core real sparse inverse expansion and adaptive whitening](core/PROOF.md). Deterministic complete high-relative SVD for full-rank input and Las Vegas exact rank for arbitrary input. Actual short dyadic left/right frames and a multiplicative backward witness. The same proof obtains positive-semidefinite generalized pencil eigenvalue ratios, including exact zero, infinite and common-kernel quotient dimensions, at the same bit rate. The pencil assertion is for values, not expanded physical generalized eigenvectors.
* [Signed symmetric eigensystems and matched singular clusters](signed-and-clusters/PROOF.md). True forward angular accuracy on matched singular cluster frames and complete signed symmetric eigenvalues/eigenspaces, including exact inertia, even for rank-deficient integer matrices. Actual short dyadic signed frames yield a near-identity symmetric congruence witness, and the assigned compact eigenvalue magnitudes have relative error epsilon. Repeated eigenvalues are treated as clusters; no individual vector inside an unresolved degenerate space is claimed.

For known rank r, the core admits input/acquisition plus short rectangular products and r^a spectral work. Its stated rank thresholds for near-input-square bit work are N^0.756 using published arithmetic or N^0.828 under the named later rectangular arithmetic. This is not a claim for unknown rank beyond the certified acquisition bound.

## What changes

The classical sparse modular inverse expansion is credited to Pauderis–Storjohann and [Birmpilis–Labahn–Storjohann, ISSAC 2019, §3 and Lemma 2](https://cs.uwaterloo.ca/~astorjoh/issac19.pdf). The new algorithm uses a real bounded short-grid residual analogue and evaluates it only on the remaining thin bank. The adaptive spectral-height count controls the product of dimension and precision at every stage, including the final very small modes. Its exact long coefficients are handled by digit packing and bounded-result modular lifts. No full-size long-word inverse or eigendecomposition is carried out at the smallest singular value's absolute precision. The signed proof uses the classical SVD-to-signed-eigenproblem idea of [Dopico–Molera–Moro (2003)](https://doi.org/10.1137/S089547980139371X), with relative cluster tracking and a cancellation-safe paired sign recovery in bounded matrices.

The [previous integer high-relative SVD theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/12a23edfc0812e914f33e000836f3a7b92a9ef3a/results/high-relative-svd-and-symmetric-eigendecomposition) used a dimension exponent of 2.831339 with published arithmetic or 2.706 under the later rectangular hypothesis. This result removes that excess dimension exponent in the stated input/accuracy-bit model. Classical high-relative Jacobi and the deterministic finite-bit normwise eigenvalue theorem of [Sobczyk, ICALP 2025](https://arxiv.org/abs/2410.21550) are credited in the proofs; their distinct accuracy and conditioning scopes are discussed there.

The results require exact common grid input, not separately encoded arbitrary entry exponents for an unstructured matrix. They do not promise componentwise relative eigenvector entries, resolve an arbitrarily small unknown within-cluster gap, solve arbitrary indefinite generalized pencils, or claim a hardware speedup.

## Reproduction

Run bash replay.sh with Python 3 (3.10 or later) and shasum. It checks all files against the frozen manifest and cold reproduces both exact rational fixture streams byte for byte. The fixtures cover short-grid real sparse inverse recurrences, noncommuting products, actual packed long-bank actions, variable heights, centered modular lifts, signed cluster rotations and exact multiplicative witnesses, rank compression and genuinely tiny modes. They are mathematical regression controls, not timing measurements or substitutes for the asymptotic proof. The proofs have undergone independent internal mathematical audits; they are research notes, not an external peer-reviewed publication.
