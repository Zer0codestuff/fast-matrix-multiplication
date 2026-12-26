# Complete boundary spectral support of diagonalizable matrices: sharp query threshold and near-input bit computation

26 December 2026.

This package gives a sharp geometry-dependent transition for learning the **distinct spectral labels**, not eigenvectors or multiplicities, of a diagonalizable matrix from one-sided matvec access. Its strongest positive result also has an actual finite-bit implementation for ordinary fixed-grid sparse matrices.

## Main results

* **Normal matrices, full spectral support.** One-sided O(min(n, epsilon^-1 log(n/delta))) exact queries for Hausdorff error epsilon times spectral radius. The unitary lower (even adaptive two-sided access) matches the log(n)/epsilon regime at fixed confidence, epsilon at least n^-1/4; an additional high-accuracy Haar result is stated in the proof. This estimates support, not Wasserstein spectral density or multiplicity.
* **General diagonalizable matrices, outer labels.** Write R for the original spectral radius, K for an upper bound on eigenbasis condition. For any fixed 0<=c<2, O_c(min(n,epsilon^-1 log(nK/delta))) one-sided queries cover all true labels with magnitude >=(1-c epsilon)R to error epsilon R, and every report is within epsilon R of a genuine label. This answers the all-near-largest-label strengthening of [Amsel et al., Simons Workshop Problem 3.9](https://arxiv.org/html/2602.05394v3#S3.SS5) at c=1, with no supplied radius. The same proof gives a translation-invariant analogue: replace R with the unknown spectral diameter D and require all true labels whose depth from the boundary of the actual spectral convex hull is <=c epsilon D. This includes every distinct label of a diagonalizable matrix whose spectrum is on a convex boundary, including a line segment.
* **Sharp factor-two threshold, including equality.** For every fixed c>=2, either of these boundary tasks requires Omega(min(n^(1/3),gamma epsilon sqrt(n))) one-sided queries on a family with eigenbasis condition <=(1+gamma)^2, for any fixed small positive gamma and sufficiently small fixed epsilon. Thus at fixed accuracy and eigenbasis bound arbitrarily close to one, logarithmic n below two becomes polynomial n at and above two. These are exact adaptive-oracle lower bounds, not explicit-input bit lower bounds. Full-support nonnormal versus normal and one-sided versus two-sided query separations are also proved. The varying-c or varying-K crossover is not characterized.
* **Polynomial additional real arithmetic.** The positive boundary query algorithms can replace their fine search raster by exact constant-dimensional polynomial feasibility, using O_c(nJ²+J^O(1)) additional real operations, J=epsilon^-1 log(nK/delta), with the same query bound. This is separate from cost of matvecs.
* **Actual ordinary-grid finite-bit implementation.** For explicit sparse real/complex common fixed-grid dyadic data, M stored nonzeros, ordinary input and parameter word-width charge L, and supplied eigenbasis condition upper bound K, boundary support as above is computable with soft-O_c((M+n)L J0^C) actual bit work, J0=epsilon^-1 log(nK/(delta epsilon)), C finite. At fixed accuracy, polynomial K, inverse-polynomial failure probability and polylog ordinary data widths, this is near-input bit work. The discrete random seed, ordinary-grid exact power bank, rational predicates, and fixed-dimensional integer decision are explicitly priced. There is no separate per-entry huge compact-exponent claim, no finite-precision floating hardware evaluation, no correct-rounding, no general dense EVD or exact rank, and no new ordinary MM exponent.

Both outer-band tasks use *full-spectrum soundness*: every report lies near an actual label, and every requested label has a nearby report. Reports near labels just below the cutoff are permissible. They do not purport to return exact truncated-set Hausdorff support with no boundary tolerance. The bit bound assumes a supplied K upper bound and the stated ordinary grid; it does not follow from the exact-query lower.

## Proof map and exact replays

These eight parts form one dependency chain. The first, second, fifth, sixth, seventh and eighth contain the main results. The third is the elementary polar-filter/radius foundation subsequently sharpened by the fifth. The fourth closes the exact factor-two endpoint using shifted roots; the sixth extends it to diameter depth.

1. [Normal full support](normal-complete-support/README.md)
2. [Nonnormal one-sided lower and two-sided comparison](nonnormal-lower/README.md)
3. [Polar-filter foundation](polar-filter-foundation/README.md)
4. [Closed-threshold lower](closed-threshold-lower/README.md)
5. [Inverse-accuracy radial boundary](radial-inverse-accuracy/README.md)
6. [Translation-invariant convex hull boundary](convex-hull-boundary/README.md)
7. [Polynomial offline real-arithmetic compiler](polynomial-offline-arithmetic/README.md)
8. [Ordinary fixed-grid bit compiler](ordinary-grid-bit-compiler/README.md)

Primary comparators and exact model distinctions appear in each proof, including [Musco–Musco–Shah's polyanalytic normal spectral density](https://arxiv.org/abs/2605.31430), [Chen–Epperly–Mahoney–Meyer–Urschel's sharp angle filters for linear systems](https://math.mit.edu/~urschel/preprints/angle.pdf), [Basu–Pollack–Roy real-algebraic decision](https://link.springer.com/book/10.1007/3-540-33099-2), [Sobczyk's Hermitian eigensolver analysis](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2025.131), and [deterministic nearby nonsymmetric regularization](https://arxiv.org/abs/2611.28614). The new contribution is a support learning theorem, not a reconstruction of those algorithms. Exact rational/algebraic regression tests accompany each proof, and are not substitutes for the analytic and probabilistic arguments.

Run all exact regressions from this directory:

    bash replay_all.sh

Each Python verifier is standard-library-only and compares its literal stdout against the corresponding checked-in JSON. Source checkers and JSON fixtures are included without changes.
