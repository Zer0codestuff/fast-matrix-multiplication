# Deterministic Hermitian diagonalization with logarithmic precision

Given a complex Hermitian matrix with compact dyadic input components, this deterministic algorithm returns an approximately orthonormal full basis Q and a compact real diagonal Lambda with
```
||Q*Q - I|| <= epsilon,
||A - Q Lambda Q*|| <= epsilon ||A||.
```

Actual bit work is n^(a+o(1)) times polynomial logarithmic factors and compact input encoding costs, for any admitted short-integer matrix multiplication bit exponent a, with arbitrary fixed exponent slack. All normalized working grid words need only O(log(n/epsilon)) bits. There is no condition-number or eigenvalue-gap dependence in this normwise backward guarantee. It also computes true forward cluster subspace frames, deterministic orthogonal and bounded-oblique projector range bases, a normwise backward-stable SVD in combined dimension m+n, and a simultaneous normal-matrix diagonalization.

Two elements remove the known deterministic spectral divide-and-conquer obstacles: buffered polynomial-sign trace counts find empty spectral intervals without an eigenvalue oracle; complementary coordinate-half projector recursion supplies a well-conditioned range basis without randomized URV or pivot search. A local-reference reset yields logarithmic bit precision.

**Comparison.** Sobczyk, ICALP 2025, gives deterministic full Hermitian diagonalization in the Real RAM and finite-bit algorithms for eigenvalues only. Shah, SODA 2025, gives randomized near-MM full Hermitian diagonalization with linear logarithmic precision and sharper constants. The present result supplies deterministic, actual finite-bit full factorization at the multiplication exponent with that order of precision, without claiming improved precision constants. Colbrook's late-November 2026 general Schur algorithm is randomized and cubic; his deterministic general nonsymmetric regularisation is in the cubic unit-cost exact field model. No general nonnormal solver or diagonal Minami perturbation is claimed.

- [Algorithm and proof](PROOF.md)
- [Logarithmic precision and true forward cluster proof](LINEAR-PRECISION.md)
- [Primary comparisons and finite-verifier notes](PRIOR-AND-PRECISION.md) and [additional precision guard](LINEAR-NOTE.md)

The exact fixed-grid synthetic controls reproduce with `bash replay.sh`. Both code/JSON pairs are byte-identical to their independently audited sources. Neither these fixtures nor the theorem establish hardware performance, a new ordinary multiplication exponent, or individual high-relative tiny eigenvectors for arbitrary matrices.
