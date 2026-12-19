# Exact Overcomplete Tensor Reconstruction from Three and Four Slices

This self-contained archive verifies four exact algebraic tensor-decomposition and identifiability packages:
1. Three-slice square reconstruction (`ultra-six-three-slice/`): generic uniqueness and deterministic polynomial-time exact reconstruction for 3 x n x n up to r < 5n/4 (and endpoint r = 5n/4 for n = 4k >= 8), resolving the three-slice open problem stated in Koiran (SODA 2025).
2. Two-sided Koszul rank-drop peeling (`ultra-six-koszul-peeling/`): generic uniqueness and deterministic polynomial-time reconstruction for square 3 x (4k-1) x (4k-1) at r = 5k-1 (above 5n/4) for all k >= 4.
3. Rectangular three-slice reconstruction (`ultra-six-rectangular-reconstruction/`): generic identifiability and deterministic polynomial-time reconstruction for 3 x m x n reaching r = 3n/2 (2r <= 3n, 4r <= 5m-2), positive-characteristic extension, and an explicit border-rank >= 18 certificate beyond Koszul 17 for 3 x 14 x 12.
4. Four-slice commutator-pencil reconstruction (`ultra-six-transverse-extensions/`): generic uniqueness and deterministic polynomial-time reconstruction for 4 x n x n up to r = floor((3n-1)/2) and endpoint r = 3n/2, extending the 4n/3 four-slice bound of Koiran (2024).

## Requirements
- Python 3.10+ (standard library only, no third-party packages, no network access)
- A C++17 compiler (`c++`) for the finite-field projective plane scanner `projective.cpp`

## Verify from an empty directory
```sh
bash verify_all.sh
```
