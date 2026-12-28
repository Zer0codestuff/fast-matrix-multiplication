# Optimal commutator power for simultaneous joint diagonalization

28 December 2026. **Main result.** For arbitrary finite families of self-adjoint contractions X_i of the same order n over R or C, set

    Delta² = (1/n) sum_(i<j) ||[X_i,X_j]||_F².

There is an actual commuting self-adjoint contraction family Y_i, in the SAME dimension and field, with normalized squared RMS error

    (1/(nm)) sum_i ||X_i-Y_i||_F² <= C Delta log(2+1/Delta),

with an absolute constant independent of n and m, and a polynomial scalar arithmetic algorithm. This determines the optimal **supremal exponent 1/2** in normalized Frobenius distance: the endpoint without an accuracy logarithm is NOT asserted. For two inputs the algorithm is deterministic; for arbitrary m it is Las Vegas, using the actual verified loss with expected work O(m n³ log(2n) log(2nm/Delta) + m² n³). The conceptual sequential commuting dilation is exponentially large, but the algorithm does not form it: the channel matrices and actual conditional Parseval frame sampling suffice.

**Arbitrary complex contractions, even nonnormal.** For a family A_i define E_i=A_i A_i*−A_i* A_i and replace Delta² by

    (sum_(i<j) ||[A_i,A_j]||_F² + (1/4)||sum_i E_i||_F²)/n.

The identical RMS bound gives commuting normal contractions N_i, again in the same dimension. Only the SUM of the self-commutators is required. For individually normal inputs the summed defect is zero; for individually unitary inputs the output can be unitary with at most twice the squared-loss bound. The sharp supremal power also holds for unitary pairs. No real nonsymmetric normal-output claim, no operator-norm approximation, no finite-bit or hardware claim.

**Proofs and reproduction.**

- [pair/README.md](pair/README.md): smooth hat isometry, deterministic physical Parseval-frame rounding via a harmonic decreasing potential, actual cubic/log Jacobi and candidate arrays, sharp power by homogeneity.
- [family/README.md](family/README.md): sequential smooth measurement dilation for all m, actual implicit channel/conditional sampling implementation, dimension-free logarithm and checked Las Vegas cost.
- [complex/README.md](complex/README.md): exact aggregate self-commutator reduction, normal and unitary families, sharp unitary power. The real/imag-part transform is applied to the actual complex Hermitian matrices.

Run `PYTHON=python3 bash replay_all.sh` with Python and SymPy installed (or set PYTHON to an interpreter containing SymPy). The three independently frozen checkers reproduce literal rational/complex identities and output bytes. These finite checks support the proofs; they do not benchmark native runtime.

**Prior and scope.** The direct Aug31 2026 primary [Bansil–Kachkovskiy 2608.31000v1](https://arxiv.org/pdf/2608.31000v1), Theorems 1.1–1.3 and Corollary 1.4, gives 1/3 for the constrained two-matrix problem (requiring X' commute with original X), and exponent 1/3^(m−1) in the family bound. That constrained sharp lower is not contradicted. [Kachkovskiy–Safarov 1403.2021v2](https://arxiv.org/pdf/1403.2021v2) proves power 1/2 in operator norm for two and supplies smooth normal extension precedent. [Glebsky 1002.3082](https://arxiv.org/abs/1002.3082) gives earlier normalized-HS quantitative approximation for finite families. [Dor–On–Hall–Kachkovskiy 2510.03674v3](https://arxiv.org/abs/2510.03674v3) treats unitary operator-norm approximation under a winding obstruction, not the normalized Frobenius model. [Chavan–Reza–Sequeira 2609.19287v1](https://arxiv.org/abs/2609.19287v1) proves the exact commuting sum-hyponormal zero-defect case; that exact normality is not new. Further direct comparators in each proof. The new contributions are the same-dimension Parseval rounding, full arbitrary-family compiler without exponential storage, and quantitative aggregate-defect reduction. No claim to solve the stricter constrained or operator-norm family problem. Direct primary and repository searches through December 28 found no equal-scope power theorem; this is a bounded novelty check, not an exhaustive priority guarantee.
