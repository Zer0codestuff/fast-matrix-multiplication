# A universal upper bound for normal spectral matching (SP-07)

For complex normal matrices of any finite order, Lean proves that their
eigenvalues, counted with multiplicity, admit a permutation satisfying

```math
|\beta_{\sigma(i)} - \alpha_i| \le \frac{148999}{100000}\,\|A-B\|_2
\qquad\text{for every }i.
```

This gives the dimension-independent upper bound in
[Theorem 4](../../results/normal-spectral-matching-below-one-point-four-nine/PROOF.md).
[SP-07](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/eigenvalues-and-inverse-problems/SP-07)
asks for the sharp constant. Sharpness, lower bounds, numerical-radius bounds
and parity-lattice results are outside this formalization.

## What to check

The declarations in [Sp07.lean](Sp07.lean) are in namespace `Sp07`.

- `theorem4_normal_matching_opNorm` assumes only normality of the two complex
  matrices. It produces unitary diagonalizations and a permutation of the
  diagonal indices. The norm is the operator norm on Euclidean space.
- `theorem4_normal_matching_opNorm_of_diag` accepts arbitrary unitary
  diagonalizations, so the bound holds for any ordering of the lists.
- `theorem4_normal_matching_J` replaces the norm by any nonnegative $J$
  satisfying $\|Ex\|^2+\|E^*x\|^2\le 2J^2\|x\|^2$ for every vector,
  with $E=A-B$. The public statements give non-strict inequalities.
- `sigma_min_filtered_unitary` proves a lower bound of $10^{-5}$ on the
  norm of every filtered unit vector at the normalized threshold.
  A missing matching would give a kernel vector.

[Certificate.lean](Sp07/Certificate.lean) combines the analytic estimates
with a tridiagonal certificate over 43,200 intervals. Each of the
[64 chunks](Sp07/CertChunks) splits its 675 rows into checks proved by
`rfl`. Lean joins these proofs and checks the boundary states.

## Reproduce

Run from this directory with elan. [lean-toolchain](lean-toolchain) pins
Lean 4.38.0-rc2 and [lake-manifest.json](lake-manifest.json) pins Mathlib
at `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04` and its dependencies.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The build uses the committed chunks. To regenerate them from the integer
data in the [Python verifier](../../results/normal-spectral-matching-below-one-point-four-nine/verify.py)
and check for changes, run

```sh
bash ../../results/normal-spectral-matching-below-one-point-four-nine/replay.sh
python3 -IB gen_cert.py
git diff --exit-code -- Sp07/CertChunks
```

## Verification record, 27 December 2026

A clean local build of the project reused the pinned Mathlib dependency
cache. The Python replay matched the stored report byte for byte, and
regeneration reproduced all 64 chunks and their aggregator.
[Audit.lean](Audit.lean) printed the following transitive dependencies.

```text
Build completed successfully (7797 jobs).
'Sp07.theorem4_normal_matching_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sp07.theorem4_normal_matching_opNorm_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sp07.theorem4_normal_matching_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sp07.sigma_min_filtered_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[axiom-audit v0.1.2](https://github.com/leanprover-community/axiom-audit/tree/46024e005996495c65ef609368e11ab39c4222e3)
checked all 3,842 declarations under `Sp07` against the same three axioms.
The [workflow](../../.github/workflows/lean.yml) repeats the replay,
regeneration, build and axiom checks when the project or result changes.
