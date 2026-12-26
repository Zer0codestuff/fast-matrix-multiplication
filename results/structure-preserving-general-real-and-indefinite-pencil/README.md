# Structured indefinite Hermitian and general real spectral decompositions at matrix-multiplication bit complexity

December 26, 2026.

**Theorem.** For arbitrary complex Hermitian or real symmetric pairs H,G (including arbitrary indefinite, singular or defective input), compute actual short dyadic invertible V and a real symmetric canonical block pair A#,B# for the same nearby matrices:

  ||H−V^{-*}A#V^-1||, ||G−V^{-*}B#V^-1|| <= epsilon.

Every block is either real scalar (d c,d), d nonzero, or a matched real two-by-two block

  A#=d [[c,s],[s,−c]], B#=diag(d,−d), d>0, s>0.

The nearby labels c,c±i s are literally finite, simple and polynomially separated, and the eigenbasis is polynomially conditioned. For real input the actual output frame is real. Unlike an arbitrary two-sided pencil equivalence, the same actual congruence yields both nearby Hermitian matrices. This is a structure-preserving **backward** theorem, not original eigenvalue/rank/Jordan classification.

[Proof](PROOF.md). Actual randomized bit work n^{a+o(1)} polylog(n/(epsilon p)) and O(log(n/(epsilon p))) working bits per real scalar for failure p. An exact residual-certified Las Vegas variant gives the same expected rate at constant confidence. A new structured GOE/GUE pair argument conditions the real-axis singular eigenvectors by joint spectral averaging and conditional slope, and bounds nonreal root conditioning via scalar planar Schur-complement density and a resolvent-area limiting argument. No pairwise gap assumption is required; close reference roots are grouped by conjugation-closed components. Buffered projectors and paired SVD/Takagi produce one actual real or complex congruence frame and separated nearby labels.

[Structural consequences](EXTENSIONS.md).

- Exactly fixed nonsingular Hermitian metric G with supplied lower singular bound b: use a specified convergent near-identity half-power descriptor to preserve the **original metric exactly**. Evaluation to requested accuracy takes matrix-multiplication bit work polynomial in log(1/b) and log(1/epsilon); the exact fixed-metric frame is represented analytically, not printed as an exact expanded algebraic matrix. This includes arbitrary J-selfadjoint matrices for a prescribed signature J without conditioning charge for the metric.
- Complex star-palindromic (and anti-palindromic/even) pencils: the same nearby structured pair gives exact reciprocal-conjugation/unit-circle symmetry by short homogeneous Cayley labels. No claim for arbitrary real palindromic input staying real.
- Arbitrary **general real matrices and real pencils**: real block-diagonal similarity, real Schur and real QZ with actual real dyadic outputs at the same bit rate and logarithmic precision, using directly credited real Ginibre smoothed analysis, the public complex solver, pair-preserving realification and exact block masking.

### Prior and model

Classical canonical Hermitian forms, [Mehl's indefinite Jacobi method](https://doi.org/10.1137/S089547980240947X), [Benner–Nakatsukasa–Penke pseudosymmetric divide-and-conquer](https://doi.org/10.1137/22M1484985), [Demmel–Dumitriu–Schneider definite-pencil shattering](https://arxiv.org/abs/2505.21917v2), and the [real Ginibre perturbation theorem](https://arxiv.org/abs/2005.08930) are explicitly credited. The new result is worst-case arbitrary-input structure-preserving actual finite-bit complexity; it neither claims new algebraic canonical forms nor solves original singular-pencil extraction. It relies on the earlier published [general logarithmic-precision complex decomposition](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/ed74d21b305ca05a61a5279309a96c5f257dc09e) and [Hermitian solver](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/763fb37734261ad0e9dc17b56b9110c869ee5ed9).

Use ordinary explicit short fixed-grid inputs, charging any longer input read/round width separately (for the exact fixed-metric extension the metric to be preserved remains exact). Using published [SODA 2025 MM](https://arxiv.org/abs/2404.16349) gives a=2.371339 plus slack. The a=2.25 plus slack specialization depends on the named recent [OpenAI November 2026](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026) and [Navot all-rings](https://github.com/selanavot/omega_le_nine_quarters_all_rings) arithmetic inputs. No ordinary exponent improvement, arbitrary compact-exponent input theorem, expanded exact inverse or hardware speed claim.

### Reproduce

Run `bash replay.sh` and `PYTHONDONTWRITEBYTECODE=1 bash replay_extensions.sh` with Python 3 (standard library). The two exact regression streams independently check 1,630,597 and 675,964 exact complex scalar products, including conditional Gaussian covariance algebra, 72 literal complex/symmetric scalar Schur probes, 224 generalized residue rows, 7,168 exact oblique cluster-projector cells, 28 actual paired reconstructions (14 real), 56 physical inverse certificates, 540 fixed-metric exact root-congruence cells, 240 homogeneous palindromic labels and 42 real QZ examples. The fixtures are finite algebraic controls using rational witnesses and actual rounded factors, not empirical proofs of the Gaussian probabilities or end-to-end software runtime benchmarks. All proof scopes and exact streams independently checked.
