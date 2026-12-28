# Exponential extension complexity of binary matroids

Lean 4 formalization of [the proof at 786c2dea](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/786c2dead07f5beaeebc656e09d8cf184255e43f/results/binary-matroid-exponential-extension-complexity/README.md).
The entry point is [`BinaryMatroid.binary_matroid_exponential`](BinaryMatroid.lean).

Fix `1 ≤ α₀ < 2`. One family of binary matrices has exactly `n` labelled columns at each size. For every sufficiently large `n`, both LP and real SDP lifts of the base and independence polytopes have size at least `exp (κ*n)` for a fixed positive `κ`. The bound is uniform for zero-one maximization with `1 ≤ α ≤ α₀`. For each fixed `β ≥ 1` the same family gives a positive exponent for minimum-cost bases with costs in `{0,1}` and in `{1,1+T}`, with a fixed positive integer `T`.

## Proof boundary

The main theorem takes two propositions as arguments.

* [`GarciaStichtenoth`](BinaryMatroid/Parameters.lean) supplies a [`OnePointCurveData`](BinaryMatroid/Curve.lean) witness at each level over the square Galois field, with the specified length and genus bound. The interface includes the affine ring of functions regular away from infinity, pole orders, evaluation at the places, degree injectivity, and Riemann-Roch dimensions for the ordinary and vanishing spaces. See [Shum et al.](https://doi.org/10.1109/18.945244) and [the tower parameters in Lemma 3.3](https://arxiv.org/html/2612.17397v1#S3.SS1).
* [`PelleritiPokuttaThm31`](BinaryMatroid/LowerBound.lean) supplies absolute positive constants in `RankEstimate`, the bounded-independence inequality of [Pelleriti and Pokutta, Theorem 3.1](https://arxiv.org/html/2612.35578v1#S3.Thmtheorem1). The cube uses zero-one bits. The degree space is the span of squarefree products of affine literals. `finite_ranks` checks that the two ranks are finite on nonnegative finite matrices.

The tower construction, Riemann-Roch theorem and analytic estimate remain external. The matrix construction uses classical basis choices. The theorem proves existence and the quantitative bounds. It gives no running-time certificate or executable generator.

## Declaration map

All names below are in `BinaryMatroid`. The mathematical steps between the two inputs and the conclusion are proved in Lean.

| Module | Key declarations |
| --- | --- |
| [Compiler](BinaryMatroid/Compiler.lean) | `Defect.H_kills`, `Defect.H_bijective`, `Defect.bank_independent`, `Defect.elimination`, `Defect.contracted_rank`, `Defect.center_rank`, `Defect.shift_basis` |
| [Binary](BinaryMatroid/Binary.lean) | `group_span`, `group_rank`, `attain`, `pick_inter`, `Defect.binary_center`, `Defect.binary_basis` |
| [Uniform](BinaryMatroid/Uniform.lean) | `Uniform.count`, `code_uniform`, `KWise.bits` |
| [Curve](BinaryMatroid/Curve.lean) | `OnePointCurveData.divisor_kernel`, `.surjective`, `.jump`, `.no_overlap`, `.compile` |
| [Noise](BinaryMatroid/Noise.lean) | `degree_bound`, `polynomial_eval`, `noise_term`, `correlation`, `mismatch_bound`, `noisy_column`, `noisy_average` |
| [Slack](BinaryMatroid/Slack.lean) | `Defect.attain_both`, `Defect.distance`, `Defect.exact_slack`, `Defect.optimal`, `Defect.normalized`, `margins` |
| [Physical](BinaryMatroid/Physical.lean) | `Defect.physical_rank`, `Defect.complete_groups`, `Defect.no_loops_selected`, `Defect.pad_columns`, `cost_sum` |
| [Farkas](BinaryMatroid/Farkas.lean), [SDPFarkas](BinaryMatroid/SDPFarkas.lean), [Factorization](BinaryMatroid/Factorization.lean) | `Lifts.Proof.affine_farkas_on`, `Lifts.Proof.sdp_farkas`, `Lifts.Proof.formulation_complexity`, `Lifts.Proof.sdp_formulation_complexity` |
| [Formulations](BinaryMatroid/Formulations.lean) | `lp_factorization`, `sdp_factorization`, `selected_rank`, `extension_formulates` |
| [LowerBound](BinaryMatroid/LowerBound.lean) | `Defect.slack_range`, `Defect.rank_lower`, `Defect.finite_bound` |
| [Parameters](BinaryMatroid/Parameters.lean) | `parameters`, `select_field`, `tower_large`, `tower_bracket` |
| [Family](BinaryMatroid/Family.lean) | `certify`, `family_certificate` |
| [Example](BinaryMatroid/Example.lean) | `RS4.witness`, `RS4.matrix_ranks` prove the first verifier case over the four-element field without either external input. The matrix has 8 rows, 32 columns and rank 8. The center and translated submatrices have ranks 4 and 8. |

The factorization proof includes facial reduction for SDP lifts without strict feasibility. Its unshifted rank bound is formulation size **plus one**, since the row constant needs one extra factor. The three source modules for this step adapt Sebastian Pokutta's [Extended formulations: the core](https://lemmata.iol.berlin/abs/2612.00001), [revision 7e503383](https://github.com/ZIB-IOL/lemmata/tree/7e5033830f75d47bf0e11f14c9deb9ecd3b2b32c/lean/Lemmata/ExtendedFormulations), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The port combines modules, trims unused results, changes the namespace and adjusts imports.

## Reproduce

Run from this directory with elan on PATH. The toolchain is Lean `v4.38.0-rc2` and the manifest pins mathlib `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
lake build
lake env lean Audit.lean
```

For a smaller download, replace the cache command with `lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' BinaryMatroid/*.lean | sort -u)`. The audit traverses dependencies of project declarations, rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, and prints individual reports for every named theorem.
