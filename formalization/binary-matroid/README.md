# Exponential extension complexity of binary matroids

Lean 4 formalization based on [the proof at 786c2dea](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/786c2dead07f5beaeebc656e09d8cf184255e43f/results/binary-matroid-exponential-extension-complexity/README.md).
The entry point is [`BinaryMatroid.binary_matroid_exponential`](BinaryMatroid.lean).

Fix `1 ≤ α₀ < 2`. One family of binary matrices has exactly `n` labelled columns at each size. For every sufficiently large `n`, both LP and real SDP lifts of the base and independence polytopes have size at least `exp (κ*n)` for a fixed positive `κ`. The bound is uniform for zero-one maximization with `1 ≤ α ≤ α₀`. For each fixed `β ≥ 1` the same family gives a positive exponent for minimum-cost bases with costs in `{0,1}` and in `{1,1+T}`, with a fixed positive integer `T`.

## Proof route

The theorem uses the original LP and SDP formulation models. The analytic input is proved in [Analytic](BinaryMatroid/Analytic.lean) by transporting the bounded-independence theorem from Walsh coordinates. The algebraic input is proved in [Tower](BinaryMatroid/Tower.lean) via [Goppa codes](BinaryMatroid/Goppa.lean) and [the Schur square construction](BinaryMatroid/SquareCode.lean). Neither route requires an external mathematical proposition as an argument to the main theorem. See [REPORT.md](REPORT.md) for the exact statements and [SOURCES.md](SOURCES.md) for attribution and revisions.

The formal construction is existential and uses classical basis choices. No executable generator or running-time guarantee is claimed.

## Declaration map

All names below are in `BinaryMatroid`. The original one-point curve interface remains available for comparison. The main proof takes the Schur-square route.

| Module | Key declarations |
| --- | --- |
| [Walsh](BinaryMatroid/Walsh.lean), [Analytic](BinaryMatroid/Analytic.lean) | `Walsh.uniform`, `Walsh.degree`, `Walsh.noise_eq`, `pelleritiPokutta` |
| [SquareCode](BinaryMatroid/SquareCode.lean), [Supply](BinaryMatroid/Supply.lean) | `SquareCode.dual_surjective`, `SquareCode.shift`, `SquareCode.compile`, `certificate_of_squares` |
| [Goppa](BinaryMatroid/Goppa.lean), [Tower](BinaryMatroid/Tower.lean) | `Goppa.product`, `Goppa.square_distance`, `Goppa.level`, `tower_codes`, `schur_supply` |
| [Obstruction](BinaryMatroid/Obstruction.lean) | `SquareCode.mix_dimension`, `SquareCode.mix_far`, `SquareCode.mix_dual_far`, `SquareCode.mix_bad` |
| [ReedSolomon](BinaryMatroid/ReedSolomon.lean), [Growing](BinaryMatroid/Growing.lean), [Rate](BinaryMatroid/Rate.lean) | Independent growing-field variant with a smaller exponent |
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

Use the supplied manifest with Lean `v4.38.0-rc2`. Mathlib is pinned to `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. From this directory run the following commands. The first cache download is unnecessary on a prepared checkout.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
LEAN_NUM_THREADS=5 lake build
lake env lean Audit.lean
```

The audit traverses project declarations and their dependencies, including the vendored Lean modules. It rejects every axiom outside `propext`, `Classical.choice`, and `Quot.sound`. It also prints the types of the headline theorems so the hypotheses can be inspected separately.
