module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Upper bound `R(⟨4, 2, 5⟩) ≤ 32` over every field with `2 ≠ 0`

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: the upper bound `R(⟨4,2,5⟩) ≤ 32` (`Upper4x2x5.rank_four_two_five_le_32`),
used in `PlusOneFamilySolution.lean` for `rank_four_two_five_eq_32`. Needed for the end theorem
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425-obergrenze/Upper4x2x5.lean`. Declarations that no end theorem
needs were removed in the clean-up round; sources, plans, tasks and stage names below refer to that
origin.

Task: `erkundung/n2n/auftrag-opus-lean-425-obergrenze.md`.

## Source of the algorithm

The algorithm is the rank-32 decomposition of `⟨2, 4, 5⟩` found by AlphaEvolve (Novikov et al.,
*AlphaEvolve: A coding agent for scientific and algorithmic discovery*, arXiv:2506.13131, 2025).
It is published in the notebook `mathematical_results.ipynb` of
`github.com/google-deepmind/alphaevolve_results` (commit
`4226acbf237ff9ad10ba7673a2af127a2d8a5971`), variable `decomposition_245`.
Copyright 2025 Google DeepMind Technologies Limited; software under Apache-2.0, other materials
under CC-BY-4.0 (license statement of the notebook and of the repository's `README.md`).
The same 32 triads, in the same order and with the same coefficients, form the file
`2x4x5_tensor.mpl.bz2` of the FMM catalogue of the University of Lille
(SHA-256 `f9cb044f9666ea5e9a27662e4d826bb931ab9eacfccaa4fc8665cc9fbd1707c3`); that file is not
copied into the repository (no licence stated).

The data file of this package is `scheme-2x4x5-r32.json` (SHA-256
`0cf6a9cb56216e221938bde7a1be8e52a8453339a0ccbfd902c22c9734f7d0fa`), an exact transcription of `decomposition_245`.
The coefficient tables `u`, `v`, `w` below were generated mechanically from it by
`generate.py lean scheme-2x4x5-r32.json` (same folder), one entry per product in the order of
the file.

## Conversion `⟨2, 4, 5⟩ → ⟨4, 2, 5⟩`

The source is written as a trilinear form `tr(X Y Z) = ∑ₜ ⟨Uₜ, X⟩ ⟨Vₜ, Y⟩ ⟨Wₜ, Z⟩` with
`X : 2 × 4`, `Y : 4 × 5`, `Z : 5 × 2`. Since `tr(X Y Z) = tr(Zᵀ Yᵀ Xᵀ) = tr(Xᵀ Zᵀ Yᵀ)`, the
substitution `X' = Xᵀ` (`4 × 2`), `Y' = Zᵀ` (`2 × 5`), `Z' = Yᵀ` (`5 × 4`) gives a decomposition
of `⟨4, 2, 5⟩` with the same 32 terms. As a bilinear algorithm for `C = A B`
(`A : 4 × 2`, `B : 2 × 5`):

* `u r i j = U_r[j][i]`, `v r p q = W_r[q][p]`, `w r s t = V_r[s][t]`, then
* each term is rescaled by powers of two so that all three factors are integral, with the
  same total factor `2³ = 8` for every term.

The coefficients of the source lie in `{0, ±1/2, ±1, ±2}`; after rescaling, the integer tables
have entries in `{0, ±1, ±2, ±4, ±8}`.

## Proof

1. `tensor_identity`: over `ℤ`, `∑ r, u r i j * v r p q * w r s t` is `8` if `i = s`, `j = p`,
   `q = t` and `0` otherwise, for all 1600 index tuples. Checked by the Lean kernel
   (`decide +kernel`; not `native_decide`, no axiom, no compiler).
2. `algorithm`: the coefficients are mapped into a field `K` with `(2 : K) ≠ 0` by the cast
   `ℤ → K`; the output coefficients are multiplied by `8⁻¹`. Correctness follows from the tensor
   identity by expanding both sides into sums over all `(i, j, p, q)`.
3. `rank_four_two_five_le_32`: `tensorRank_le` applied to `algorithm`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds

namespace Upper4x2x5

universe u

/-- Coefficients `u` of the 32 products: `a_r = ∑ u r i j * A i j` (`A` of size `4 × 2`). -/
def u : Fin 32 → Fin 4 → Fin 2 → ℤ :=
  ![
    ![![0, 0], ![1, -1], ![0, 0], ![-1, 1]],  -- product 1
    ![![1, 1], ![-1, -1], ![0, 0], ![0, 0]],  -- product 2
    ![![0, 0], ![0, 0], ![-1, 1], ![1, -1]],  -- product 3
    ![![1, 1], ![1, -1], ![0, 0], ![-2, 0]],  -- product 4
    ![![0, 0], ![0, 0], ![1, 0], ![1, 0]],  -- product 5
    ![![0, 0], ![1, -1], ![-1, 1], ![0, 0]],  -- product 6
    ![![1, -1], ![-1, 1], ![0, 0], ![0, 0]],  -- product 7
    ![![0, 0], ![0, -1], ![0, 1], ![0, 0]],  -- product 8
    ![![-1, -1], ![0, 0], ![0, 0], ![-1, -1]],  -- product 9
    ![![-1, 0], ![-1, 0], ![0, 0], ![0, 0]],  -- product 10
    ![![0, 0], ![0, 1], ![0, 1], ![0, 0]],  -- product 11
    ![![-1, 1], ![0, 0], ![1, -1], ![0, 0]],  -- product 12
    ![![0, 0], ![-1, 1], ![-1, 1], ![0, 0]],  -- product 13
    ![![0, 0], ![1, -1], ![0, -1], ![-1, 0]],  -- product 14
    ![![1, 0], ![0, 0], ![1, 0], ![0, 0]],  -- product 15
    ![![0, 0], ![1, 0], ![0, 0], ![1, 0]],  -- product 16
    ![![1, 0], ![0, 1], ![1, -1], ![0, 0]],  -- product 17
    ![![-2, 0], ![0, 0], ![-1, 1], ![-1, -1]],  -- product 18
    ![![-1, 0], ![0, -1], ![1, -1], ![0, 0]],  -- product 19
    ![![0, 0], ![-1, 1], ![0, 0], ![-1, 1]],  -- product 20
    ![![-1, 0], ![0, 0], ![0, 0], ![-1, 0]],  -- product 21
    ![![0, 0], ![0, 0], ![-1, -1], ![1, 1]],  -- product 22
    ![![1, 0], ![0, 0], ![-1, 0], ![0, 0]],  -- product 23
    ![![0, 0], ![1, -1], ![0, 1], ![1, 0]],  -- product 24
    ![![-1, -1], ![-1, 1], ![0, 0], ![-2, 0]],  -- product 25
    ![![1, -1], ![0, 0], ![1, -1], ![0, 0]],  -- product 26
    ![![-2, 0], ![0, 0], ![1, -1], ![1, 1]],  -- product 27
    ![![0, 1], ![0, 1], ![0, 0], ![0, 0]],  -- product 28
    ![![1, 1], ![0, 0], ![0, 0], ![-1, -1]],  -- product 29
    ![![0, 0], ![0, 0], ![0, -1], ![0, -1]],  -- product 30
    ![![1, 0], ![0, 0], ![0, 0], ![-1, 0]],  -- product 31
    ![![0, 0], ![1, 0], ![0, 0], ![-1, 0]]]  -- product 32

/-- Coefficients `v` of the 32 products: `b_r = ∑ v r p q * B p q` (`B` of size `2 × 5`). -/
def v : Fin 32 → Fin 2 → Fin 5 → ℤ :=
  ![
    ![![0, 0, 0, 0, 0], ![0, -2, 0, 0, -1]],  -- product 1
    ![![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]],  -- product 2
    ![![1, 0, 0, 1, 0], ![-1, 0, 0, -1, 0]],  -- product 3
    ![![1, 1, 0, 0, 0], ![-1, 1, 0, 0, 1]],  -- product 4
    ![![0, 1, 1, 0, 0], ![0, 0, 0, 0, 0]],  -- product 5
    ![![0, 0, -2, 0, -1], ![0, 0, 0, 0, 0]],  -- product 6
    ![![1, 1, 0, 0, 0], ![-1, -1, 0, 0, 0]],  -- product 7
    ![![0, 0, -2, 0, -1], ![0, 0, -2, 0, -1]],  -- product 8
    ![![0, 0, 0, 0, 0], ![-2, 0, 0, 0, -1]],  -- product 9
    ![![0, 0, -1, -1, 0], ![0, 0, 0, 0, 0]],  -- product 10
    ![![0, 0, -2, 0, 1], ![0, 0, -2, 0, 1]],  -- product 11
    ![![0, 0, 0, 0, 0], ![0, 0, 0, -2, -1]],  -- product 12
    ![![0, 0, -2, 0, 1], ![0, 0, 0, 0, 0]],  -- product 13
    ![![0, 0, 2, 0, -1], ![0, -2, 0, 0, -1]],  -- product 14
    ![![0, 0, 0, -2, 1], ![0, 0, 0, -2, 1]],  -- product 15
    ![![0, -2, 0, 0, 1], ![0, -2, 0, 0, 1]],  -- product 16
    ![![0, 0, -2, 0, -1], ![0, 0, 0, 2, -1]],  -- product 17
    ![![1, 0, 0, 1, 0], ![-1, 0, 0, 1, -1]],  -- product 18
    ![![0, 0, -2, 0, 1], ![0, 0, 0, 2, 1]],  -- product 19
    ![![0, 0, 0, 0, 0], ![0, 2, 0, 0, -1]],  -- product 20
    ![![2, 0, 0, 0, 1], ![-2, 0, 0, 0, -1]],  -- product 21
    ![![-1, 0, 0, -1, 0], ![-1, 0, 0, -1, 0]],  -- product 22
    ![![0, 0, 0, 2, 1], ![0, 0, 0, 2, 1]],  -- product 23
    ![![0, 0, 2, 0, 1], ![0, -2, 0, 0, 1]],  -- product 24
    ![![1, 1, 0, 0, 0], ![-1, 1, 0, 0, -1]],  -- product 25
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 2, -1]],  -- product 26
    ![![-1, 0, 0, -1, 0], ![1, 0, 0, -1, -1]],  -- product 27
    ![![0, 0, 0, 0, 0], ![0, 0, -1, -1, 0]],  -- product 28
    ![![0, 0, 0, 0, 0], ![-2, 0, 0, 0, 1]],  -- product 29
    ![![0, 0, 0, 0, 0], ![0, -1, -1, 0, 0]],  -- product 30
    ![![2, 0, 0, 0, -1], ![-2, 0, 0, 0, 1]],  -- product 31
    ![![0, 2, 0, 0, 1], ![0, 2, 0, 0, 1]]]  -- product 32

/-- Coefficients `w` of the 32 products: `C s t += w r s t * a_r * b_r / 8` (not transposed). -/
def w : Fin 32 → Fin 4 → Fin 5 → ℤ :=
  ![
    ![![1, 1, 1, -1, 0], ![1, 1, -1, 1, 0], ![0, 0, 0, 0, -2], ![0, -2, 2, 0, -2]],  -- product 1
    ![![0, 0, 0, 0, 0], ![-4, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],  -- product 2
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 4, 0]],  -- product 3
    ![![0, 2, 0, 0, 2], ![2, 0, 0, 0, -2], ![-1, 1, -1, 1, 0], ![-1, -1, 1, 1, 0]],  -- product 4
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 8, 0, 0, 0], ![0, 0, 0, 0, 0]],  -- product 5
    ![![-1, 1, -1, 1, -2], ![-1, 1, -1, 1, -2], ![1, -1, 1, -1, 2], ![1, -1, 1, -1, 2]],  -- product 6
    ![![0, 4, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],  -- product 7
    ![![0, 0, -2, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, -2, 0, 0], ![0, 0, 2, 0, 0]],  -- product 8
    ![![2, 0, 0, 0, 0], ![2, 0, 0, 0, 0], ![2, 0, 0, 0, 0], ![2, 0, 0, 0, 0]],  -- product 9
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 8, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],  -- product 10
    ![![0, 0, 2, 0, 0], ![0, 0, -2, 0, 0], ![0, 0, -2, 0, 0], ![0, 0, 2, 0, 0]],  -- product 11
    ![![0, 0, 2, -2, -2], ![0, 0, 0, 0, -2], ![1, 1, -1, 1, 0], ![1, -1, 1, 1, 0]],  -- product 12
    ![![1, -1, 1, -1, -2], ![1, -1, 1, -1, -2], ![1, -1, 1, -1, -2], ![1, -1, 1, -1, -2]],  -- product 13
    ![![-1, 1, -1, 1, 0], ![-1, 1, 1, -1, 0], ![0, 2, 0, 0, 2], ![0, 0, -2, 0, 2]],  -- product 14
    ![![1, -1, -1, -1, 0], ![1, -1, 1, 1, 0], ![2, 0, 0, -2, 2], ![0, 0, 0, 0, -2]],  -- product 15
    ![![0, 0, 0, 0, -2], ![2, -2, 0, 0, 2], ![1, 1, 1, -1, 0], ![1, -1, -1, -1, 0]],  -- product 16
    ![![0, 0, -2, 0, -2], ![0, 0, 0, 2, -2], ![1, 1, -1, -1, 0], ![1, -1, 1, -1, 0]],  -- product 17
    ![![-1, 1, 1, -1, 0], ![-1, 1, -1, 1, 0], ![-2, 0, 0, 0, -2], ![0, 0, 0, -2, 2]],  -- product 18
    ![![0, 0, 2, 0, -2], ![0, 0, 0, -2, -2], ![1, 1, -1, -1, 0], ![1, -1, 1, -1, 0]],  -- product 19
    ![![1, 1, 1, -1, 0], ![1, 1, -1, 1, 0], ![0, 0, 0, 0, -2], ![0, 2, -2, 0, -2]],  -- product 20
    ![![-1, 1, -1, 1, -2], ![1, -1, 1, -1, 2], ![1, -1, 1, -1, 2], ![-1, 1, -1, 1, -2]],  -- product 21
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![4, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],  -- product 22
    ![![-1, 1, 1, 1, 0], ![-1, 1, -1, -1, 0], ![2, 0, 0, -2, -2], ![0, 0, 0, 0, 2]],  -- product 23
    ![![-1, 1, -1, 1, 0], ![-1, 1, 1, -1, 0], ![0, -2, 0, 0, 2], ![0, 0, 2, 0, 2]],  -- product 24
    ![![0, -2, 0, 0, 2], ![-2, 0, 0, 0, -2], ![-1, 1, -1, 1, 0], ![-1, -1, 1, 1, 0]],  -- product 25
    ![![0, 0, 2, -2, 2], ![0, 0, 0, 0, 2], ![-1, -1, 1, -1, 0], ![-1, 1, -1, -1, 0]],  -- product 26
    ![![1, -1, -1, 1, 0], ![1, -1, 1, -1, 0], ![-2, 0, 0, 0, 2], ![0, 0, 0, -2, -2]],  -- product 27
    ![![0, 0, -8, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],  -- product 28
    ![![-2, 0, 0, 0, 0], ![-2, 0, 0, 0, 0], ![2, 0, 0, 0, 0], ![2, 0, 0, 0, 0]],  -- product 29
    ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 8, 0, 0]],  -- product 30
    ![![1, -1, 1, -1, -2], ![-1, 1, -1, 1, 2], ![1, -1, 1, -1, -2], ![-1, 1, -1, 1, 2]],  -- product 31
    ![![0, 0, 0, 0, -2], ![-2, 2, 0, 0, 2], ![1, 1, 1, -1, 0], ![1, -1, -1, -1, 0]]]  -- product 32

/-- The tensor identity of the algorithm over `ℤ`: the 32 products together give exactly `8`
times the matrix multiplication tensor of `⟨4, 2, 5⟩`. Checked by the kernel. -/
theorem tensor_identity :
    ∀ (i : Fin 4) (j p : Fin 2) (q : Fin 5) (s : Fin 4) (t : Fin 5),
      ∑ r : Fin 32, u r i j * v r p q * w r s t = if i = s ∧ j = p ∧ q = t then 8 else 0 := by
  decide +kernel

variable {K : Type u} [Field K]

/-- The linear form `A ↦ ∑ i j, M i j * A i j` with integer coefficients `M`. -/
def intForm {a b : ℕ} (M : Fin a → Fin b → ℤ) : Matrix (Fin a) (Fin b) K →ₗ[K] K where
  toFun A := ∑ i, ∑ j, (M i j : K) * A i j
  map_add' A B := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem intForm_apply {a b : ℕ} (M : Fin a → Fin b → ℤ) (A : Matrix (Fin a) (Fin b) K) :
    intForm M A = ∑ i, ∑ j, (M i j : K) * A i j := rfl

/-- The AlphaEvolve algorithm for `⟨4, 2, 5⟩` with 32 products, valid over every field in
which `2 ≠ 0`. -/
def algorithm (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) : BilinearAlgorithm K 4 2 5 32 where
  alpha r := intForm (u r)
  beta r := intForm (v r)
  coeff r := Matrix.of fun s t => (8 : K)⁻¹ * (w r s t : K)
  correct A B := by
    have h8 : (8 : K) ≠ 0 := by
      have : (8 : K) = 2 ^ 3 := by norm_num
      rw [this]
      exact pow_ne_zero 3 h2
    ext s t
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, intForm_apply,
      Matrix.of_apply]
    -- Right-hand side as a sum over `(i, j, p, q)` with the integer coefficient of the tensor.
    have hR : (∑ r : Fin 32, (∑ i, ∑ j, (u r i j : K) * A i j) *
          (∑ p, ∑ q, (v r p q : K) * B p q) * ((8 : K)⁻¹ * (w r s t : K))) =
        (8 : K)⁻¹ * ∑ p, ∑ q, ∑ i, ∑ j,
          A i j * B p q * ((∑ r : Fin 32, u r i j * v r p q * w r s t : ℤ) : K) := by
      simp only [Finset.sum_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
      -- Move the sum over the products `r` innermost.
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hR]
    simp only [tensor_identity]
    simp only [Matrix.mul_apply, apply_ite (Int.cast : ℤ → K), Int.cast_ofNat, Int.cast_zero,
      mul_ite, mul_zero, ite_and]
    simp [Finset.sum_ite_eq']
    rw [eq_inv_mul_iff_mul_eq₀ h8]
    ring

/-- **Upper bound for `⟨4, 2, 5⟩`.** For every field `K` with `(2 : K) ≠ 0` there is a bilinear
algorithm with 32 products for the product of a `4 × 2` and a `2 × 5` matrix:
`R_K(⟨4, 2, 5⟩) ≤ 32`. -/
theorem rank_four_two_five_le_32 (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    tensorRank K 4 2 5 ≤ 32 :=
  tensorRank_le (algorithm K h2)

end Upper4x2x5

end YangBounds

#print axioms YangBounds.Upper4x2x5.tensor_identity
#print axioms YangBounds.Upper4x2x5.rank_four_two_five_le_32
