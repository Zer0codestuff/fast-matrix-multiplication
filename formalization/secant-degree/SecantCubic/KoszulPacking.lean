import SecantCubic.SymmetricKoszul
import SecantCubic.LinearMinor

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter
open scoped Kronecker

section CubicKoszulConstruction

open SecantThreshold.Koszul


/-- Embed two disjoint label sets into one coordinate range. -/
theorem coordinate_partition {I Y : Type} [Fintype I] [Fintype Y] {d : ℕ}
    (h : Fintype.card I + Fintype.card Y ≤ d) :
    ∃ (r : I → Fin d) (p : Y → Fin d), Function.Injective r ∧ Function.Injective p ∧
      ∀ i j, r i ≠ p j := by
  let e := Fintype.equivFin (I ⊕ Y)
  let emb := (Fin.castLEEmb (show Fintype.card (I ⊕ Y) ≤ d by rwa [Fintype.card_sum]))
  let f := emb ∘ e
  have hi : Function.Injective f := emb.injective.comp e.injective
  exact ⟨f ∘ Sum.inl, f ∘ Sum.inr, hi.comp Sum.inl_injective,
    hi.comp Sum.inr_injective, fun _ _ he => Sum.inl_ne_inr (hi he)⟩

theorem rank_kron_id_ge {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℂ) (b : ℕ) :
    M.rank * b ≤ (M ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)).rank := by
  obtain ⟨r, c, hd⟩ := SecantThreshold.rank_minor M
  let R : Fin M.rank × Fin b → I × Fin b := Prod.map r id
  let C₁ : Fin M.rank × Fin b → J × Fin b := Prod.map c id
  let W := M ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)
  have he : W.submatrix R C₁ = M.submatrix r c ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ) := by
    ext x y
    rfl
  have hn : (W.submatrix R C₁).det ≠ 0 := by
    rw [he, det_kronecker, det_one, one_pow, mul_one]
    exact pow_ne_zero _ hd
  have h := rank_of_det_ne_zero hn
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [← h]
  exact rank_submatrix_le_of_finite_width W _ _

abbrev KoszulLabels (a : ℕ) := Blade (2 * a + 1) a ⊕ Blade (2 * a + 1) (a + 1)

theorem koszulLabels_card (a : ℕ) :
    Fintype.card (KoszulLabels a) = 2 * (2 * a + 1).choose a := by
  have he : (2 * a + 1).choose (a + 1) = (2 * a + 1).choose a := by
    rw [show a + 1 = (2 * a + 1) - a by omega]
    exact Nat.choose_symm (by omega)
  simp only [KoszulLabels, Fintype.card_sum, blade_card, he]
  ring

/-- Number of complete repeated blocks for a rank ratio strictly below M/R. -/
theorem koszul_packing {M R : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hratio : c * (R : ℝ) < M) (n : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∃ b : ℕ, n + 2 * M * b ≤ d ∧ ⌊c * (d : ℝ)⌋₊ * R < 2 * M ^ 2 * b := by
  have hM2_pos : 0 < 2 * M := by omega
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiff_pos : 0 < (M : ℝ) - c * (R : ℝ) := sub_pos.mpr hratio
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (((n + 2 * M : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - c * (R : ℝ)))),
    eventually_ge_atTop n] with d hd hdn
  let b := (d - n) / (2 * M)
  have hb : 2 * M * b ≤ d - n := Nat.mul_div_le _ _
  refine ⟨b, by omega, ?_⟩
  have hdiv : d - n < 2 * M * b + 2 * M := by
    have hdm : 2 * M * b + (d - n) % (2 * M) = d - n := Nat.div_add_mod _ _
    have hmod := Nat.mod_lt (d - n) hM2_pos
    omega
  have hdiv' : (d : ℝ) < (2 * M : ℝ) * (b : ℝ) + ((n + 2 * M : ℕ) : ℝ) := by
    have : d < 2 * M * b + (n + 2 * M) := by omega
    exact_mod_cast this
  have hfl : (⌊c * (d : ℝ)⌋₊ : ℝ) ≤ c * (d : ℝ) := Nat.floor_le (by positivity)
  have hmul : (((n + 2 * M : ℕ) : ℝ) * (M : ℝ)) < ((M : ℝ) - c * (R : ℝ)) * (d : ℝ) :=
    by rw [mul_comm _ (d : ℝ)]; exact (div_lt_iff₀ hdiff_pos).mp hd
  have hstep : (⌊c * (d : ℝ)⌋₊ : ℝ) * (R : ℝ) < (2 : ℝ) * (M : ℝ) ^ 2 * (b : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hdiv' hMreal
    have h2 := mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg R)
    nlinarith
  exact_mod_cast hstep

end CubicKoszulConstruction
end SecantCubic
