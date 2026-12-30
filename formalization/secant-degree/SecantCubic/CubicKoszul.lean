import SecantCubic.SliceCoordinates
import SecantCubic.KoszulMinor

/-! # The uniform construction below twice the dimension -/

noncomputable section

namespace SecantCubic

open Filter

/-- Finite form. The same specialization works in the three cubic formats. -/
theorem cubic_koszul_finite (κ : CubicFormat) {d a b r : ℕ} (ha : 1 ≤ a)
    (hd : 2 * a + 1 + 2 * (2 * a + 1).choose a * b ≤ d)
    (hr : r * (2 * a).choose a < 2 * ((2 * a + 1).choose a) ^ 2 * b) :
    HasBalancedEquation κ d r (r * (2 * a).choose a + 1) := by
  obtain ⟨res, phys, hr', hp, hdj⟩ :=
    coordinate_partition (I := Fin (2 * a + 1)) (Y := Physical a b) (d := d)
      (by simpa only [Physical, Fintype.card_fin, Fintype.card_prod, koszulLabels_card] using hd)
  let e := slotOrder κ
  let s : SlicePositions a b (SymBasisIdx κ (balancedDim κ d)) := fun i p q =>
    sliceIndex e (res i) (phys p) (phys q)
  obtain ⟨T, ht⟩ := exists_slice_tensor κ hr' hp hdj (blockValue b) blockValue_symm
  obtain ⟨P, hn, hh, hv⟩ := koszul_equation s ha hr T (ht e)
    (pureTensor (κ := κ) (D := balancedDim κ d))
    (fun v => ⟨v (e 0).1 ∘ res, v (e 1).1 ∘ phys, v (e 2).1 ∘ phys,
      fun i p q => pure_sliceIndex e (res i) (phys p) (phys q) v⟩)
  exact ⟨P, hn, hh, (cubicEquation_closure_iff _).mpr hv⟩

/-- For any fixed 0 < c < 2, the first nonzero degree is at most linear in d. -/
theorem cubic_below_two_construction (κ : CubicFormat) {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ M : ℕ, ∀ᶠ d : ℕ in atTop,
      ∃ p : ℕ, p ≤ M * d ∧ HasBalancedEquation κ d ⌊c * (d : ℝ)⌋₊ p := by
  obtain ⟨a, ha, hratio⟩ := SecantThreshold.choose_ratio c hc2
  let R := (2 * a).choose a
  refine ⟨2 * R + 1, ?_⟩
  have hm : 0 < (2 * a + 1).choose a := Nat.choose_pos (by omega)
  filter_upwards [koszul_packing hm hc0 hratio (2 * a + 1), eventually_ge_atTop 1] with d hd hd1
  obtain ⟨b, hb, hr⟩ := hd
  refine ⟨_, ?_, cubic_koszul_finite κ ha hb hr⟩
  have hfl : ⌊c * (d : ℝ)⌋₊ ≤ 2 * d := by
    have : (⌊c * (d : ℝ)⌋₊ : ℝ) ≤ 2 * (d : ℝ) :=
      (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hc2.le (by positivity))
    exact_mod_cast this
  change ⌊c * (d : ℝ)⌋₊ * R + 1 ≤ (2 * R + 1) * d
  nlinarith [Nat.mul_le_mul_right R hfl]

end SecantCubic
