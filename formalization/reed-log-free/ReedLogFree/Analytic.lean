import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Analytic parameters, threshold sequence (Lemma 5), and numerical inequalities (7), (8), (9)

Implements all real-analytic estimates of Sections 1, 4, 5, and 6:
- Parameters `y`, `Z`, `s`, `k`, `t`, `mu`, `rho`
- Reduction consequences of `(1)`: `42 < √y`, `1764 < y ≤ D`, `42 < √D ≤ Z`, `s + t ≤ 21 Z`
- Lemma 5: threshold sequence `m_j`, `J_0 ≤ √y / 2 + 2`, `m_{j+1} ≥ m_j ≥ 8`, `κ_j ≥ w + 2s`
- Numerical inequalities (7), (8), and (9) using only elementary log/exp bounds.
-/

namespace ReedLogFree

/-- Parameters of the proof for `2 ≤ w ≤ D`. -/
noncomputable def yParam (D w : ℕ) : ℝ := max (w : ℝ) ((D : ℝ) ^ ((2 : ℝ) / 3))

noncomputable def ZParam (D w : ℕ) : ℝ := (D : ℝ) / Real.sqrt (yParam D w)

noncomputable def sParam (D w : ℕ) : ℕ := Nat.ceil (ZParam D w)

noncomputable def kParam (D w : ℕ) : ℕ := Nat.ceil (((D : ℝ) + w) / 2) + sParam D w

noncomputable def tParam (D w : ℕ) : ℕ := Nat.ceil (3 + (39 / 2 : ℝ) * ZParam D w)

noncomputable def muParam (D w : ℕ) : ℝ :=
  (D : ℝ) * (4 * Real.sqrt (yParam D w) + 1) / ((w : ℝ) + 2 * (sParam D w : ℝ))

noncomputable def rhoParam (D w : ℕ) : ℝ :=
  max 1 ((D : ℝ) / ((w : ℝ) + 2 * (sParam D w : ℝ)))

/-- One step of the quadratic threshold recursion `(5)`. -/
noncomputable def mStep (D w s : ℕ) (j : ℕ) (m : ℝ) : ℝ :=
  (m * ((w : ℝ) + 2 * s - j - 1 + m) - 3 * D - (3 / 4 : ℝ) * w) / ((w : ℝ) - m)

/-- Threshold sequence `m_1, m_2, ...` (`mSeq 1 = 4 √y`), frozen once `m_j ≥ w`. -/
noncomputable def mSeq (D w s : ℕ) (y : ℝ) : ℕ → ℝ
  | 0 => 4 * Real.sqrt y
  | 1 => 4 * Real.sqrt y
  | j + 2 =>
    let m := mSeq D w s y (j + 1)
    if m < (w : ℝ) then mStep D w s (j + 1) m else m

/-- `κ_j = w + 2s - j - 1 + 2 m_j + m_{j+1}`. -/
noncomputable def kappaVal (D w s : ℕ) (y : ℝ) (j : ℕ) : ℝ :=
  (w : ℝ) + 2 * s - j - 1 + 2 * mSeq D w s y j + mSeq D w s y (j + 1)

/-! ### Basic properties of `yParam`, `ZParam`, `sParam`, `kParam`, `tParam` -/

lemma yParam_pos {D w : ℕ} (hw : 1 ≤ w) : 0 < yParam D w :=
  lt_of_lt_of_le (by exact_mod_cast hw) (le_max_left _ _)

lemma yParam_le_D {D w : ℕ} (hwD : w ≤ D) (hD : 1 ≤ D) : yParam D w ≤ (D : ℝ) := by
  apply max_le
  · exact_mod_cast hwD
  · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    calc (D : ℝ) ^ ((2 : ℝ) / 3)
        ≤ (D : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ = (D : ℝ) := Real.rpow_one _

lemma sqrt_rpow_two_thirds {D : ℕ} :
    Real.sqrt ((D : ℝ) ^ ((2 : ℝ) / 3)) = (D : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg D)]
  norm_num

lemma D_div_rpow_one_third {D : ℕ} (hD : 0 < D) :
    (D : ℝ) / (D : ℝ) ^ ((1 : ℝ) / 3) = (D : ℝ) ^ ((2 : ℝ) / 3) := by
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_eq_iff (Real.rpow_pos_of_pos hDp _).ne']
  rw [← Real.rpow_add hDp]
  norm_num

/-- `Z = min (D / √w) (D^(2/3))`. -/
lemma ZParam_eq_min {D w : ℕ} (hD : 0 < D) (hw : 1 ≤ w) :
    ZParam D w = min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3)) := by
  unfold ZParam yParam
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  have hwp : (0 : ℝ) < w := by exact_mod_cast hw
  by_cases h : (w : ℝ) ≤ (D : ℝ) ^ ((2 : ℝ) / 3)
  · rw [max_eq_right h, sqrt_rpow_two_thirds, D_div_rpow_one_third hD]
    symm
    apply min_eq_right
    have hsq : Real.sqrt w ≤ (D : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← sqrt_rpow_two_thirds]
      exact Real.sqrt_le_sqrt h
    rw [← D_div_rpow_one_third hD]
    exact div_le_div_of_nonneg_left hDp.le (Real.sqrt_pos.mpr hwp) hsq
  · push Not at h
    rw [max_eq_left h.le]
    symm
    apply min_eq_left
    have hsq : (D : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt w := by
      rw [← sqrt_rpow_two_thirds]
      exact Real.sqrt_le_sqrt h.le
    rw [← D_div_rpow_one_third hD]
    exact div_le_div_of_nonneg_left hDp.le (Real.rpow_pos_of_pos hDp _) hsq

lemma ZParam_nonneg (D w : ℕ) : 0 ≤ ZParam D w :=
  div_nonneg (Nat.cast_nonneg D) (Real.sqrt_nonneg _)

/-- Consequences of assumption `(1)`: `21 Z < D / 2`. -/
lemma sqrt_y_gt_42 {D w : ℕ} (hw : 1 ≤ w) (h1 : 21 * ZParam D w < (D : ℝ) / 2) :
    (42 : ℝ) < Real.sqrt (yParam D w) := by
  have hypos : 0 < Real.sqrt (yParam D w) := Real.sqrt_pos.mpr (yParam_pos hw)
  have hDpos : (0 : ℝ) < D := by
    by_contra hle
    have hD0 : (D : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg D)
    simp [ZParam, hD0] at h1
  unfold ZParam at h1
  rw [mul_div_assoc', div_lt_iff₀ hypos] at h1
  nlinarith

lemma D_gt_1764 {D w : ℕ} (hw : 1 ≤ w) (hwD : w ≤ D)
    (h1 : 21 * ZParam D w < (D : ℝ) / 2) : (1764 : ℝ) < D := by
  have h42 := sqrt_y_gt_42 hw h1
  have hy1764 : (1764 : ℝ) < yParam D w := by
    have hsq := mul_lt_mul h42 h42.le (by norm_num) (by linarith)
    rw [Real.mul_self_sqrt (yParam_pos hw).le] at hsq
    linarith
  have hD1 : 1 ≤ D := le_trans hw hwD
  exact lt_of_lt_of_le hy1764 (yParam_le_D hwD hD1)

lemma sqrt_D_le_Z {D w : ℕ} (hw : 1 ≤ w) (hwD : w ≤ D) :
    Real.sqrt D ≤ ZParam D w := by
  have hD1 : 1 ≤ D := le_trans hw hwD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hypos : 0 < Real.sqrt (yParam D w) := Real.sqrt_pos.mpr (yParam_pos hw)
  have hyle : Real.sqrt (yParam D w) ≤ Real.sqrt D := Real.sqrt_le_sqrt (yParam_le_D hwD hD1)
  unfold ZParam
  rw [le_div_iff₀ hypos]
  calc Real.sqrt D * Real.sqrt (yParam D w)
      ≤ Real.sqrt D * Real.sqrt D := mul_le_mul_of_nonneg_left hyle (Real.sqrt_nonneg _)
    _ = (D : ℝ) := Real.mul_self_sqrt hDpos.le

lemma Z_gt_42 {D w : ℕ} (hw : 1 ≤ w) (hwD : w ≤ D)
    (h1 : 21 * ZParam D w < (D : ℝ) / 2) : (42 : ℝ) < ZParam D w := by
  have hD := D_gt_1764 hw hwD h1
  have hsqD : (42 : ℝ) < Real.sqrt D := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 42)]
    apply Real.sqrt_lt_sqrt (by norm_num)
    linarith
  exact lt_of_lt_of_le hsqD (sqrt_D_le_Z hw hwD)

lemma delta_ge_w_add_two_s (D w : ℕ) :
    (w : ℝ) + 2 * (sParam D w : ℝ) ≤ 2 * (kParam D w : ℝ) - D := by
  unfold kParam
  push_cast
  have hceil : ((D : ℝ) + w) / 2 ≤ (Nat.ceil (((D : ℝ) + w) / 2) : ℝ) := Nat.le_ceil _
  linarith

lemma s_add_t_le_21Z {D w : ℕ} (hw : 1 ≤ w) (hwD : w ≤ D)
    (h1 : 21 * ZParam D w < (D : ℝ) / 2) :
    ((sParam D w + tParam D w : ℕ) : ℝ) ≤ 21 * ZParam D w := by
  have hZ := Z_gt_42 hw hwD h1
  have hs : (sParam D w : ℝ) < ZParam D w + 1 := Nat.ceil_lt_add_one (by linarith)
  have ht : (tParam D w : ℝ) < 3 + (39 / 2 : ℝ) * ZParam D w + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  push_cast
  linarith

/-! ### Lemma 5: Threshold sequence properties -/

/-- One-step algebraic identity for `mStep`:
`w * m' + (3/4) w + 3 D + m^2 = κ * m`. -/
lemma mStep_identity {D w s j : ℕ} {m : ℝ} (hmw : m < (w : ℝ)) :
    let m' := mStep D w s j m
    let κ := (w : ℝ) + 2 * s - j - 1 + 2 * m + m'
    (w : ℝ) * m' + (3 / 4 : ℝ) * w + 3 * D + m ^ 2 = κ * m := by
  intro m' κ
  have hne : (w : ℝ) - m ≠ 0 := by linarith
  dsimp only [κ, m', mStep]
  field_simp [hne]
  ring

/-- One-step growth of `mStep`: if `4 √y ≤ m < w` and `j + 1 ≤ 4 √y`, then
`m' ≥ m + m^2 / w` and `1/m - 1/m' ≥ 1/(2w)`. -/
private lemma mStep_growth {D w s j : ℕ} {y m : ℝ}
    (hwD : w ≤ D) (hypos : 0 < y) (hs : (D : ℝ) / Real.sqrt y ≤ (s : ℝ))
    (hm1 : 4 * Real.sqrt y ≤ m) (hmw : m < (w : ℝ))
    (hj : (j : ℝ) + 1 ≤ 4 * Real.sqrt y) :
    m + m ^ 2 / (w : ℝ) ≤ mStep D w s j m ∧
      1 / (2 * (w : ℝ)) ≤ 1 / m - 1 / mStep D w s j m := by
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
  have hm_pos : 0 < m := by linarith
  have hw_pos : (0 : ℝ) < w := by linarith
  have hwm_pos : 0 < (w : ℝ) - m := by linarith
  have h2sm : 8 * (D : ℝ) ≤ 2 * (s : ℝ) * m := by
    have h1 : 2 * ((D : ℝ) / Real.sqrt y) * (4 * Real.sqrt y) = 8 * (D : ℝ) := by
      field_simp [hsq_pos.ne']; ring
    calc 8 * (D : ℝ)
        = 2 * ((D : ℝ) / Real.sqrt y) * (4 * Real.sqrt y) := h1.symm
      _ ≤ 2 * (s : ℝ) * m := by
          apply mul_le_mul (by linarith) hm1 (by positivity) (by positivity)
  have hdiff_mul : ((w : ℝ) - m) * (mStep D w s j m - m) =
      2 * m ^ 2 + (2 * (s : ℝ) - j - 1) * m - 3 * D - (3 / 4 : ℝ) * w := by
    unfold mStep
    field_simp [hwm_pos.ne']
    ring
  have hjm : ((j : ℝ) + 1) * m ≤ m ^ 2 := by
    have : (j : ℝ) + 1 ≤ m := le_trans hj hm1
    nlinarith
  have hwD' : (w : ℝ) ≤ D := by exact_mod_cast hwD
  have hnum_ge : m ^ 2 ≤ ((w : ℝ) - m) * (mStep D w s j m - m) := by
    rw [hdiff_mul]
    nlinarith
  have hgrowth : m + m ^ 2 / (w : ℝ) ≤ mStep D w s j m := by
    have h1 : m ^ 2 / (w : ℝ) ≤ m ^ 2 / ((w : ℝ) - m) :=
      div_le_div_of_nonneg_left (sq_nonneg m) hwm_pos (by linarith)
    have h2 : m ^ 2 / ((w : ℝ) - m) ≤ mStep D w s j m - m := by
      rw [div_le_iff₀ hwm_pos]; linarith
    linarith
  refine ⟨hgrowth, ?_⟩
  have hm'_pos : 0 < mStep D w s j m := by
    have : 0 ≤ m ^ 2 / (w : ℝ) := by positivity
    linarith
  have hmul_pos : 0 < m + m ^ 2 / (w : ℝ) := by positivity
  have hrecip_le : 1 / mStep D w s j m ≤ 1 / (m + m ^ 2 / (w : ℝ)) :=
    one_div_le_one_div_of_le hmul_pos hgrowth
  have halg : 1 / m - 1 / (m + m ^ 2 / (w : ℝ)) = 1 / ((w : ℝ) + m) := by
    have hne1 : m + m ^ 2 / (w : ℝ) ≠ 0 := hmul_pos.ne'
    have hne2 : (w : ℝ) + m ≠ 0 := by linarith
    field_simp [hm_pos.ne', hw_pos.ne', hne1, hne2]
    ring
  have h2w : 1 / (2 * (w : ℝ)) ≤ 1 / ((w : ℝ) + m) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-- **Lemma 5.** There exists a stopping index `J_0` with `1 ≤ J_0` and
`(J_0 : ℝ) ≤ √y / 2 + 2` such that `m_{J_0} ≥ w`, and for all `1 ≤ j < J_0` we have
`m_j < w`, `8 ≤ m_j ≤ m_{j+1}`, and `w + 2s ≤ κ_j`. -/
theorem lemma5 {D w : ℕ} (hw : 2 ≤ w) (hwD : w ≤ D)
    (h1 : 21 * ZParam D w < (D : ℝ) / 2) :
    ∃ J₀ : ℕ, 1 ≤ J₀ ∧ (J₀ : ℝ) ≤ Real.sqrt (yParam D w) / 2 + 2 ∧
      (w : ℝ) ≤ mSeq D w (sParam D w) (yParam D w) J₀ ∧
      ∀ j : ℕ, 1 ≤ j → j < J₀ →
        mSeq D w (sParam D w) (yParam D w) j < (w : ℝ) ∧
        8 ≤ mSeq D w (sParam D w) (yParam D w) j ∧
        mSeq D w (sParam D w) (yParam D w) j ≤ mSeq D w (sParam D w) (yParam D w) (j + 1) ∧
        (w : ℝ) + 2 * (sParam D w : ℝ) ≤ kappaVal D w (sParam D w) (yParam D w) j := by
  set y := yParam D w
  set s := sParam D w
  set m := mSeq D w s y
  have hw1 : 1 ≤ w := by omega
  have hypos : 0 < y := yParam_pos hw1
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
  have hsq42 : (42 : ℝ) < Real.sqrt y := sqrt_y_gt_42 hw1 h1
  have hwy : (w : ℝ) ≤ y := le_max_left _ _
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast hw1
  have hs_ge : (D : ℝ) / Real.sqrt y ≤ (s : ℝ) := Nat.le_ceil _
  -- Telescoping induction on r steps starting from m 1 = 4 √y
  have hstep_rec : ∀ r : ℕ, (r : ℝ) + 1 ≤ 4 * Real.sqrt y →
      (∀ j, 1 ≤ j → j ≤ r → m j < (w : ℝ)) →
      4 * Real.sqrt y ≤ m (r + 1) ∧
      (r : ℝ) / (2 * (w : ℝ)) ≤ 1 / (4 * Real.sqrt y) - 1 / m (r + 1) := by
    intro r
    induction r with
    | zero =>
      intro _ _
      simp [m, mSeq]
    | succ r ih =>
      intro hr hall
      have hr' : (r : ℝ) + 1 ≤ 4 * Real.sqrt y := by push_cast at hr; linarith
      have hall' : ∀ j, 1 ≤ j → j ≤ r → m j < (w : ℝ) := fun j hj1 hjr =>
        hall j hj1 (Nat.le_succ_of_le hjr)
      obtain ⟨hmr_ge, htel⟩ := ih hr' hall'
      have hmr_lt : m (r + 1) < (w : ℝ) := hall (r + 1) (by omega) le_rfl
      have hstep_eq : m (r + 2) = mStep D w s (r + 1) (m (r + 1)) := by
        show mSeq D w s y (r + 2) = _
        simp only [mSeq]
        rw [if_pos hmr_lt]
      have hj_le : ((r + 1 : ℕ) : ℝ) + 1 ≤ 4 * Real.sqrt y := by push_cast at hr ⊢; linarith
      obtain ⟨hgrow, hrec⟩ := mStep_growth hwD hypos hs_ge hmr_ge hmr_lt hj_le
      rw [← hstep_eq] at hgrow hrec
      have hsq_nn : 0 ≤ m (r + 1) ^ 2 / (w : ℝ) := by positivity
      refine ⟨by linarith, ?_⟩
      have hadd : ((r + 1 : ℕ) : ℝ) / (2 * (w : ℝ)) =
          (r : ℝ) / (2 * (w : ℝ)) + 1 / (2 * (w : ℝ)) := by
        push_cast; ring
      linarith
  -- Show there exists some j ≤ ⌊√y / 2⌋ + 1 with j ≥ 1 and m j ≥ w
  set R : ℕ := Nat.floor (Real.sqrt y / 2) + 1
  have hR_gt : Real.sqrt y / 2 < (R : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt y / 2)
    push_cast [R]; linarith
  have hR_le : (R : ℝ) ≤ Real.sqrt y / 2 + 1 := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ Real.sqrt y / 2)
    push_cast [R]; linarith
  have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ R ∧ (w : ℝ) ≤ m j := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ j, 1 ≤ j → j ≤ R → m j < (w : ℝ) := fun j hj1 hjR => hnone j hj1 hjR
    have hR_bound : (R : ℝ) + 1 ≤ 4 * Real.sqrt y := by linarith
    obtain ⟨hm_ge, htel⟩ := hstep_rec R hR_bound hall
    have hm_pos : 0 < m (R + 1) := by linarith
    have hinv_pos : 0 < 1 / m (R + 1) := by positivity
    have hR_lt : (R : ℝ) / (2 * (w : ℝ)) < 1 / (4 * Real.sqrt y) := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hR_lt
    have hwy' : (w : ℝ) ≤ Real.sqrt y * Real.sqrt y := by
      rw [Real.mul_self_sqrt hypos.le]; exact hwy
    nlinarith
  -- Take the least J₀ ≥ 1 with m J₀ ≥ w
  classical
  have hex' : ∃ j, 1 ≤ j ∧ (w : ℝ) ≤ m j :=
    let ⟨j, hj1, _, hmj⟩ := hex; ⟨j, hj1, hmj⟩
  let J₀ := Nat.find hex'
  have hJ₀_spec : 1 ≤ J₀ ∧ (w : ℝ) ≤ m J₀ := Nat.find_spec hex'
  have hJ₀_le_R : J₀ ≤ R := by
    obtain ⟨j, hj1, hjR, hmj⟩ := hex
    exact (Nat.find_min' hex' ⟨hj1, hmj⟩).trans hjR
  have hJ₀_bound : (J₀ : ℝ) ≤ Real.sqrt y / 2 + 2 := by
    have : (J₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hJ₀_le_R
    linarith
  refine ⟨J₀, hJ₀_spec.1, hJ₀_bound, hJ₀_spec.2, ?_⟩
  intro j hj1 hjlt
  have hlt_all : ∀ i, 1 ≤ i → i < J₀ → m i < (w : ℝ) := by
    intro i hi1 hilt
    by_contra hge
    push Not at hge
    exact Nat.find_min hex' hilt ⟨hi1, hge⟩
  have hmj_lt : m j < (w : ℝ) := hlt_all j hj1 hjlt
  have hj_sub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  have hj_bound : ((j - 1 : ℕ) : ℝ) + 1 ≤ 4 * Real.sqrt y := by
    have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hj_sub
    have hjR : (j : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_of_lt hjlt).trans hJ₀_le_R
    linarith
  have hmj_ge4 : 4 * Real.sqrt y ≤ m j := by
    have hprev := (hstep_rec (j - 1) hj_bound (fun i hi1 hir => hlt_all i hi1 (by omega))).1
    rwa [hj_sub] at hprev
  have hm_step_eq : m (j + 1) = mStep D w s j (m j) := by
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
    show mSeq D w s y (r + 2) = _
    simp only [mSeq]
    rw [if_pos hmj_lt]
  have hj1_bound : (j : ℝ) + 1 ≤ 4 * Real.sqrt y := by
    have hjR : (j : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_of_lt hjlt).trans hJ₀_le_R
    linarith
  have hgrow := (mStep_growth hwD hypos hs_ge hmj_ge4 hmj_lt hj1_bound).1
  rw [← hm_step_eq] at hgrow
  have hsq_nn : 0 ≤ m j ^ 2 / (w : ℝ) := by positivity
  have hmj_le_next : m j ≤ m (j + 1) := by linarith
  have hmj_ge8 : 8 ≤ m j := by linarith
  have hkappa : (w : ℝ) + 2 * (s : ℝ) ≤ kappaVal D w s y j := by
    unfold kappaVal
    show (w : ℝ) + 2 * s ≤ (w : ℝ) + 2 * s - j - 1 + 2 * m j + m (j + 1)
    linarith
  exact ⟨hmj_lt, hmj_ge8, hmj_le_next, hkappa⟩

/-! ### Numerical conditions (7), (8), and (9) -/

/-- `mu ≤ (9/2) * Z`. -/
lemma muParam_le {D w : ℕ} (hw : 1 ≤ w) (hwD : w ≤ D)
    (h1 : 21 * ZParam D w < (D : ℝ) / 2) :
    muParam D w ≤ (9 / 2 : ℝ) * ZParam D w := by
  have hypos : 0 < yParam D w := yParam_pos hw
  have hsq_pos : 0 < Real.sqrt (yParam D w) := Real.sqrt_pos.mpr hypos
  have hsq42 : (42 : ℝ) < Real.sqrt (yParam D w) := sqrt_y_gt_42 hw h1
  have hDpos : (0 : ℝ) < D := by linarith [D_gt_1764 hw hwD h1]
  have hwp : (0 : ℝ) < w := by exact_mod_cast hw
  have hs_ge : ZParam D w ≤ (sParam D w : ℝ) := Nat.le_ceil _
  have hw2s_pos : 0 < (w : ℝ) + 2 * (sParam D w : ℝ) := by positivity
  unfold muParam
  by_cases hcase : (D : ℝ) ^ ((2 : ℝ) / 3) ≤ (w : ℝ)
  · have hy_eq : yParam D w = (w : ℝ) := max_eq_left hcase
    have hZ_eq : ZParam D w = (D : ℝ) / Real.sqrt w := by unfold ZParam; rw [hy_eq]
    rw [hy_eq, hZ_eq]
    have hle1 : (D : ℝ) * (4 * Real.sqrt w + 1) / ((w : ℝ) + 2 * (sParam D w : ℝ)) ≤
        (D : ℝ) * (4 * Real.sqrt w + 1) / (w : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hwp (by linarith [Nat.cast_nonneg (α := ℝ) (sParam D w)])
    have hsqw42 : (42 : ℝ) < Real.sqrt w := by rwa [hy_eq] at hsq42
    have hle2 : (D : ℝ) * (4 * Real.sqrt w + 1) / (w : ℝ) ≤ (9 / 2 : ℝ) * ((D : ℝ) / Real.sqrt w) := by
      have hquad : (4 * Real.sqrt w + 1) * Real.sqrt w ≤ (9 / 2 : ℝ) * (w : ℝ) := by
        nlinarith [Real.mul_self_sqrt hwp.le]
      rw [div_le_iff₀ hwp, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hwp)]
      have hmul := mul_le_mul_of_nonneg_left hquad hDpos.le
      linarith
    exact hle1.trans hle2
  · push Not at hcase
    have hy_eq : yParam D w = (D : ℝ) ^ ((2 : ℝ) / 3) := max_eq_right hcase.le
    have hD_nat_pos : 0 < D := lt_of_lt_of_le (by omega : 0 < w) hwD
    have hZ_eq_y : ZParam D w = yParam D w := by
      unfold ZParam
      rw [hy_eq, sqrt_rpow_two_thirds, D_div_rpow_one_third hD_nat_pos]
    have h2Z_le : 2 * ZParam D w ≤ (w : ℝ) + 2 * (sParam D w : ℝ) := by linarith
    have hZ_pos : 0 < ZParam D w := by rw [hZ_eq_y]; exact hypos
    have hle1 : (D : ℝ) * (4 * Real.sqrt (yParam D w) + 1) / ((w : ℝ) + 2 * (sParam D w : ℝ)) ≤
        (D : ℝ) * (4 * Real.sqrt (yParam D w) + 1) / (2 * ZParam D w) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2Z_le
    have hsimp : (D : ℝ) * (4 * Real.sqrt (yParam D w) + 1) / (2 * ZParam D w) =
        (Real.sqrt (yParam D w) / 2) * (4 * Real.sqrt (yParam D w) + 1) := by
      have hDZ : (D : ℝ) = ZParam D w * Real.sqrt (yParam D w) := by
        unfold ZParam; field_simp [hsq_pos.ne']
      rw [hDZ]; field_simp [hZ_pos.ne']
    have hle2 : (Real.sqrt (yParam D w) / 2) * (4 * Real.sqrt (yParam D w) + 1) ≤
        (9 / 2 : ℝ) * ZParam D w := by
      rw [hZ_eq_y]
      nlinarith [Real.mul_self_sqrt hypos.le]
    exact hle1.trans (hsimp ▸ hle2)

/-- Elementary log bound: `Real.log (√D) ≤ √D / 16 + 3` for `D > 0`. -/
private lemma log_sqrt_le {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / 16 + 3 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog16 : Real.log 16 ≤ 4 := by
    have h16 : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    push_cast; linarith
  have hdiv : Real.log (x / 16) ≤ x / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log x = Real.log (x / 16) + Real.log 16 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1; ring
  linarith

/-- Lower bound on `t * log 2`: `2 + (27/2) * Z ≤ t * log 2`. -/
private lemma t_mul_log_two_ge {D w : ℕ} (hw : 1 ≤ w) (hwD : w ≤ D)
    (h1 : 21 * ZParam D w < (D : ℝ) / 2) :
    2 + (27 / 2 : ℝ) * ZParam D w ≤ (tParam D w : ℝ) * Real.log 2 := by
  have hZ : 0 < ZParam D w := by linarith [Z_gt_42 hw hwD h1]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have ht : 3 + (39 / 2 : ℝ) * ZParam D w ≤ (tParam D w : ℝ) := Nat.le_ceil _
  nlinarith

/-- **Inequality (8).** `8 * exp(3 * mu) ≤ 2^t`. -/
theorem ineq8 {D w : ℕ} (hw : 1 ≤ w) (hwD : w ≤ D)
    (h1 : 21 * ZParam D w < (D : ℝ) / 2) :
    8 * Real.exp (3 * muParam D w) ≤ (2 : ℝ) ^ (tParam D w) := by
  have hmu := muParam_le hw hwD h1
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hZ : 0 < ZParam D w := by linarith [Z_gt_42 hw hwD h1]
  have ht : 3 + (39 / 2 : ℝ) * ZParam D w ≤ (tParam D w : ℝ) := Nat.le_ceil _
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]; push_cast; ring
  have hlog_le : Real.log (8 * Real.exp (3 * muParam D w)) ≤ Real.log ((2 : ℝ) ^ (tParam D w)) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, hlog8, Real.log_pow]
    nlinarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le

/-- **Inequality (9).** `4 * D^3 ≤ 2^t`. -/
theorem ineq9 {D w : ℕ} (hw : 1 ≤ w) (hwD : w ≤ D)
    (h1 : 21 * ZParam D w < (D : ℝ) / 2) :
    4 * (D : ℝ) ^ 3 ≤ (2 : ℝ) ^ (tParam D w) := by
  have hD1764 := D_gt_1764 hw hwD h1
  have hDpos : (0 : ℝ) < D := by linarith
  have hsqD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hsqD42 : (42 : ℝ) < Real.sqrt D := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 42)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsqD_le_Z : Real.sqrt D ≤ ZParam D w := sqrt_D_le_Z hw hwD
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith
  have hlogD : Real.log D = 2 * Real.log (Real.sqrt D) := by
    rw [Real.log_sqrt hDpos.le]; ring
  have hlog_sq := log_sqrt_le hsqD_pos
  have ht_ge := t_mul_log_two_ge hw hwD h1
  have hlog_le : Real.log (4 * (D : ℝ) ^ 3) ≤ Real.log ((2 : ℝ) ^ (tParam D w)) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, hlogD]
    push_cast
    linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le

/-- **Inequality (7).** `2 * D * (1 + D^2) * J₀ * ρ^{J₀} ≤ 2^t`. -/
theorem ineq7 {D w J₀ : ℕ} (hw : 1 ≤ w) (hwD : w ≤ D)
    (h1 : 21 * ZParam D w < (D : ℝ) / 2)
    (hJ₀_pos : 1 ≤ J₀) (hJ₀_le : (J₀ : ℝ) ≤ Real.sqrt (yParam D w) / 2 + 2) :
    2 * (D : ℝ) * (1 + (D : ℝ) ^ 2) * (J₀ : ℝ) * (rhoParam D w) ^ J₀ ≤
      (2 : ℝ) ^ (tParam D w) := by
  have hD1764 := D_gt_1764 hw hwD h1
  have hDpos : (0 : ℝ) < D := by linarith
  have hwp : (0 : ℝ) < w := by exact_mod_cast hw
  have hsqD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hsqD42 : (42 : ℝ) < Real.sqrt D := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 42)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsqy42 : (42 : ℝ) < Real.sqrt (yParam D w) := sqrt_y_gt_42 hw h1
  have hsqD_le_Z : Real.sqrt D ≤ ZParam D w := sqrt_D_le_Z hw hwD
  have hrho_ge1 : (1 : ℝ) ≤ rhoParam D w := le_max_left _ _
  have hrho_pos : 0 < rhoParam D w := by linarith
  have hJ₀_p : (0 : ℝ) < J₀ := by exact_mod_cast hJ₀_pos
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith
  have h2D_le : 2 * (D : ℝ) * (1 + (D : ℝ) ^ 2) ≤ 4 * (D : ℝ) ^ 3 := by nlinarith
  have ht_ge := t_mul_log_two_ge hw hwD h1
  -- Reduce to bounding log(4 * D^3 * J₀ * ρ^J₀) ≤ 2 + (27/2) * Z
  suffices hlog : Real.log (4 * (D : ℝ) ^ 3 * (J₀ : ℝ) * (rhoParam D w) ^ J₀) ≤
      Real.log ((2 : ℝ) ^ (tParam D w)) by
    have hle1 : 2 * (D : ℝ) * (1 + (D : ℝ) ^ 2) * (J₀ : ℝ) * (rhoParam D w) ^ J₀ ≤
        4 * (D : ℝ) ^ 3 * (J₀ : ℝ) * (rhoParam D w) ^ J₀ := by
      gcongr
    have hle2 : 4 * (D : ℝ) ^ 3 * (J₀ : ℝ) * (rhoParam D w) ^ J₀ ≤ (2 : ℝ) ^ (tParam D w) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
    exact hle1.trans hle2
  rw [Real.log_pow]
  by_cases hcase : (D : ℝ) ^ ((2 : ℝ) / 3) ≤ (w : ℝ)
  · -- Case 1: w ≥ D^(2/3), so y = w
    have hy_eq : yParam D w = (w : ℝ) := max_eq_left hcase
    have hsqw_le_sqD : Real.sqrt w ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hwD)
    have hJ₀_le_sqD : (J₀ : ℝ) ≤ Real.sqrt D := by rw [hy_eq] at hJ₀_le; linarith
    have hrho_le : rhoParam D w ≤ (D : ℝ) / (w : ℝ) := by
      unfold rhoParam
      apply max_le
      · rw [one_le_div hwp]; exact_mod_cast hwD
      · exact div_le_div_of_nonneg_left hDpos.le hwp
          (by linarith [Nat.cast_nonneg (α := ℝ) (sParam D w)])
    have hlog_rho_nn : 0 ≤ Real.log (rhoParam D w) := Real.log_nonneg hrho_ge1
    have hlog_rho_le : Real.log (rhoParam D w) ≤ Real.log ((D : ℝ) / (w : ℝ)) :=
      Real.log_le_log hrho_pos hrho_le
    -- Bound (√w / 2) * log(D/w) = √w * log(√(D/w)) ≤ √w * √(D/w) = √D
    have hkey : (Real.sqrt w / 2) * Real.log ((D : ℝ) / (w : ℝ)) ≤ Real.sqrt D := by
      have hsq_dw_pos : 0 < Real.sqrt ((D : ℝ) / (w : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hlog_dw : Real.log ((D : ℝ) / (w : ℝ)) = 2 * Real.log (Real.sqrt ((D : ℝ) / (w : ℝ))) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have h1_le : Real.log (Real.sqrt ((D : ℝ) / (w : ℝ))) ≤ Real.sqrt ((D : ℝ) / (w : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos hsq_dw_pos]
      have hmul_eq : Real.sqrt w * Real.sqrt ((D : ℝ) / (w : ℝ)) = Real.sqrt D := by
        rw [← Real.sqrt_mul hwp.le, mul_div_cancel₀ _ hwp.ne']
      calc (Real.sqrt w / 2) * Real.log ((D : ℝ) / (w : ℝ))
          = Real.sqrt w * Real.log (Real.sqrt ((D : ℝ) / (w : ℝ))) := by rw [hlog_dw]; ring
        _ ≤ Real.sqrt w * Real.sqrt ((D : ℝ) / (w : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_le (Real.sqrt_nonneg _)
        _ = Real.sqrt D := hmul_eq
    have hlog_dw_le_D : Real.log ((D : ℝ) / (w : ℝ)) ≤ Real.log D := by
      apply Real.log_le_log (by positivity)
      exact div_le_self hDpos.le (by exact_mod_cast hw)
    have hlog_J₀_le : Real.log (J₀ : ℝ) ≤ Real.log (Real.sqrt D) :=
      Real.log_le_log hJ₀_p hJ₀_le_sqD
    have hlogD : Real.log D = 2 * Real.log (Real.sqrt D) := by
      rw [Real.log_sqrt hDpos.le]; ring
    have hlog_sq := log_sqrt_le hsqD_pos
    have hJ₀_log_rho : (J₀ : ℝ) * Real.log (rhoParam D w) ≤ Real.sqrt D + 2 * Real.log D := by
      have hlog_dw_nn : 0 ≤ Real.log ((D : ℝ) / (w : ℝ)) :=
        Real.log_nonneg (by rw [one_le_div hwp]; exact_mod_cast hwD)
      calc (J₀ : ℝ) * Real.log (rhoParam D w)
          ≤ (Real.sqrt w / 2 + 2) * Real.log ((D : ℝ) / (w : ℝ)) := by
            rw [hy_eq] at hJ₀_le
            exact mul_le_mul hJ₀_le hlog_rho_le hlog_rho_nn (by positivity)
        _ = (Real.sqrt w / 2) * Real.log ((D : ℝ) / (w : ℝ)) + 2 * Real.log ((D : ℝ) / (w : ℝ)) := by
            ring
        _ ≤ Real.sqrt D + 2 * Real.log D := by linarith
    have hexpand : Real.log (4 * (D : ℝ) ^ 3 * (J₀ : ℝ) * (rhoParam D w) ^ J₀) =
        Real.log 4 + 3 * Real.log D + Real.log (J₀ : ℝ) + (J₀ : ℝ) * Real.log (rhoParam D w) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hJ₀_p.ne',
        Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hexpand]
    linarith
  · -- Case 2: w < D^(2/3), so y = D^(2/3), q = D^(1/3) = √y > 42, Z = q^2
    push Not at hcase
    have hy_eq : yParam D w = (D : ℝ) ^ ((2 : ℝ) / 3) := max_eq_right hcase.le
    set q := Real.sqrt (yParam D w)
    have hq42 : (42 : ℝ) < q := hsqy42
    have hq_pos : 0 < q := by linarith
    have hq_eq : q = (D : ℝ) ^ ((1 : ℝ) / 3) := by
      show Real.sqrt (yParam D w) = _
      rw [hy_eq, sqrt_rpow_two_thirds]
    have hD_nat_pos : 0 < D := lt_of_lt_of_le (by omega : 0 < w) hwD
    have hD_eq_q3 : (D : ℝ) = q ^ 3 := by
      rw [hq_eq, ← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
      norm_num
    have hZ_eq_q2 : ZParam D w = q ^ 2 := by
      unfold ZParam
      show (D : ℝ) / q = q ^ 2
      rw [hD_eq_q3]; field_simp [hq_pos.ne']
    have hJ₀_le_q : (J₀ : ℝ) ≤ q := by linarith
    have hrho_le_q : rhoParam D w ≤ q := by
      unfold rhoParam
      apply max_le
      · linarith
      · have hs_ge : q ^ 2 ≤ (sParam D w : ℝ) := by
          rw [← hZ_eq_q2]; exact Nat.le_ceil _
        have hdenom : 2 * q ^ 2 ≤ (w : ℝ) + 2 * (sParam D w : ℝ) := by linarith
        calc (D : ℝ) / ((w : ℝ) + 2 * (sParam D w : ℝ))
            ≤ (D : ℝ) / (2 * q ^ 2) := div_le_div_of_nonneg_left hDpos.le (by positivity) hdenom
          _ = q / 2 := by rw [hD_eq_q3]; field_simp [hq_pos.ne']
          _ ≤ q := by linarith
    have hlog_q_le : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos hq_pos]
    have hlog_q_nn : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
    have hlog_rho_nn : 0 ≤ Real.log (rhoParam D w) := Real.log_nonneg hrho_ge1
    have hlog_rho_le : Real.log (rhoParam D w) ≤ Real.log q := Real.log_le_log hrho_pos hrho_le_q
    have hlog_J₀_le : Real.log (J₀ : ℝ) ≤ Real.log q := Real.log_le_log hJ₀_p hJ₀_le_q
    have hlogD : Real.log D = 3 * Real.log q := by
      rw [hD_eq_q3, Real.log_pow]; push_cast; ring
    have hexpand : Real.log (4 * (D : ℝ) ^ 3 * (J₀ : ℝ) * (rhoParam D w) ^ J₀) =
        Real.log 4 + 3 * Real.log D + Real.log (J₀ : ℝ) + (J₀ : ℝ) * Real.log (rhoParam D w) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hJ₀_p.ne',
        Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    have hJ₀_log_rho : (J₀ : ℝ) * Real.log (rhoParam D w) ≤ q * Real.log q :=
      mul_le_mul hJ₀_le_q hlog_rho_le hlog_rho_nn hq_pos.le
    rw [hexpand]
    rw [hZ_eq_q2] at ht_ge
    nlinarith

end ReedLogFree
