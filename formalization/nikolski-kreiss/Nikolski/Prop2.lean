import Nikolski.Base
import Nikolski.Constants
import Nikolski.Convexity
import Nikolski.Circle
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Proposition 2: Sublinear Bound on Separated Resolvent Sums

Proves `b(J) ≤ 4 K J^{1 - σ / 317}` uniformly in `0 < s ≤ 1` for any complex normed space `Y`
with modulus of convexity `σ ∈ (0, 1/27]` at separation `27 / (50 K)`, together with the
primal and dual Hahn-Banach corollaries needed in Section 4.
-/

noncomputable section

namespace Nikolski

open Real Finset

/-- Scaled resolvent operator `v_θ = s (z - T)⁻¹` at `z = (1 + s) e^{i θ}`. -/
def scaledRes {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : Y →L[ℂ] Y) (s : ℝ) (θ : Real.Angle) : Y →L[ℂ] Y :=
  (s : ℂ) • resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ)

theorem scaledRes_mem_resolventSet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : Y →L[ℂ] Y} (hfin : FiniteK T) {s : ℝ} (hs : 0 < s) (θ : Real.Angle) :
    (((1 + s : ℝ) : ℂ) * unitVec θ) ∈ resolventSet ℂ T := by
  have hnorm : 1 < ‖((1 + s : ℝ) : ℂ) * unitVec θ‖ := by
    rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_unitVec, mul_one]
    linarith
  exact hfin.regular ⟨_, hnorm⟩

theorem norm_scaledRes_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : Y →L[ℂ] Y} {K_val : ℝ} (hfin : FiniteK T) (hK : K T ≤ K_val)
    {s : ℝ} (hs : 0 < s) (θ : Real.Angle) :
    ‖scaledRes T s θ‖ ≤ K_val := by
  have hnorm : ‖((1 + s : ℝ) : ℂ) * unitVec θ‖ = 1 + s := by
    rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_unitVec, mul_one]
  let z : Exterior := ⟨((1 + s : ℝ) : ℂ) * unitVec θ, by rw [hnorm]; linarith⟩
  have hz := (hfin.le z).trans hK
  change (‖((1 + s : ℝ) : ℂ) * unitVec θ‖ - 1) *
    ‖resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ)‖ ≤ K_val at hz
  rw [hnorm] at hz
  unfold scaledRes
  rw [norm_smul, Complex.norm_of_nonneg hs.le]
  linarith

/-- Concavity inequality: `a^p + b^p + c^p ≤ 3^(1 - p) * (a + b + c)^p` for `0 < p ≤ 1`. -/
private theorem rpow_sum_three_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    a ^ p + b ^ p + c ^ p ≤ (3 : ℝ) ^ (1 - p) * (a + b + c) ^ p := by
  have hconc := Real.concaveOn_rpow hp0.le hp1
  have h1 := hconc.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h2 := hconc.2 (Set.mem_Ici.mpr (show 0 ≤ (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b by positivity))
    (Set.mem_Ici.mpr hc) (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  have hcomb : (1 / 3 : ℝ) * a ^ p + (1 / 3 : ℝ) * b ^ p + (1 / 3 : ℝ) * c ^ p ≤
      ((a + b + c) / 3) ^ p := by
    have harg : (2 / 3 : ℝ) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) + (1 / 3 : ℝ) * c =
        (a + b + c) / 3 := by ring
    rw [harg] at h2
    linarith
  have hdiv : ((a + b + c) / 3) ^ p = (a + b + c) ^ p / (3 : ℝ) ^ p :=
    Real.div_rpow (by linarith) (by norm_num) p
  have h3p : 3 * ((a + b + c) ^ p / (3 : ℝ) ^ p) = (3 : ℝ) ^ (1 - p) * (a + b + c) ^ p := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    ring
  rw [hdiv] at hcomb
  linarith

/-- Near-point estimate for Proposition 2: for `d(θ, φ) ≤ ℓ / 2`, `s ≤ ℓ`, `t = 9 ℓ`,
`‖z' - z‖ ≥ 15 ℓ / 2` and `‖t ζ / (z' - z) - 1‖ ≤ 1 / 5`. -/
private theorem near_point_est {s ℓ : ℝ} (hs0 : 0 < s) (hℓ_ge_s : s ≤ ℓ)
    {θ φ : Real.Angle} (hd : angDist θ φ ≤ ℓ / 2) :
    let ζ := unitVec φ
    let z' := ((1 + 9 * ℓ : ℝ) : ℂ) * ζ
    let z := ((1 + s : ℝ) : ℂ) * unitVec θ
    (15 / 2 : ℝ) * ℓ ≤ ‖z' - z‖ ∧
    ‖(((9 * ℓ : ℝ) : ℂ) * ζ) / (z' - z) - 1‖ ≤ 1 / 5 := by
  intro ζ z' z
  have hℓ_pos : 0 < ℓ := hs0.trans_le hℓ_ge_s
  have hch := (chord_bounds hs0.le θ φ).2
  have hζz : ‖ζ - z‖ ≤ (3 / 2 : ℝ) * ℓ := by linarith
  have hdecomp : z' - z = ((9 * ℓ : ℝ) : ℂ) * ζ + (ζ - z) := by
    dsimp [z', ζ]; push_cast; ring
  have htz_norm : ‖((9 * ℓ : ℝ) : ℂ) * ζ‖ = 9 * ℓ := by
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), norm_unitVec, mul_one]
  have hgap : (15 / 2 : ℝ) * ℓ ≤ ‖z' - z‖ := by
    have hrev := norm_sub_norm_le (((9 * ℓ : ℝ) : ℂ) * ζ) (-(ζ - z))
    rw [sub_neg_eq_add, ← hdecomp, norm_neg, htz_norm] at hrev
    linarith
  have hdiff_ne : z' - z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hcoeff : (((9 * ℓ : ℝ) : ℂ) * ζ) / (z' - z) - 1 = -(ζ - z) / (z' - z) := by
    rw [div_sub_one hdiff_ne, hdecomp]
    congr 1; ring
  refine ⟨hgap, ?_⟩
  rw [hcoeff, norm_div, norm_neg, div_le_iff₀ (by linarith)]
  linarith

/-- Far-point estimate for Proposition 2: for `d(θ, φ) ≥ 85 ℓ`, `s ≤ ℓ`, `t = 9 ℓ`,
`‖z' - z‖ ≥ 0.53 d(θ, φ)` and `‖t ζ / (z' - z)‖ ≤ 1 / 5`. -/
private theorem far_point_est {s ℓ : ℝ} (hs0 : 0 < s) (hℓ_ge_s : s ≤ ℓ)
    {θ φ : Real.Angle} (hd85 : 85 * ℓ ≤ angDist θ φ) :
    let ζ := unitVec φ
    let z' := ((1 + 9 * ℓ : ℝ) : ℂ) * ζ
    let z := ((1 + s : ℝ) : ℂ) * unitVec θ
    (0.53 : ℝ) * angDist θ φ ≤ ‖z' - z‖ ∧
    ‖(((9 * ℓ : ℝ) : ℂ) * ζ) / (z' - z)‖ ≤ 1 / 5 := by
  intro ζ z' z
  have hℓ_pos : 0 < ℓ := hs0.trans_le hℓ_ge_s
  set d := angDist θ φ
  have hd_pos : 0 < d := by linarith
  have hch := (chord_bounds hs0.le θ φ).1
  have hdecomp : z' - z = (ζ - z) + ((9 * ℓ : ℝ) : ℂ) * ζ := by
    dsimp [z', ζ]; push_cast; ring
  have htz_norm : ‖((9 * ℓ : ℝ) : ℂ) * ζ‖ = 9 * ℓ := by
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), norm_unitVec, mul_one]
  have hgap1 : (2 / π) * d - 9 * ℓ ≤ ‖z' - z‖ := by
    have hrev := norm_sub_norm_le (ζ - z) (-(((9 * ℓ : ℝ) : ℂ) * ζ))
    rw [sub_neg_eq_add, ← hdecomp, norm_neg, htz_norm] at hrev
    linarith
  have hgap : (0.53 : ℝ) * d ≤ ‖z' - z‖ := by
    have h9 : 9 * ℓ ≤ (9 / 85 : ℝ) * d := by linarith
    have hfg := Constants.far_gap_ge
    nlinarith
  have hgap_ℓ : (170 / π - 9) * ℓ ≤ ‖z' - z‖ := by
    have h1 : (170 / π) * ℓ ≤ (2 / π) * d := by
      rw [show (170 / π) * ℓ = (2 / π) * (85 * ℓ) by ring]
      exact mul_le_mul_of_nonneg_left hd85 (by positivity)
    linarith
  have hden_pos : 0 < (170 / π - 9) * ℓ := by
    have hpi : π < 3.1416 := Real.pi_lt_d4
    have hdiv : 170 / (3.1416 : ℝ) ≤ 170 / π :=
      div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi.le
    nlinarith
  refine ⟨hgap, ?_⟩
  rw [norm_div, htz_norm]
  calc
    (9 * ℓ) / ‖z' - z‖ ≤ (9 * ℓ) / ((170 / π - 9) * ℓ) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hgap_ℓ
    _ = 9 / (170 / π - 9) := by field_simp [hℓ_pos.ne']
    _ ≤ 1 / 5 := Constants.far_coeff_le

set_option maxHeartbeats 800000 in
/-- **Proposition 2 (Abstract Separated Resolvent Sum Bound).**
For any complex normed space `Y` with modulus of convexity `σ ∈ (0, 1/27]` at separation
`27 / (50 K)`, any operator `T` with `FiniteK T` and `K T ≤ K`, any `0 < s ≤ 1`, any
`s`-separated set `E` of size at most `J ≥ 1`, and any vectors `y θ` of norm `≤ 1`,
`‖∑_{θ ∈ E} s (z_θ - T)⁻¹ y_θ‖ ≤ 4 K J^{1 - σ / 317}`. -/
theorem separated_sum_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : Y →L[ℂ] Y} {K_val σ : ℝ}
    (hfin : FiniteK T) (hK : K T ≤ K_val) (hK1 : 1 ≤ K_val)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / 27)
    (hconv : HasModulusOfConvexity Y (27 / (50 * K_val)) σ)
    {s : ℝ} (hs0 : 0 < s) (_hs1 : s ≤ 1) :
    ∀ J : ℕ, 1 ≤ J → ∀ (E : Finset Real.Angle), IsSeparated s E → E.card ≤ J →
      ∀ (y : Real.Angle → Y), (∀ θ ∈ E, ‖y θ‖ ≤ 1) →
      ‖∑ θ ∈ E, scaledRes T s θ (y θ)‖ ≤ 4 * K_val * (J : ℝ) ^ (1 - σ / 317) := by
  classical
  set ε := σ / 317
  set p := 1 - ε
  set B := 4 * K_val
  set δ₀ := σ / 288
  have hε0 : 0 < ε := by positivity
  have hp_pos : 0 < p := by dsimp [p, ε]; linarith
  have hp_le1 : p ≤ 1 := by dsimp [p, ε]; linarith
  have hB_pos : 0 < B := by positivity
  have hK_pos : 0 < K_val := by linarith
  intro J
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    intro hJ1 E hsep hEcard y hy
    by_cases hE0 : E.card = 0
    · rw [Finset.card_eq_zero.mp hE0, Finset.sum_empty, norm_zero]
      positivity
    · by_cases hElt : E.card < J
      · have h1 := ih E.card hElt (Nat.pos_of_ne_zero hE0) E hsep le_rfl y hy
        refine h1.trans ?_
        have hcast : (E.card : ℝ) ≤ (J : ℝ) := by exact_mod_cast hElt.le
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hcast hp_pos.le) hB_pos.le
      · have hEeq : E.card = J := by omega
        -- Base case: `J < 680`
        by_cases hsmall : J < 680
        · have htriv : ‖∑ θ ∈ E, scaledRes T s θ (y θ)‖ ≤ K_val * (J : ℝ) := by
            calc
              ‖∑ θ ∈ E, scaledRes T s θ (y θ)‖
                  ≤ ∑ θ ∈ E, ‖scaledRes T s θ (y θ)‖ := norm_sum_le _ _
              _ ≤ ∑ _θ ∈ E, K_val := by
                  refine Finset.sum_le_sum fun θ hθ => ?_
                  calc
                    ‖scaledRes T s θ (y θ)‖ ≤ ‖scaledRes T s θ‖ * ‖y θ‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                    _ ≤ K_val * 1 := mul_le_mul (norm_scaledRes_le hfin hK hs0 θ)
                        (hy θ hθ) (norm_nonneg _) hK_pos.le
                    _ = K_val := mul_one _
              _ = (J : ℝ) * K_val := by rw [Finset.sum_const, hEeq, nsmul_eq_mul]
              _ = K_val * (J : ℝ) := mul_comm _ _
          have hbase := Constants.base_case_rpow_le hσ0 hσ_le hJ1 hsmall
          have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
          have hsplit : (J : ℝ) = (J : ℝ) ^ ε * (J : ℝ) ^ p := by
            rw [← Real.rpow_add hJpos]
            have : ε + p = 1 := by dsimp [p]; ring
            rw [this, Real.rpow_one]
          calc
            ‖∑ θ ∈ E, scaledRes T s θ (y θ)‖ ≤ K_val * ((J : ℝ) ^ ε * (J : ℝ) ^ p) := by
              rwa [← hsplit]
            _ = (K_val * (J : ℝ) ^ ε) * (J : ℝ) ^ p := by ring
            _ ≤ (4 * K_val) * (J : ℝ) ^ p :=
              mul_le_mul_of_nonneg_right
                (by have : K_val * (J : ℝ) ^ (σ / 317) ≤ 4 * K_val := by nlinarith
                    exact this)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        · -- Inductive step: `680 ≤ J`
          push Not at hsmall
          by_contra hfail
          push Not at hfail
          -- Apply Lemma 2 (Selection Lemma)
          obtain ⟨φ, ℓ, E₁, E_M, E_f, hℓ_ge, hℓ_ge_s, h85ℓ, hE₁_sub, hE_M_sub, hE_f_sub,
            hd1M, hd1f, hdMf, hpart, hE₁_card, hJ₁_ge2, h510, hEf_card, hE₁_dist, hE_f_dist⟩ :=
            selection_lemma hs0 hsep (hEeq.symm ▸ hsmall)
          have hunion : E₁ ∪ E_M ∪ E_f = E := by
            ext θ
            simp only [Finset.mem_union, hpart]
            tauto
          rw [hEeq] at hℓ_ge hE₁_card h510 hEf_card
          set J₁ := E₁.card
          set J_M := E_M.card
          set J_f := E_f.card
          have hJ_sum : J₁ + J_M + J_f = J := by
            have h12 : (E₁ ∪ E_M).card = J₁ + J_M := Finset.card_union_of_disjoint hd1M
            have hd12f : Disjoint (E₁ ∪ E_M) E_f := Finset.disjoint_union_left.mpr ⟨hd1f, hdMf⟩
            have h123 : (E₁ ∪ E_M ∪ E_f).card = (E₁ ∪ E_M).card + J_f :=
              Finset.card_union_of_disjoint hd12f
            rw [hunion, hEeq, h12] at h123
            exact h123.symm
          have hJf_pos : 1 ≤ J_f := by
            have : (340 : ℝ) ≤ (J_f : ℝ) := by
              have hJr : (680 : ℝ) ≤ J := by exact_mod_cast hsmall
              linarith
            have : (1 : ℝ) ≤ (J_f : ℝ) := by linarith
            exact_mod_cast this
          have hJ₁_lt : J₁ < J := by omega
          have hJM_lt : J_M < J := by omega
          have hJf_lt : J_f < J := by omega
          -- Partial sums `w₁, w_M, w_f`
          set W := ∑ θ ∈ E, scaledRes T s θ (y θ)
          set w₁ := ∑ θ ∈ E₁, scaledRes T s θ (y θ)
          set w_M := ∑ θ ∈ E_M, scaledRes T s θ (y θ)
          set w_f := ∑ θ ∈ E_f, scaledRes T s θ (y θ)
          have hW_eq : W = w₁ + w_M + w_f := by
            dsimp [W, w₁, w_M, w_f]
            rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd1f, hdMf⟩),
              Finset.sum_union hd1M]
          set u₁ := ‖w₁‖
          set u_M := ‖w_M‖
          set u_f := ‖w_f‖
          set A₁ := B * (J₁ : ℝ) ^ p
          set A_M := B * (J_M : ℝ) ^ p
          set A_f := B * (J_f : ℝ) ^ p
          set A_tot := A₁ + A_M + A_f
          -- Apply IH to any subset of `E₁` or `E_f` with arbitrary norm-≤ 1 vectors
          have hIH_E₁ : ∀ z : Real.Angle → Y, (∀ θ ∈ E₁, ‖z θ‖ ≤ 1) →
              ‖∑ θ ∈ E₁, scaledRes T s θ (z θ)‖ ≤ A₁ :=
            fun z hz => ih J₁ hJ₁_lt (by omega) E₁ (hsep.subset hE₁_sub) le_rfl z hz
          have hIH_Ef : ∀ z : Real.Angle → Y, (∀ θ ∈ E_f, ‖z θ‖ ≤ 1) →
              ‖∑ θ ∈ E_f, scaledRes T s θ (z θ)‖ ≤ A_f :=
            fun z hz => ih J_f hJf_lt hJf_pos E_f (hsep.subset hE_f_sub) le_rfl z hz
          have hu₁_le : u₁ ≤ A₁ := hIH_E₁ y (fun θ hθ => hy θ (hE₁_sub hθ))
          have hu_f_le : u_f ≤ A_f := hIH_Ef y (fun θ hθ => hy θ (hE_f_sub hθ))
          have hu_M_le : u_M ≤ A_M := by
            by_cases hJM0 : J_M = 0
            · have hEM0 : E_M = ∅ := Finset.card_eq_zero.mp hJM0
              simp only [u_M, w_M, hEM0, Finset.sum_empty, norm_zero, A_M, hJM0, Nat.cast_zero,
                Real.zero_rpow hp_pos.ne', mul_zero, le_rfl]
            · exact ih J_M hJM_lt (Nat.pos_of_ne_zero hJM0) E_M (hsep.subset hE_M_sub) le_rfl y
                (fun θ hθ => hy θ (hE_M_sub hθ))
          -- Concavity: `A_tot ≤ 3^ε * B * J^p`
          have hA_tot_le : A_tot ≤ (3 : ℝ) ^ ε * (B * (J : ℝ) ^ p) := by
            have hconc := rpow_sum_three_le (Nat.cast_nonneg J₁) (Nat.cast_nonneg J_M)
              (Nat.cast_nonneg J_f) hp_pos hp_le1
            have hsum_cast : (J₁ : ℝ) + (J_M : ℝ) + (J_f : ℝ) = (J : ℝ) := by exact_mod_cast hJ_sum
            rw [hsum_cast, show 1 - p = ε by dsimp [p]; ring] at hconc
            have : A_tot = B * ((J₁ : ℝ) ^ p + (J_M : ℝ) ^ p + (J_f : ℝ) ^ p) := by
              dsimp [A_tot, A₁, A_M, A_f]; ring
            rw [this]
            calc
              B * ((J₁ : ℝ) ^ p + (J_M : ℝ) ^ p + (J_f : ℝ) ^ p)
                  ≤ B * ((3 : ℝ) ^ ε * (J : ℝ) ^ p) := mul_le_mul_of_nonneg_left hconc hB_pos.le
              _ = (3 : ℝ) ^ ε * (B * (J : ℝ) ^ p) := by ring
          have hA_tot_pos : 0 < A_tot := by
            have hA₁_pos : 0 < A₁ := mul_pos hB_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < J₁)) _)
            have hAM_nn : 0 ≤ A_M := mul_nonneg hB_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            have hAf_nn : 0 ≤ A_f := mul_nonneg hB_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            linarith
          -- Inequality (3.1): `‖W‖ > (1 - δ₀) A_tot` and `∑ (A_i - u_i) < δ₀ A_tot`
          have hW_gt : (1 - δ₀) * A_tot < ‖W‖ := by
            have h3d := Constants.three_rpow_mul_one_sub_le_one hσ0
            have h1d_nn : 0 ≤ 1 - δ₀ := by dsimp [δ₀]; linarith
            calc
              (1 - δ₀) * A_tot ≤ (1 - δ₀) * ((3 : ℝ) ^ ε * (B * (J : ℝ) ^ p)) :=
                mul_le_mul_of_nonneg_left hA_tot_le h1d_nn
              _ = ((3 : ℝ) ^ ε * (1 - δ₀)) * (B * (J : ℝ) ^ p) := by ring
              _ ≤ 1 * (B * (J : ℝ) ^ p) := mul_le_mul_of_nonneg_right h3d (by positivity)
              _ = B * (J : ℝ) ^ p := one_mul _
              _ < ‖W‖ := hfail
          have hW_le_sum : ‖W‖ ≤ u₁ + u_M + u_f := by
            rw [hW_eq]
            dsimp [u₁, u_M, u_f]
            linarith [norm_add_le (w₁ + w_M) w_f, norm_add_le w₁ w_M]
          have hdef_sum : (A₁ - u₁) + (A_M - u_M) + (A_f - u_f) < δ₀ * A_tot := by
            dsimp [A_tot] at hW_gt ⊢; linarith
          -- Sizes (3.2): `u₁ ≥ 0.934 A₁`, `u_f ≥ 0.999 A_f`, `0 < u₁ ≤ u_f`
          have hJ_pos_r : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
          have h3eps_pos : 0 < (3 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) _
          have hA₁_share : A_tot ≤ 510 * (3 : ℝ) ^ ε * A₁ := by
            have hratio : (1 : ℝ) / 510 ≤ ((J₁ : ℝ) / (J : ℝ)) ^ p := by
              have h1 : (1 : ℝ) / 510 ≤ (J₁ : ℝ) / (J : ℝ) := by
                rw [div_le_div_iff₀ (by norm_num) hJ_pos_r]; linarith
              have h2 : (J₁ : ℝ) / (J : ℝ) ≤ 1 := by
                rw [div_le_one hJ_pos_r]; exact_mod_cast hJ₁_lt.le
              exact h1.trans (Real.self_le_rpow_of_le_one (by positivity) h2 hp_le1)
            rw [Real.div_rpow (Nat.cast_nonneg _) hJ_pos_r.le p, le_div_iff₀ (Real.rpow_pos_of_pos hJ_pos_r p)] at hratio
            have hA₁_ge : B * (J : ℝ) ^ p ≤ 510 * A₁ := by
              dsimp [A₁]; nlinarith
            calc
              A_tot ≤ (3 : ℝ) ^ ε * (B * (J : ℝ) ^ p) := hA_tot_le
              _ ≤ (3 : ℝ) ^ ε * (510 * A₁) := mul_le_mul_of_nonneg_left hA₁_ge h3eps_pos.le
              _ = 510 * (3 : ℝ) ^ ε * A₁ := by ring
          have hAf_share : A_tot ≤ 2 * (3 : ℝ) ^ ε * A_f := by
            have hratio : (1 : ℝ) / 2 ≤ ((J_f : ℝ) / (J : ℝ)) ^ p := by
              have h1 : (1 : ℝ) / 2 ≤ (J_f : ℝ) / (J : ℝ) := by
                rw [div_le_div_iff₀ (by norm_num) hJ_pos_r]; linarith
              have h2 : (J_f : ℝ) / (J : ℝ) ≤ 1 := by
                rw [div_le_one hJ_pos_r]; exact_mod_cast hJf_lt.le
              exact h1.trans (Real.self_le_rpow_of_le_one (by positivity) h2 hp_le1)
            rw [Real.div_rpow (Nat.cast_nonneg _) hJ_pos_r.le p, le_div_iff₀ (Real.rpow_pos_of_pos hJ_pos_r p)] at hratio
            have hAf_ge : B * (J : ℝ) ^ p ≤ 2 * A_f := by
              dsimp [A_f]; nlinarith
            calc
              A_tot ≤ (3 : ℝ) ^ ε * (B * (J : ℝ) ^ p) := hA_tot_le
              _ ≤ (3 : ℝ) ^ ε * (2 * A_f) := mul_le_mul_of_nonneg_left hAf_ge h3eps_pos.le
              _ = 2 * (3 : ℝ) ^ ε * A_f := by ring
          have hu₁_ge : 0.934 * A₁ ≤ u₁ := by
            have hA₁_nn : 0 ≤ A₁ := by positivity
            have hgap : A₁ - u₁ < δ₀ * A_tot := by linarith
            have hc1 := Constants.c1_ge hσ0 hσ_le
            have hδ₀_pos : 0 < δ₀ := by positivity
            have hbound : δ₀ * A_tot ≤ (δ₀ * 510 * (3 : ℝ) ^ ε) * A₁ := by
              calc
                δ₀ * A_tot ≤ δ₀ * (510 * (3 : ℝ) ^ ε * A₁) :=
                  mul_le_mul_of_nonneg_left hA₁_share hδ₀_pos.le
                _ = (δ₀ * 510 * (3 : ℝ) ^ ε) * A₁ := by ring
            dsimp [δ₀, ε] at hgap hbound
            nlinarith
          have hu_f_ge : 0.999 * A_f ≤ u_f := by
            have hAf_nn : 0 ≤ A_f := by positivity
            have hgap : A_f - u_f < δ₀ * A_tot := by linarith
            have hcf := Constants.cf_ge hσ0 hσ_le
            have hδ₀_pos : 0 < δ₀ := by positivity
            have hbound : δ₀ * A_tot ≤ (δ₀ * 2 * (3 : ℝ) ^ ε) * A_f := by
              calc
                δ₀ * A_tot ≤ δ₀ * (2 * (3 : ℝ) ^ ε * A_f) :=
                  mul_le_mul_of_nonneg_left hAf_share hδ₀_pos.le
                _ = (δ₀ * 2 * (3 : ℝ) ^ ε) * A_f := by ring
            dsimp [δ₀, ε] at hgap hbound
            nlinarith
          have hu₁_pos : 0 < u₁ := by
            have hA₁_pos : 0 < A₁ := mul_pos hB_pos
              (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < J₁)) _)
            linarith
          have hu₁_le_uf : u₁ ≤ u_f := by
            have hJ₁_le : (J₁ : ℝ) ≤ (J : ℝ) / 340 := by
              have hnat : 340 * J₁ ≤ J := by rw [hE₁_card]; exact Nat.mul_div_le J 340
              have hr : 340 * (J₁ : ℝ) ≤ (J : ℝ) := by exact_mod_cast hnat
              linarith
            have hA₁_ub : A₁ ≤ B * ((1 / 340 : ℝ) ^ p * (J : ℝ) ^ p) := by
              dsimp [A₁]
              rw [← Real.mul_rpow (by norm_num) hJ_pos_r.le]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) hp_pos.le) hB_pos.le
            have hAf_lb : B * ((1 / 2 : ℝ) ^ p * (J : ℝ) ^ p) ≤ A_f := by
              dsimp [A_f]
              rw [← Real.mul_rpow (by norm_num) hJ_pos_r.le]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le) hB_pos.le
            have h340 := Constants.one_div_340_rpow_lt hσ0 hσ_le
            have hJp_pos : 0 < (J : ℝ) ^ p := Real.rpow_pos_of_pos hJ_pos_r p
            nlinarith
          have hu_f_pos : 0 < u_f := hu₁_pos.trans_le hu₁_le_uf
          -- Separation operator `P = t ζ (z' - T)⁻¹` with `t = 9 ℓ`
          have hℓ_pos : 0 < ℓ := hs0.trans_le hℓ_ge_s
          set t := 9 * ℓ
          have ht_pos : 0 < t := by positivity
          set ζ := unitVec φ
          set z' : ℂ := ((1 + t : ℝ) : ℂ) * ζ
          have hz'_norm : ‖z'‖ = 1 + t := by
            dsimp [z', ζ]
            rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_unitVec, mul_one]
          have hz'_ext : 1 < ‖z'‖ := by rw [hz'_norm]; linarith
          have hz'_mem : z' ∈ resolventSet ℂ T := hfin.regular ⟨z', hz'_ext⟩
          set P : Y →L[ℂ] Y := ((t : ℂ) * ζ) • resolvent T z'
          have hP_norm : ‖P‖ ≤ K_val := by
            have hz' := (hfin.le ⟨z', hz'_ext⟩).trans hK
            change (‖z'‖ - 1) * ‖resolvent T z'‖ ≤ K_val at hz'
            rw [hz'_norm] at hz'
            dsimp [P, ζ]
            rw [norm_smul, norm_mul, Complex.norm_of_nonneg ht_pos.le, norm_unitVec, mul_one]
            linarith
          have hz'_sub_ζ : z' - ζ = (t : ℂ) * ζ := by
            dsimp [z']; push_cast; ring
          -- Near error bound: `‖P w₁ - w₁‖ ≤ (1 / 5) A₁ + (4 / 15) K_val`
          have hnear_err : ‖P w₁ - w₁‖ ≤ (1 / 5 : ℝ) * A₁ + (4 / 15 : ℝ) * K_val := by
            have hnear_pt : ∀ θ ∈ E₁,
                let z := ((1 + s : ℝ) : ℂ) * unitVec θ
                (15 / 2 : ℝ) * ℓ ≤ ‖z' - z‖ ∧
                ‖((t : ℂ) * ζ) / (z' - z) - 1‖ ≤ 1 / 5 :=
              fun θ hθ => near_point_est hs0 hℓ_ge_s (hE₁_dist θ hθ)
            -- Rewrite `P w₁ - w₁` using Lemma 1
            let c₁ : Real.Angle → ℂ := fun θ =>
              ((t : ℂ) * ζ) / (z' - ((1 + s : ℝ) : ℂ) * unitVec θ) - 1
            let d₁ : Real.Angle → ℂ := fun θ =>
              (s : ℂ) / (z' - ((1 + s : ℝ) : ℂ) * unitVec θ)
            have hPw₁ : P w₁ - w₁ =
                (∑ θ ∈ E₁, scaledRes T s θ (c₁ θ • y θ)) -
                (∑ θ ∈ E₁, d₁ θ • P (y θ)) := by
              dsimp [w₁]
              rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun θ hθ => ?_
              set z := ((1 + s : ℝ) : ℂ) * unitVec θ
              have hgap := (hnear_pt θ hθ).1
              have hne : z ≠ z' := fun heq => by
                have : ‖z' - z‖ = 0 := by rw [heq, sub_self, norm_zero]
                linarith
              have hl1 := lemma1_resolvent_identity (s := s) (t := t) (ζ := ζ)
                (scaledRes_mem_resolventSet hfin hs0 θ) hz'_mem hne
              have happ : P (scaledRes T s θ (y θ)) =
                  (((t : ℂ) * ζ) / (z' - z)) • scaledRes T s θ (y θ) -
                  d₁ θ • P (y θ) := by
                have hmul_eq : P * scaledRes T s θ =
                    (((t : ℂ) * ζ) / (z' - z)) • scaledRes T s θ - d₁ θ • P := hl1
                have := congrArg (fun op : Y →L[ℂ] Y => op (y θ)) hmul_eq
                exact this
              rw [happ]
              dsimp [c₁]
              rw [map_smul, sub_smul, one_smul]
              abel
            rw [hPw₁]
            have hterm1 : ‖∑ θ ∈ E₁, scaledRes T s θ (c₁ θ • y θ)‖ ≤ (1 / 5 : ℝ) * A₁ := by
              have hscale : ∑ θ ∈ E₁, scaledRes T s θ (c₁ θ • y θ) =
                  ((1 / 5 : ℝ) : ℂ) • ∑ θ ∈ E₁, scaledRes T s θ (((5 : ℂ) * c₁ θ) • y θ) := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun θ _ => ?_
                rw [← map_smul, smul_smul]
                congr 2; push_cast; ring
              rw [hscale, norm_smul, Complex.norm_of_nonneg (by norm_num)]
              refine mul_le_mul_of_nonneg_left (hIH_E₁ (fun θ => ((5 : ℂ) * c₁ θ) • y θ) ?_) (by norm_num)
              intro θ hθ
              rw [norm_smul, norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num]
              have hc := (hnear_pt θ hθ).2
              have hyθ := hy θ (hE₁_sub hθ)
              have h1 : 5 * ‖c₁ θ‖ ≤ 1 := by dsimp [c₁]; linarith only [hc]
              calc
                5 * ‖c₁ θ‖ * ‖y θ‖ ≤ 1 * 1 := mul_le_mul h1 hyθ (norm_nonneg _) (by norm_num)
                _ = 1 := one_mul 1
            have hterm2 : ‖∑ θ ∈ E₁, d₁ θ • P (y θ)‖ ≤ (4 / 15 : ℝ) * K_val := by
              have hJ₁_bound : (J₁ : ℝ) * s ≤ 2 * ℓ := by
                have hℓ_ge' : s * ((J₁ : ℝ) - 1) ≤ ℓ := by rwa [← hE₁_card] at hℓ_ge
                linarith only [hℓ_ge', hℓ_ge_s]
              calc
                ‖∑ θ ∈ E₁, d₁ θ • P (y θ)‖
                    ≤ ∑ θ ∈ E₁, ‖d₁ θ • P (y θ)‖ := norm_sum_le _ _
                _ ≤ ∑ _θ ∈ E₁, (s / ((15 / 2 : ℝ) * ℓ)) * K_val := by
                    refine Finset.sum_le_sum fun θ hθ => ?_
                    rw [norm_smul]
                    have hd_le : ‖d₁ θ‖ ≤ s / ((15 / 2 : ℝ) * ℓ) := by
                      dsimp [d₁]
                      rw [norm_div, Complex.norm_of_nonneg hs0.le]
                      exact div_le_div_of_nonneg_left hs0.le (by positivity) (hnear_pt θ hθ).1
                    have hPy : ‖P (y θ)‖ ≤ K_val := by
                      calc
                        ‖P (y θ)‖ ≤ ‖P‖ * ‖y θ‖ := ContinuousLinearMap.le_opNorm _ _
                        _ ≤ K_val * 1 := mul_le_mul hP_norm (hy θ (hE₁_sub hθ)) (norm_nonneg _) hK_pos.le
                        _ = K_val := mul_one _
                    exact mul_le_mul hd_le hPy (norm_nonneg _) (by positivity)
                _ = (J₁ : ℝ) * ((s / ((15 / 2 : ℝ) * ℓ)) * K_val) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ = (((J₁ : ℝ) * s) / ((15 / 2 : ℝ) * ℓ)) * K_val := by ring
                _ ≤ ((2 * ℓ) / ((15 / 2 : ℝ) * ℓ)) * K_val := by gcongr
                _ = (4 / 15 : ℝ) * K_val := by field_simp [hℓ_pos.ne']; ring
            exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
          -- Far error bound: `‖P w_f‖ ≤ (1 / 5) A_f + (2 / 0.53) K_val log (1 + J / 84)`
          have hfar_err : ‖P w_f‖ ≤ (1 / 5 : ℝ) * A_f +
              (2 / 0.53 : ℝ) * Real.log (1 + (J : ℝ) / 84) * K_val := by
            have hfar_pt : ∀ θ ∈ E_f,
                let z := ((1 + s : ℝ) : ℂ) * unitVec θ
                (0.53 : ℝ) * angDist θ φ ≤ ‖z' - z‖ ∧
                ‖((t : ℂ) * ζ) / (z' - z)‖ ≤ 1 / 5 :=
              fun θ hθ => far_point_est hs0 hℓ_ge_s (hE_f_dist θ hθ)
            let c_f : Real.Angle → ℂ := fun θ =>
              ((t : ℂ) * ζ) / (z' - ((1 + s : ℝ) : ℂ) * unitVec θ)
            let d_f : Real.Angle → ℂ := fun θ =>
              (s : ℂ) / (z' - ((1 + s : ℝ) : ℂ) * unitVec θ)
            have hPwf : P w_f =
                (∑ θ ∈ E_f, scaledRes T s θ (c_f θ • y θ)) -
                (∑ θ ∈ E_f, d_f θ • P (y θ)) := by
              dsimp [w_f]
              rw [map_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun θ hθ => ?_
              set z := ((1 + s : ℝ) : ℂ) * unitVec θ
              have hd85 := hE_f_dist θ hθ
              have hgap := (hfar_pt θ hθ).1
              have hne : z ≠ z' := fun heq => by
                have : ‖z' - z‖ = 0 := by rw [heq, sub_self, norm_zero]
                linarith
              have hl1 := lemma1_resolvent_identity (s := s) (t := t) (ζ := ζ)
                (scaledRes_mem_resolventSet hfin hs0 θ) hz'_mem hne
              have hmul_eq : P * scaledRes T s θ =
                  c_f θ • scaledRes T s θ - d_f θ • P := hl1
              have happ : P (scaledRes T s θ (y θ)) =
                  c_f θ • scaledRes T s θ (y θ) - d_f θ • P (y θ) :=
                congrArg (fun op : Y →L[ℂ] Y => op (y θ)) hmul_eq
              rw [happ, ← map_smul]
            rw [hPwf]
            have hterm1 : ‖∑ θ ∈ E_f, scaledRes T s θ (c_f θ • y θ)‖ ≤ (1 / 5 : ℝ) * A_f := by
              have hscale : ∑ θ ∈ E_f, scaledRes T s θ (c_f θ • y θ) =
                  ((1 / 5 : ℝ) : ℂ) • ∑ θ ∈ E_f, scaledRes T s θ (((5 : ℂ) * c_f θ) • y θ) := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun θ _ => ?_
                rw [← map_smul, smul_smul]
                congr 2; push_cast; ring
              rw [hscale, norm_smul, Complex.norm_of_nonneg (by norm_num)]
              refine mul_le_mul_of_nonneg_left (hIH_Ef (fun θ => ((5 : ℂ) * c_f θ) • y θ) ?_) (by norm_num)
              intro θ hθ
              rw [norm_smul, norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num]
              have hc := (hfar_pt θ hθ).2
              have hyθ := hy θ (hE_f_sub hθ)
              have h1 : 5 * ‖c_f θ‖ ≤ 1 := by dsimp [c_f]; linarith only [hc]
              calc
                5 * ‖c_f θ‖ * ‖y θ‖ ≤ 1 * 1 := mul_le_mul h1 hyθ (norm_nonneg _) (by norm_num)
                _ = 1 := one_mul 1
            have hterm2 : ‖∑ θ ∈ E_f, d_f θ • P (y θ)‖ ≤
                (2 / 0.53 : ℝ) * Real.log (1 + (J : ℝ) / 84) * K_val := by
              have hharm := far_harmonic_sum_le hs0 (hsep.subset hE_f_sub) hJf_lt.le
                (fun θ hθ => by linarith [hE_f_dist θ hθ])
              calc
                ‖∑ θ ∈ E_f, d_f θ • P (y θ)‖
                    ≤ ∑ θ ∈ E_f, ‖d_f θ • P (y θ)‖ := norm_sum_le _ _
                _ ≤ ∑ θ ∈ E_f, (s / (0.53 * angDist θ φ)) * K_val := by
                    refine Finset.sum_le_sum fun θ hθ => ?_
                    rw [norm_smul]
                    have hd_pos : 0 < angDist θ φ := by linarith [hE_f_dist θ hθ]
                    have hd_le : ‖d_f θ‖ ≤ s / (0.53 * angDist θ φ) := by
                      dsimp [d_f]
                      rw [norm_div, Complex.norm_of_nonneg hs0.le]
                      exact div_le_div_of_nonneg_left hs0.le (by positivity) (hfar_pt θ hθ).1
                    have hPy : ‖P (y θ)‖ ≤ K_val := by
                      calc
                        ‖P (y θ)‖ ≤ ‖P‖ * ‖y θ‖ := ContinuousLinearMap.le_opNorm _ _
                        _ ≤ K_val * 1 := mul_le_mul hP_norm (hy θ (hE_f_sub hθ)) (norm_nonneg _) hK_pos.le
                        _ = K_val := mul_one _
                    exact mul_le_mul hd_le hPy (norm_nonneg _) (by positivity)
                _ = (K_val / 0.53) * ∑ θ ∈ E_f, s / angDist θ φ := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun θ _ => ?_
                    ring
                _ ≤ (K_val / 0.53) * (2 * Real.log (1 + (J : ℝ) / 84)) :=
                    mul_le_mul_of_nonneg_left hharm (by positivity)
                _ = (2 / 0.53 : ℝ) * Real.log (1 + (J : ℝ) / 84) * K_val := by ring
            exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
          -- Combine near and far errors to bound `Δ = ‖P w₁ - w₁‖ + τ ‖P w_f‖ < 0.46 u₁`
          set τ := u₁ / u_f
          have hτ_pos : 0 < τ := div_pos hu₁_pos hu_f_pos
          have hnear_u₁ : ‖P w₁ - w₁‖ ≤ (0.2 / 0.934 + 0.036) * u₁ := by
            have hA₁_u₁ : (1 / 5 : ℝ) * A₁ ≤ (0.2 / 0.934) * u₁ := by
              linarith only [hu₁_ge]
            have hrem1 : (4 / 15 : ℝ) * K_val ≤ 0.036 * u₁ := by
              have hnr := Constants.near_rem_le hσ0 hσ_le
              have h2p_le : (2 : ℝ) ^ p ≤ (J₁ : ℝ) ^ p :=
                Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hJ₁_ge2) hp_pos.le
              have hu₁_lb : 0.934 * 4 * (2 : ℝ) ^ p * K_val ≤ u₁ := by
                calc
                  0.934 * 4 * (2 : ℝ) ^ p * K_val
                      = 0.934 * (B * (2 : ℝ) ^ p) := by dsimp [B]; ring
                  _ ≤ 0.934 * A₁ := by
                      dsimp [A₁]; gcongr
                  _ ≤ u₁ := hu₁_ge
              have hden_pos : 0 < 0.934 * 4 * (2 : ℝ) ^ p := by positivity
              rw [div_le_iff₀ hden_pos] at hnr
              nlinarith only [hnr, hu₁_lb, hK_pos]
            linarith only [hnear_err, hA₁_u₁, hrem1]
          have hfar_uf : ‖P w_f‖ ≤ (0.2 / 0.999 + 0.007) * u_f := by
            have hAf_uf : (1 / 5 : ℝ) * A_f ≤ (0.2 / 0.999) * u_f := by
              linarith only [hu_f_ge]
            have hrem2 : (2 / 0.53 : ℝ) * Real.log (1 + (J : ℝ) / 84) * K_val ≤ 0.007 * u_f := by
              have hfr := Constants.far_rem_le hσ0 hσ_le hsmall
              have hJ2_le : ((J : ℝ) / 2) ^ p ≤ (J_f : ℝ) ^ p :=
                Real.rpow_le_rpow (by positivity) hEf_card hp_pos.le
              have huf_lb : 0.999 * 4 * ((J : ℝ) / 2) ^ p * K_val ≤ u_f := by
                calc
                  0.999 * 4 * ((J : ℝ) / 2) ^ p * K_val
                      = 0.999 * (B * ((J : ℝ) / 2) ^ p) := by dsimp [B]; ring
                  _ ≤ 0.999 * A_f := by dsimp [A_f]; gcongr
                  _ ≤ u_f := hu_f_ge
              have hden_pos : 0 < 0.999 * 4 * ((J : ℝ) / 2) ^ p := by positivity
              rw [div_le_iff₀ hden_pos] at hfr
              nlinarith only [hfr, huf_lb, hK_pos]
            linarith only [hfar_err, hAf_uf, hrem2]
          have hDelta : ‖P w₁ - w₁‖ + τ * ‖P w_f‖ < 0.46 * u₁ := by
            have hτuf : τ * u_f = u₁ := div_mul_cancel₀ u₁ hu_f_pos.ne'
            have hsum := Constants.delta_sum_lt
            have h2 : τ * ‖P w_f‖ ≤ (0.2 / 0.999 + 0.007) * u₁ := by
              calc
                τ * ‖P w_f‖ ≤ τ * ((0.2 / 0.999 + 0.007) * u_f) :=
                  mul_le_mul_of_nonneg_left hfar_uf hτ_pos.le
                _ = (0.2 / 0.999 + 0.007) * (τ * u_f) := by ring
                _ = (0.2 / 0.999 + 0.007) * u₁ := by rw [hτuf]
            nlinarith only [hnear_u₁, h2, hsum, hu₁_pos]
          -- Deduce separation (3.3): `27 / (50 K) ≤ ‖u₁⁻¹ • w₁ - u_f⁻¹ • w_f‖`
          have hsep_vec : 27 / (50 * K_val) ≤ ‖(u₁⁻¹ : ℝ) • w₁ - (u_f⁻¹ : ℝ) • w_f‖ := by
            have hPw_lb : 0.54 * u₁ ≤ ‖P (w₁ - τ • w_f)‖ := by
              have hident : P (w₁ - τ • w_f) = w₁ + ((P w₁ - w₁) - τ • P w_f) := by
                rw [map_sub, P.map_smul_of_tower]; abel
              rw [hident]
              have hrev := norm_sub_norm_le w₁ (-((P w₁ - w₁) - τ • P w_f))
              rw [sub_neg_eq_add, norm_neg] at hrev
              have herr : ‖(P w₁ - w₁) - τ • P w_f‖ ≤ ‖P w₁ - w₁‖ + τ * ‖P w_f‖ := by
                refine (norm_sub_le _ _).trans_eq ?_
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos]
              dsimp [u₁] at hDelta ⊢
              linarith only [hrev, herr, hDelta]
            have hPw_ub : ‖P (w₁ - τ • w_f)‖ ≤ K_val * ‖w₁ - τ • w_f‖ :=
              (P.le_opNorm _).trans (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _))
            have hrescale : w₁ - τ • w_f = u₁ • ((u₁⁻¹ : ℝ) • w₁ - (u_f⁻¹ : ℝ) • w_f) := by
              rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hu₁_pos.ne', one_smul]
              congr 2
            have hnorm_res : ‖w₁ - τ • w_f‖ = u₁ * ‖(u₁⁻¹ : ℝ) • w₁ - (u_f⁻¹ : ℝ) • w_f‖ := by
              rw [hrescale, norm_smul, Real.norm_eq_abs, abs_of_pos hu₁_pos]
            rw [hnorm_res] at hPw_ub
            have hKu_pos : 0 < K_val * u₁ := mul_pos hK_pos hu₁_pos
            rw [div_le_iff₀ (by positivity : 0 < 50 * K_val)]
            nlinarith
          -- Apply uniform convexity gain!
          have hgain := convexity_sum_bound hconv hu₁_pos hu₁_le_uf hsep_vec
          have hW_gain : ‖W‖ ≤ A_tot - 2 * σ * u₁ := by
            have hW_re : W = (w₁ + w_f) + w_M := by rw [hW_eq]; abel
            rw [hW_re]
            have h1 := norm_add_le (w₁ + w_f) w_M
            dsimp [A_tot, u₁, u_M, u_f] at hgain hu₁_le hu_M_le hu_f_le ⊢
            linarith
          -- Contradiction: `2 σ u₁ < δ₀ A_tot` vs `2 u₁ > A_tot / 288`
          have hcontra1 : 2 * u₁ < A_tot / 288 := by
            have : 2 * σ * u₁ < (σ / 288) * A_tot := by dsimp [δ₀] at hW_gt; linarith
            nlinarith
          have hcontra2 : A_tot / 288 < 2 * u₁ := by
            have hgg := Constants.gain_gt hσ0 hσ_le
            have h1 : A_tot / (510 * (3 : ℝ) ^ ε) ≤ A₁ := by
              rw [div_le_iff₀ (by positivity)]; linarith
            have h2 : (2 * 0.934 / (510 * (3 : ℝ) ^ ε)) * A_tot ≤ 2 * u₁ := by
              have h2a : 2 * 0.934 * (A_tot / (510 * (3 : ℝ) ^ ε)) ≤ 2 * 0.934 * A₁ :=
                mul_le_mul_of_nonneg_left h1 (by norm_num)
              have h2b : (2 * 0.934 / (510 * (3 : ℝ) ^ ε)) * A_tot =
                  2 * 0.934 * (A_tot / (510 * (3 : ℝ) ^ ε)) := by ring
              rw [h2b]
              linarith only [h2a, hu₁_ge]
            have h3 : (1 / 288 : ℝ) * A_tot < (2 * 0.934 / (510 * (3 : ℝ) ^ ε)) * A_tot :=
              mul_lt_mul_of_pos_right hgg hA_tot_pos
            linarith
          linarith

/-- Duality corollary (Case B: `X*` uniformly convex):
for any `‖x‖ ≤ 1`, `∑_{θ ∈ E} ‖s (z_θ - A)⁻¹ x‖ ≤ 4 K J^{1 - σ / 317}`. -/
theorem dual_separated_sum_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →L[ℂ] X} {K_val σ : ℝ}
    (hfin : FiniteK A) (hK : K A ≤ K_val) (hK1 : 1 ≤ K_val)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / 27)
    (hconv : HasModulusOfConvexity (StrongDual ℂ X) (27 / (50 * K_val)) σ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {J : ℕ} (hJ1 : 1 ≤ J) {E : Finset Real.Angle} (hsep : IsSeparated s E) (hEcard : E.card ≤ J)
    {x : X} (hx : ‖x‖ ≤ 1) :
    ∑ θ ∈ E, ‖scaledRes A s θ x‖ ≤ 4 * K_val * (J : ℝ) ^ (1 - σ / 317) := by
  classical
  obtain ⟨hfinD, hKD⟩ := hfin.dualOp
  -- For each `θ ∈ E`, choose `y θ ∈ StrongDual ℂ X` with `‖y θ‖ ≤ 1` and `y θ (v_θ x) = ‖v_θ x‖`
  have hex : ∀ θ : Real.Angle, ∃ g : StrongDual ℂ X,
      ‖g‖ ≤ 1 ∧ g (scaledRes A s θ x) = (‖scaledRes A s θ x‖ : ℂ) := by
    intro θ
    by_cases hv : scaledRes A s θ x = 0
    · exact ⟨0, by simp, by simp [hv]⟩
    · obtain ⟨g, hg1, hgv⟩ := exists_dual_vector ℂ (scaledRes A s θ x) (norm_ne_zero_iff.mpr hv)
      exact ⟨g, hg1.le, hgv⟩
  choose y hy_norm hy_eq using hex
  have hsum_eq : ((∑ θ ∈ E, ‖scaledRes A s θ x‖ : ℝ) : ℂ) =
      (∑ θ ∈ E, scaledRes (dualOp A) s θ (y θ)) x := by
    have happ := map_sum (ContinuousLinearMap.apply ℂ ℂ x) (fun θ => scaledRes (dualOp A) s θ (y θ)) E
    simp only [ContinuousLinearMap.apply_apply] at happ
    rw [happ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    have hres_eq : scaledRes (dualOp A) s θ = dualOp (scaledRes A s θ) := by
      unfold scaledRes
      rw [dualOp_smul, (resolvent_dualOp (scaledRes_mem_resolventSet hfin hs0 θ)).2]
    rw [hres_eq, dualOp_apply, hy_eq θ]
  have hle_norm : ∑ θ ∈ E, ‖scaledRes A s θ x‖ ≤ ‖∑ θ ∈ E, scaledRes (dualOp A) s θ (y θ)‖ := by
    have h1 : ∑ θ ∈ E, ‖scaledRes A s θ x‖ = ‖((∑ θ ∈ E, ‖scaledRes A s θ x‖ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    rw [h1, hsum_eq]
    calc
      ‖(∑ θ ∈ E, scaledRes (dualOp A) s θ (y θ)) x‖
          ≤ ‖∑ θ ∈ E, scaledRes (dualOp A) s θ (y θ)‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖∑ θ ∈ E, scaledRes (dualOp A) s θ (y θ)‖ * 1 :=
            mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖∑ θ ∈ E, scaledRes (dualOp A) s θ (y θ)‖ := mul_one _
  exact hle_norm.trans (separated_sum_bound hfinD (hKD.trans hK) hK1 hσ0 hσ_le hconv hs0 hs1
    J hJ1 E hsep hEcard y (fun θ _ => hy_norm θ))

/-- Duality corollary (Case A: `X` itself uniformly convex, NO reflexivity needed!):
for any `y ∈ StrongDual ℂ X` with `‖y‖ ≤ 1`,
`∑_{θ ∈ E} ‖s (z_θ - A')⁻¹ y‖ ≤ 4 K J^{1 - σ / 317}`. -/
theorem primal_separated_sum_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →L[ℂ] X} {K_val σ : ℝ}
    (hfin : FiniteK A) (hK : K A ≤ K_val) (hK1 : 1 ≤ K_val)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / 27)
    (hconv : HasModulusOfConvexity X (27 / (50 * K_val)) σ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {J : ℕ} (hJ1 : 1 ≤ J) {E : Finset Real.Angle} (hsep : IsSeparated s E) (hEcard : E.card ≤ J)
    {y : StrongDual ℂ X} (hy : ‖y‖ ≤ 1) :
    ∑ θ ∈ E, ‖scaledRes (dualOp A) s θ y‖ ≤ 4 * K_val * (J : ℝ) ^ (1 - σ / 317) := by
  classical
  -- Show the bound holds up to `+ δ` for every `δ > 0`, then let `δ → 0`.
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set η := δ / ((E.card : ℝ) + 1)
  have hη : 0 < η := by positivity
  have hres_eq : ∀ θ : Real.Angle, scaledRes (dualOp A) s θ = dualOp (scaledRes A s θ) := by
    intro θ
    unfold scaledRes
    rw [dualOp_smul, (resolvent_dualOp (scaledRes_mem_resolventSet hfin hs0 θ)).2]
  -- For each `θ`, pick `x θ : X` with `‖x θ‖ ≤ 1` and `‖v_θ' y‖ - η ≤ (y (v_θ (x θ))).re`
  have hex : ∀ θ : Real.Angle, ∃ x : X,
      ‖x‖ ≤ 1 ∧ ‖scaledRes (dualOp A) s θ y‖ - η ≤ (y (scaledRes A s θ x)).re := by
    intro θ
    set g : StrongDual ℂ X := scaledRes (dualOp A) s θ y
    have hlt : ‖g‖ - η < ‖g‖ := by linarith
    by_cases hg0 : ‖g‖ - η ≤ 0
    · exact ⟨0, by simp, by simpa using hg0⟩
    · push Not at hg0
      -- By definition of opNorm, there exists `u : X` with `‖u‖ ≤ 1` and `‖g‖ - η < ‖g u‖`
      have hex_u : ∃ u : X, ‖u‖ ≤ 1 ∧ ‖g‖ - η < ‖g u‖ := by
        by_contra hno
        push Not at hno
        have hle : ‖g‖ ≤ ‖g‖ - η :=
          ContinuousLinearMap.opNorm_le_bound g hg0.le fun v => by
            by_cases hv : v = 0
            · simp [hv]
            · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
              have hu := hno (((‖v‖⁻¹ : ℝ) : ℂ) • v) (by
                rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hvn.le),
                  inv_mul_cancel₀ hvn.ne'])
              rw [map_smul, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hvn.le),
                inv_mul_le_iff₀ hvn] at hu
              linarith
        linarith
      obtain ⟨u, hu1, hgu⟩ := hex_u
      have hgu_pos : 0 < ‖g u‖ := hg0.trans hgu
      have hgu_ne : g u ≠ 0 := norm_pos_iff.mp hgu_pos
      set c : ℂ := starRingEnd ℂ (g u) / (‖g u‖ : ℂ)
      have hc_norm : ‖c‖ = 1 := by
        dsimp [c]
        rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hgu_pos.le,
          div_self hgu_pos.ne']
      refine ⟨c • u, ?_, ?_⟩
      · rw [norm_smul, hc_norm, one_mul]; exact hu1
      · have hval : y (scaledRes A s θ (c • u)) = c * g u := by
          rw [map_smul, map_smul, smul_eq_mul]
          congr 1
          change y (scaledRes A s θ u) = scaledRes (dualOp A) s θ y u
          rw [hres_eq θ, dualOp_apply]
        rw [hval]
        have hre : (c * g u).re = ‖g u‖ := by
          dsimp [c]
          rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
            mul_div_cancel_right₀ _ (by exact_mod_cast hgu_pos.ne'), Complex.ofReal_re]
        rw [hre]
        exact hgu.le
  choose x hx_norm hx_re using hex
  have hsum_le : ∑ θ ∈ E, (‖scaledRes (dualOp A) s θ y‖ - η) ≤
      4 * K_val * (J : ℝ) ^ (1 - σ / 317) := by
    calc
      ∑ θ ∈ E, (‖scaledRes (dualOp A) s θ y‖ - η)
          ≤ ∑ θ ∈ E, (y (scaledRes A s θ (x θ))).re := Finset.sum_le_sum fun θ _ => hx_re θ
      _ = (y (∑ θ ∈ E, scaledRes A s θ (x θ))).re := by
          rw [map_sum, Complex.re_sum]
      _ ≤ ‖y (∑ θ ∈ E, scaledRes A s θ (x θ))‖ := Complex.re_le_norm _
      _ ≤ ‖y‖ * ‖∑ θ ∈ E, scaledRes A s θ (x θ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖∑ θ ∈ E, scaledRes A s θ (x θ)‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ = ‖∑ θ ∈ E, scaledRes A s θ (x θ)‖ := one_mul _
      _ ≤ 4 * K_val * (J : ℝ) ^ (1 - σ / 317) :=
          separated_sum_bound hfin hK hK1 hσ0 hσ_le hconv hs0 hs1 J hJ1 E hsep hEcard x
            (fun θ _ => hx_norm θ)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hη_mul : (E.card : ℝ) * η ≤ δ := by
    dsimp [η]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) E.card]
  linarith

end Nikolski
