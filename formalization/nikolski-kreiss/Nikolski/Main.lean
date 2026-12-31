import Nikolski.Base
import Nikolski.Constants
import Nikolski.Convexity
import Nikolski.Circle
import Nikolski.Prop2
import Nikolski.Fourier
import Nikolski.Variation
import Nikolski.KEqOne

/-!
# Main Exported Theorems: Nikolski Sublinear Dimension Growth (Track 3A)

Assembles Sections 1-5 to prove all exported theorems with pointwise `∀ n : ℕ` bounds:
- `nikolski_theorem_2` and `nikolski_theorem_2_finrank` (uniformly convex norms & duals)
- `nikolski_theorem_1` (finite-dimensional Hilbert / Euclidean norm)
- `nikolski_corollary_3a` (algebraic operators on infinite-dimensional Hilbert spaces)
- `nikolski_corollary_3b` and `nikolski_corollary_3b_hilbert` (power index bound in any dimension)
- `nikolski_corollary_3c` and `nikolski_corollary_3c_hilbert` (continuous-time semigroup)
- `nikolski_k_eq_one` (re-exported from `Nikolski.KEqOne`)
-/

noncomputable section

namespace Nikolski

open Real MeasureTheory intervalIntegral
open scoped Classical

section ScalarAssembly

/-- Core Section 4 assembly: given a separated resolvent sum bound `4 K J^p` and an occupied-arc
cardinality cap `≤ J`, recover the scalar power bound `‖φ ((T^n) u)‖ ≤ 13 e K^2 J^p`. -/
theorem scalar_power_bound_of_sep
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {T : Z →L[ℂ] Z} {K_val σ : ℝ} {n J : ℕ}
    (hfin : FiniteK T) (hK : K T ≤ K_val) (hK1 : 1 ≤ K_val)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / 27) (hJ1 : 1 ≤ J)
    {u : Z} {φ : StrongDual ℂ Z} (hφ : ‖φ‖ ≤ 1)
    (hsep : ∀ E : Finset Real.Angle, IsSeparated (1 / ((n : ℝ) + 1)) E → E.card ≤ J →
      ∑ θ ∈ E, ‖scaledRes T (1 / ((n : ℝ) + 1)) θ u‖ ≤ 4 * K_val * (J : ℝ) ^ (1 - σ / 317))
    (hocc : ∀ α : ℝ,
      let s := 1 / ((n : ℝ) + 1)
      let Q := Nat.floor (2 * π / s)
      let L := 2 * π / (Q : ℝ)
      let u' := fun θ => (Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s u φ θ).re
      let Zq := fun q : Fin Q => {θ ∈ Set.Ico ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) | u' θ = 0}
      (∀ θ, u' θ = 0) ∨ (Finset.univ.filter (fun q : Fin Q => (Zq q).Nonempty)).card ≤ J) :
    ‖φ ((T ^ n) u)‖ ≤ 13 * Real.exp 1 * K_val ^ 2 * (J : ℝ) ^ (1 - σ / 317) := by
  classical
  set p := 1 - σ / 317
  set s : ℝ := 1 / ((n : ℝ) + 1)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    dsimp [s]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_inv : s⁻¹ = (n : ℝ) + 1 := by dsimp [s]; field_simp
  set Q : ℕ := Nat.floor (2 * π / s)
  have h2pi_div_ge : 6 ≤ 2 * π / s := by
    have hpi : 3.1415 < π := Real.pi_gt_d4
    rw [le_div_iff₀ hs0]
    nlinarith
  have hQ6 : 6 ≤ Q := Nat.le_floor h2pi_div_ge
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  set L : ℝ := 2 * π / (Q : ℝ)
  have hL_ge_s : s ≤ L := by
    dsimp [L]
    rw [le_div_iff₀ hQ_pos]
    have hfl : (Q : ℝ) ≤ 2 * π / s := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hs0] at hfl
    linarith
  have hL_le_76s : L ≤ (7 / 6 : ℝ) * s := by
    dsimp [L]
    have hfl : 2 * π / s < (Q : ℝ) + 1 := Nat.lt_floor_add_one (2 * π / s)
    rw [div_lt_iff₀ hs0] at hfl
    have hQ6r : (6 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ6
    rw [div_le_iff₀ hQ_pos]
    nlinarith
  -- Uniform bound on the radial resolvent norm `r(θ) = ‖resolvent T ((1 + s) e^{i θ}) u‖`
  let r : ℝ → ℝ := fun θ =>
    ‖resolvent T (((1 + s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) u‖
  have hr_cont : Continuous r := by
    let z : ℝ → ℂ := fun θ => ((1 + s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_cont : Continuous z :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hres_cont : Continuous (fun θ => resolvent T (z θ)) := by
      refine continuous_iff_continuousAt.mpr fun θ => ?_
      have hnorm : 1 < ‖z θ‖ := by
        dsimp [z]
        rw [norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith
      have hmem : z θ ∈ resolventSet ℂ T := hfin.regular ⟨z θ, hnorm⟩
      exact (hasDerivAt_resolvent_const_left hmem).continuousAt.comp hz_cont.continuousAt
    exact ((ContinuousLinearMap.apply ℂ Z u).continuous.comp hres_cont).norm
  have hr_per : Function.Periodic r (2 * π) := by
    intro θ
    dsimp [r]
    have hexp : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hr_nn : ∀ θ, 0 ≤ r θ := fun _ => norm_nonneg _
  have hr_sep : ∀ E : Finset Real.Angle, IsSeparated s E → E.card ≤ J →
      ∑ θ ∈ E, r θ.toReal ≤ 4 * K_val * (J : ℝ) ^ p * ((n : ℝ) + 1) := by
    intro E hE_sep hE_card
    have hterm : ∀ θ : Real.Angle, r θ.toReal = s⁻¹ * ‖scaledRes T s θ u‖ := by
      intro θ
      change r θ.toReal = s⁻¹ * ‖(s : ℂ) • resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) u‖
      dsimp [r, unitVec]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
    simp_rw [hterm]
    rw [← Finset.mul_sum, hs_inv]
    have h1 := hsep E hE_sep hE_card
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  set C_lip : ℝ := (1 + s) * K_val / s
  have hC_nn : 0 ≤ C_lip := by dsimp [C_lip]; positivity
  have hLC2 : L * C_lip + 2 ≤ (13 / 3 : ℝ) * K_val := by
    have h1 : L * C_lip = (L / s) * (1 + s) * K_val := by dsimp [C_lip]; field_simp [hs0.ne']
    have h2 : L / s ≤ 7 / 6 := (div_le_iff₀ hs0).mpr hL_le_76s
    have h3 : (L / s) * (1 + s) ≤ 7 / 3 := by
      have : 1 + s ≤ 2 := by linarith
      nlinarith [div_nonneg (by positivity : 0 ≤ L) hs0.le]
    rw [h1]
    nlinarith
  -- Uniform bound `∫_0^{2π} |u_α'(θ)| dθ ≤ 52 K^2 J^p (n + 1)` for every `α : ℝ`
  set M_tv : ℝ := 52 * K_val ^ 2 * (J : ℝ) ^ p * ((n : ℝ) + 1)
  have hM_tv_nn : 0 ≤ M_tv := by dsimp [M_tv]; positivity
  have hproj_bound : ∀ α : ℝ,
      ∫ θ in (0 : ℝ)..2 * π,
        |(Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s u φ θ).re| ≤ M_tv := by
    intro α
    let u_α : ℝ → ℝ := fun θ =>
      (Complex.exp (-(α : ℂ) * Complex.I) * scalarRes T s u φ θ).re
    let u'_α : ℝ → ℝ := fun θ =>
      (Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s u φ θ).re
    rcases hocc α with hzero | hcard
    · dsimp only at hzero
      have hzero' : ∀ θ, |u'_α θ| = 0 := fun θ => by
        dsimp [u'_α]; rw [hzero θ, abs_zero]
      have : ∫ θ in (0 : ℝ)..2 * π, |u'_α θ| = 0 := by
        simp_rw [hzero']; simp
      exact this.le.trans hM_tv_nn
    · have hderiv : ∀ θ, HasDerivAt u_α (u'_α θ) θ := by
        intro θ
        have hmul := (hasDerivAt_scalarRes hfin hs0 u φ θ).const_mul (Complex.exp (-(α : ℂ) * Complex.I))
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hmul
      have hcont_u' : Continuous u'_α :=
        Complex.continuous_re.comp (continuous_const.mul (continuous_scalarResDeriv hfin hs0 u φ))
      have hper_u : Function.Periodic u_α (2 * π) := fun θ => by
        dsimp [u_α]; rw [scalarRes_periodic T s u φ θ]
      have hper_u' : Function.Periodic u'_α (2 * π) := fun θ => by
        dsimp [u'_α]; rw [scalarResDeriv_periodic T s u φ θ]
      have hu_le : ∀ θ, |u_α θ| ≤ r θ := by
        intro θ
        dsimp [u_α]
        have h1 : |(Complex.exp (-(α : ℂ) * Complex.I) * scalarRes T s u φ θ).re| ≤
            ‖Complex.exp (-(α : ℂ) * Complex.I) * scalarRes T s u φ θ‖ := Complex.abs_re_le_norm _
        rw [norm_mul, show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul] at h1
        exact h1.trans (norm_scalarRes_le T s u hφ θ)
      have hu'_le : ∀ θ, |u'_α θ| ≤ C_lip * r θ := by
        intro θ
        dsimp [u'_α]
        have h1 : |(Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s u φ θ).re| ≤
            ‖Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s u φ θ‖ := Complex.abs_re_le_norm _
        rw [norm_mul, show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul] at h1
        exact h1.trans (norm_scalarResDeriv_le hfin hK hs0 u hφ θ)
      have hvar := occupied_arc_variation_bound hQ1 hC_nn hderiv hcont_u' hper_u hper_u'
        hr_cont hr_nn hu_le hu'_le
      dsimp only at hvar
      let rArc : Fin Q → ℝ := fun q =>
        sSup (r '' Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L))
      have hrArc_nn : ∀ q : Fin Q, 0 ≤ rArc q := by
        intro q
        have hL_pos : 0 < L := by dsimp [L]; positivity
        exact (hr_nn ((q.val : ℝ) * L)).trans
          (le_csSup (isCompact_Icc.image hr_cont).bddAbove ⟨(q.val : ℝ) * L, ⟨le_rfl, by linarith⟩, rfl⟩)
      have hthree := sum_rArc_le_three_times hQ6 hs0 hL_ge_s (by positivity)
        hr_cont hr_per hr_sep hcard
      dsimp only at hthree
      calc
        ∫ θ in (0 : ℝ)..2 * π, |u'_α θ|
            ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin Q =>
                ({θ ∈ Set.Ico ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) | u'_α θ = 0}).Nonempty),
                (L * C_lip + 2) * rArc q := hvar
        _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin Q =>
                ({θ ∈ Set.Ico ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) | u'_α θ = 0}).Nonempty),
                ((13 / 3 : ℝ) * K_val) * rArc q :=
              Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right hLC2 (hrArc_nn q)
        _ = ((13 / 3 : ℝ) * K_val) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin Q =>
                ({θ ∈ Set.Ico ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) | u'_α θ = 0}).Nonempty),
                rArc q := (Finset.mul_sum _ _ _).symm
        _ ≤ ((13 / 3 : ℝ) * K_val) * (3 * (4 * K_val * (J : ℝ) ^ p * ((n : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hthree (by positivity)
        _ = M_tv := by dsimp [M_tv]; ring
  -- Combine with (4.2) and (4.1)
  have hnorm_int : ∫ θ in (0 : ℝ)..2 * π, ‖scalarResDeriv T s u φ θ‖ ≤ (π / 2) * M_tv := by
    rw [integral_norm_eq_quarter_projection (continuous_scalarResDeriv hfin hs0 u φ)]
    have hcont_outer : Continuous (fun α : ℝ =>
        ∫ θ in (0 : ℝ)..2 * π, |(Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s u φ θ).re|) := by
      have hF : Continuous (fun p : ℝ × ℝ =>
          |(Complex.exp (-(p.1 : ℂ) * Complex.I) * scalarResDeriv T s u φ p.2).re|) :=
        (Complex.continuous_re.comp
          ((Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp continuous_fst).neg).mul continuous_const)).mul
            ((continuous_scalarResDeriv hfin hs0 u φ).comp continuous_snd))).abs
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 (2 * π)
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * π)
      (hcont_outer.intervalIntegrable 0 (2 * π)) intervalIntegrable_const
      (fun α _ => hproj_bound α)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    linarith
  have h41 := fourier_deriv_bound hfin hs0 n u φ
  have hexp := Constants.one_add_inv_pow_le_exp n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, ‖scalarResDeriv T s u φ θ‖ :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
  have hterm_nn : 0 ≤ (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖scalarResDeriv T s u φ θ‖ :=
    mul_nonneg (by positivity) hint_nn
  calc
    ‖φ ((T ^ n) u)‖
        ≤ ((1 + s) ^ (n + 1) / ((n : ℝ) + 1)) *
            ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖scalarResDeriv T s u φ θ‖) := h41
    _ ≤ (Real.exp 1 / ((n : ℝ) + 1)) * ((1 / (2 * π)) * ((π / 2) * M_tv)) := by
          exact mul_le_mul (div_le_div_of_nonneg_right hexp hn1_pos.le)
            (mul_le_mul_of_nonneg_left hnorm_int (by positivity)) hterm_nn (by positivity)
    _ = 13 * Real.exp 1 * K_val ^ 2 * (J : ℝ) ^ p := by
          dsimp [M_tv]
          field_simp [hn1_pos.ne', Real.pi_pos.ne']
          ring

/-- Recover operator norm bound `‖A^n‖ ≤ M` from scalar bounds `∀ ‖x‖ ≤ 1, ‖y‖ ≤ 1, ‖y (A^n x)‖ ≤ M`. -/
private theorem opNorm_le_of_dual_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : X, ‖x‖ ≤ 1 → ∀ y : StrongDual ℂ X, ‖y‖ ≤ 1 → ‖y (T x)‖ ≤ M) :
    ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound T hM fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
    have hc : ‖c‖ = ‖x‖⁻¹ := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)]
    set u : X := c • x
    have hu_norm : ‖u‖ ≤ 1 := by
      dsimp [u]
      rw [norm_smul, hc, inv_mul_cancel₀ hx_pos.ne']
    have hTu : ‖T u‖ ≤ M := by
      by_cases hTu0 : T u = 0
      · rw [hTu0, norm_zero]; exact hM
      · obtain ⟨y, hy1, hy_eq⟩ := exists_dual_vector ℂ (T u) (norm_ne_zero_iff.mpr hTu0)
        have h1 := h u hu_norm y hy1.le
        simpa [hy_eq] using h1
    have hscale : ‖T u‖ = ‖x‖⁻¹ * ‖T x‖ := by
      dsimp [u]
      rw [T.map_smul c x, norm_smul, hc]
    rw [hscale, inv_mul_le_iff₀ hx_pos] at hTu
    linarith

end ScalarAssembly

section MainTheorems

/-- **Theorem 2 (Uniformly convex norms and duals):**
Let `X` be a complex Banach space such that either `X` or its dual `X*` has modulus of convexity
`σ ∈ (0, 1/27]` at separation `27 / (50 K)`. For any `A : X →L[ℂ] X` with `FiniteK A`, `K A ≤ K`,
and a nonzero annihilating polynomial of degree at most `m ≥ 1`,
`∀ n : ℕ, ‖A ^ n‖ ≤ 142 * K ^ 2 * m ^ (1 - σ / 317)`. -/
theorem nikolski_theorem_2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : X →L[ℂ] X} {K_val σ : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hfin : FiniteK A) (hK : K A ≤ K_val)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / 27)
    (hconv : HasModulusOfConvexity X (27 / (50 * K_val)) σ ∨
             HasModulusOfConvexity (StrongDual ℂ X) (27 / (50 * K_val)) σ)
    (hann : Annihilated A m) :
    ∀ n : ℕ, ‖A ^ n‖ ≤ 142 * K_val ^ 2 * (m : ℝ) ^ (1 - σ / 317) := by
  intro n
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have hzero : A ^ n = 0 := by ext x; exact Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  · have hK1 : 1 ≤ K_val := hfin.one_le_K.trans hK
    set p := 1 - σ / 317
    have hp0 : 0 < p := by dsimp [p]; linarith
    have hp1 : p ≤ 1 := by dsimp [p]; linarith
    have h4m_rpow : ((4 * m : ℕ) : ℝ) ^ p ≤ 4 * (m : ℝ) ^ p := by
      push_cast
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
      have h4 : (4 : ℝ) ^ p ≤ 4 := by
        calc
          (4 : ℝ) ^ p ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
          _ = 4 := Real.rpow_one 4
      exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (Nat.cast_nonneg m) p)
    have hconst : 13 * Real.exp 1 * K_val ^ 2 * ((4 * m : ℕ) : ℝ) ^ p ≤
        142 * K_val ^ 2 * (m : ℝ) ^ p := by
      have h142 := Constants.const_142
      calc
        13 * Real.exp 1 * K_val ^ 2 * ((4 * m : ℕ) : ℝ) ^ p
            ≤ 13 * Real.exp 1 * K_val ^ 2 * (4 * (m : ℝ) ^ p) := by gcongr
        _ = (52 * Real.exp 1) * (K_val ^ 2 * (m : ℝ) ^ p) := by ring
        _ ≤ 142 * (K_val ^ 2 * (m : ℝ) ^ p) := by gcongr
        _ = 142 * K_val ^ 2 * (m : ℝ) ^ p := by ring
    refine opNorm_le_of_dual_bound (by positivity) fun x hx y hy => ?_
    have hs0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hs1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hQ1 : 1 ≤ Nat.floor (2 * π / (1 / ((n : ℝ) + 1))) := by
      refine Nat.le_floor ?_
      rw [Nat.cast_one, le_div_iff₀ hs0]
      nlinarith [Real.pi_gt_d4]
    rcases hconv with hX | hXstar
    · -- Case A: `X` itself is uniformly convex -> pass to `dualOp A` on `StrongDual ℂ X`
      obtain ⟨hfinD, hKD⟩ := hfin.dualOp
      have hannD : Annihilated (dualOp A) m := hann.dualOp
      have hval : y ((A ^ n) x) = evalDual x (((dualOp A) ^ n) y) := by
        rw [← dualOp_pow, evalDual_apply, dualOp_apply]
      rw [hval]
      have hbound := scalar_power_bound_of_sep hfinD (hKD.trans hK) hK1 hσ0 hσ_le
        (by omega : 1 ≤ 4 * m) (norm_evalDual_le x |>.trans hx)
        (fun E hE_sep hE_card => primal_separated_sum_bound hfin hK hK1 hσ0 hσ_le hX
          hs0 hs1 (by omega : 1 ≤ 4 * m) hE_sep hE_card hy)
        (fun α => critical_points_occ_le hfinD hannD hm hQ1 hs0 y (evalDual x) α)
      exact hbound.trans hconst
    · -- Case B: `StrongDual ℂ X` is uniformly convex -> apply directly on `X`
      have hbound := scalar_power_bound_of_sep hfin hK hK1 hσ0 hσ_le
        (by omega : 1 ≤ 4 * m) hy
        (fun E hE_sep hE_card => dual_separated_sum_bound hfin hK hK1 hσ0 hσ_le hXstar
          hs0 hs1 (by omega : 1 ≤ 4 * m) hE_sep hE_card hx)
        (fun α => critical_points_occ_le hfin hann hm hQ1 hs0 x y α)
      exact hbound.trans hconst

/-- Finite-dimensional specialization of Theorem 2 with `m = Module.finrank ℂ X = N`. -/
theorem nikolski_theorem_2_finrank
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {N : ℕ} (hN : 1 ≤ N) (hdim : Module.finrank ℂ X = N)
    {A : X →L[ℂ] X} {K_val σ : ℝ}
    (hfin : FiniteK A) (hK : K A ≤ K_val)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / 27)
    (hconv : HasModulusOfConvexity X (27 / (50 * K_val)) σ ∨
             HasModulusOfConvexity (StrongDual ℂ X) (27 / (50 * K_val)) σ) :
    ∀ n : ℕ, ‖A ^ n‖ ≤ 142 * K_val ^ 2 * (N : ℝ) ^ (1 - σ / 317) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  exact nikolski_theorem_2 hN hfin hK hσ0 hσ_le hconv (hdim ▸ finite_annihilated A)

/-- **Corollary 3(a) (Minimal polynomial / algebraic operator on an arbitrary Hilbert space):**
For any complex Hilbert space `H` (possibly infinite-dimensional), any `A : H →L[ℂ] H` with
`FiniteK A`, `K A ≤ K`, and `Annihilated A m` (`1 ≤ m`),
`∀ n : ℕ, ‖A ^ n‖ ≤ 142 * K ^ 2 * m ^ (1 - 1 / (10000 * K ^ 2))`. -/
theorem nikolski_corollary_3a
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {K_val : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hfin : FiniteK A) (hK : K A ≤ K_val) (hann : Annihilated A m) :
    ∀ n : ℕ, ‖A ^ n‖ ≤ 142 * K_val ^ 2 * (m : ℝ) ^ (1 - 1 / (10000 * K_val ^ 2)) := by
  intro n
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have hzero : A ^ n = 0 := by ext x; exact Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  · have hK1 : 1 ≤ K_val := hfin.one_le_K.trans hK
    set ε0 : ℝ := 27 / (50 * K_val)
    set σ : ℝ := ε0 ^ 2 / 8
    have hε0_nn : 0 ≤ ε0 := by dsimp [ε0]; positivity
    have hε0_le2 : ε0 ≤ 2 := by
      dsimp [ε0]; rw [div_le_iff₀ (by positivity)]; linarith
    have hσ0 : 0 < σ := by dsimp [σ, ε0]; positivity
    have hσ_le : σ ≤ 1 / 27 := Constants.hilbert_sigma_lt_inv27 hK1
    have hconv : HasModulusOfConvexity H ε0 σ := hilbert_modulusOfConvexity hε0_nn hε0_le2
    have h1 := nikolski_theorem_2 hm hfin hK hσ0 hσ_le (Or.inl hconv) hann n
    have hexp_le : 1 - σ / 317 ≤ 1 - 1 / (10000 * K_val ^ 2) := by
      dsimp [σ, ε0]; linarith [Constants.hilbert_eps_ge hK1]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm1 hexp_le) (by positivity))

/-- **Theorem 1 (Hilbert / Euclidean norm, Nikolski sublinear dimension growth):**
For any finite-dimensional complex inner product space `H` of dimension `N ≥ 1` and any
`A : H →L[ℂ] H` with `FiniteK A` and `K A ≤ K`,
`∀ n : ℕ, ‖A ^ n‖ ≤ 142 * K ^ 2 * N ^ (1 - 1 / (10000 * K ^ 2))`. -/
theorem nikolski_theorem_1
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {N : ℕ} (hN : 1 ≤ N) (hdim : Module.finrank ℂ H = N)
    {A : H →L[ℂ] H} {K_val : ℝ} (hfin : FiniteK A) (hK : K A ≤ K_val) :
    ∀ n : ℕ, ‖A ^ n‖ ≤ 142 * K_val ^ 2 * (N : ℝ) ^ (1 - 1 / (10000 * K_val ^ 2)) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  exact nikolski_corollary_3a hN hfin hK (hdim ▸ finite_annihilated A)

/-- **Corollary 3(b) (Power index bound in any dimension, including infinite):**
For any complex Banach space `X` where `X` or `X*` has modulus of convexity `σ ∈ (0, 1/27]` at
separation `27 / (50 K)`, and any `A : X →L[ℂ] X` with `FiniteK A` and `K A ≤ K`,
`∀ n : ℕ, ‖A ^ n‖ ≤ 223 * K ^ 2 * (n + 1) ^ (1 - σ / 317)`. -/
theorem nikolski_corollary_3b
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : X →L[ℂ] X} {K_val σ : ℝ}
    (hfin : FiniteK A) (hK : K A ≤ K_val)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / 27)
    (hconv : HasModulusOfConvexity X (27 / (50 * K_val)) σ ∨
             HasModulusOfConvexity (StrongDual ℂ X) (27 / (50 * K_val)) σ) :
    ∀ n : ℕ, ‖A ^ n‖ ≤ 223 * K_val ^ 2 * ((n : ℝ) + 1) ^ (1 - σ / 317) := by
  intro n
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have hzero : A ^ n = 0 := by ext x; exact Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  · have hK1 : 1 ≤ K_val := hfin.one_le_K.trans hK
    set p := 1 - σ / 317
    have hp0 : 0 < p := by dsimp [p]; linarith
    have hp1 : p ≤ 1 := by dsimp [p]; linarith
    set s : ℝ := 1 / ((n : ℝ) + 1)
    have hs0 : 0 < s := by dsimp [s]; positivity
    have hs1 : s ≤ 1 := by
      dsimp [s]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    set Q : ℕ := Nat.floor (2 * π / s)
    have hQ1 : 1 ≤ Q := by
      refine Nat.le_floor ?_
      rw [Nat.cast_one, le_div_iff₀ hs0]
      nlinarith [Real.pi_gt_d4]
    have hQ_le : (Q : ℝ) ≤ 2 * π * ((n : ℝ) + 1) := by
      have h1 : (Q : ℝ) ≤ 2 * π / s := Nat.floor_le (by positivity)
      have h2 : 2 * π / s = 2 * π * ((n : ℝ) + 1) := by dsimp [s]; field_simp
      linarith
    have hQ_rpow : (Q : ℝ) ^ p ≤ 2 * π * ((n : ℝ) + 1) ^ p := by
      calc
        (Q : ℝ) ^ p ≤ (2 * π * ((n : ℝ) + 1)) ^ p :=
          Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le hp0.le
        _ = (2 * π) ^ p * ((n : ℝ) + 1) ^ p :=
          Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (2 * π) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ p :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_d4]) hp1)
            (Real.rpow_nonneg (by positivity) p)
        _ = 2 * π * ((n : ℝ) + 1) ^ p := by rw [Real.rpow_one]
    have hconst : 13 * Real.exp 1 * K_val ^ 2 * (Q : ℝ) ^ p ≤
        223 * K_val ^ 2 * ((n : ℝ) + 1) ^ p := by
      have h223 := Constants.const_223
      calc
        13 * Real.exp 1 * K_val ^ 2 * (Q : ℝ) ^ p
            ≤ 13 * Real.exp 1 * K_val ^ 2 * (2 * π * ((n : ℝ) + 1) ^ p) := by gcongr
        _ = (26 * π * Real.exp 1) * (K_val ^ 2 * ((n : ℝ) + 1) ^ p) := by ring
        _ ≤ 223 * (K_val ^ 2 * ((n : ℝ) + 1) ^ p) := by gcongr
        _ = 223 * K_val ^ 2 * ((n : ℝ) + 1) ^ p := by ring
    -- Any filter on `Fin Q` trivially has cardinality `≤ Q`!
    have htriv_occ : ∀ (f : Fin Q → Prop) [DecidablePred f],
        (Finset.univ.filter f).card ≤ Q := fun f _ =>
      (Finset.card_filter_le Finset.univ f).trans (by simp)
    refine opNorm_le_of_dual_bound (by positivity) fun x hx y hy => ?_
    rcases hconv with hX | hXstar
    · obtain ⟨hfinD, hKD⟩ := hfin.dualOp
      have hval : y ((A ^ n) x) = evalDual x (((dualOp A) ^ n) y) := by
        rw [← dualOp_pow, evalDual_apply, dualOp_apply]
      rw [hval]
      have hbound := scalar_power_bound_of_sep hfinD (hKD.trans hK) hK1 hσ0 hσ_le hQ1
        (norm_evalDual_le x |>.trans hx)
        (fun E hE_sep hE_card => primal_separated_sum_bound hfin hK hK1 hσ0 hσ_le hX
          hs0 hs1 hQ1 hE_sep hE_card hy)
        (fun _ => Or.inr (htriv_occ _))
      exact hbound.trans hconst
    · have hbound := scalar_power_bound_of_sep hfin hK hK1 hσ0 hσ_le hQ1 hy
        (fun E hE_sep hE_card => dual_separated_sum_bound hfin hK hK1 hσ0 hσ_le hXstar
          hs0 hs1 hQ1 hE_sep hE_card hx)
        (fun _ => Or.inr (htriv_occ _))
      exact hbound.trans hconst

/-- Hilbert-space specialization of Corollary 3(b) (valid in arbitrary/infinite dimension). -/
theorem nikolski_corollary_3b_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {K_val : ℝ} (hfin : FiniteK A) (hK : K A ≤ K_val) :
    ∀ n : ℕ, ‖A ^ n‖ ≤ 223 * K_val ^ 2 * ((n : ℝ) + 1) ^ (1 - 1 / (10000 * K_val ^ 2)) := by
  intro n
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have hzero : A ^ n = 0 := by ext x; exact Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  · have hK1 : 1 ≤ K_val := hfin.one_le_K.trans hK
    set ε0 : ℝ := 27 / (50 * K_val)
    set σ : ℝ := ε0 ^ 2 / 8
    have hε0_nn : 0 ≤ ε0 := by dsimp [ε0]; positivity
    have hε0_le2 : ε0 ≤ 2 := by
      dsimp [ε0]; rw [div_le_iff₀ (by positivity)]; linarith
    have hσ0 : 0 < σ := by dsimp [σ, ε0]; positivity
    have hσ_le : σ ≤ 1 / 27 := Constants.hilbert_sigma_lt_inv27 hK1
    have hconv : HasModulusOfConvexity H ε0 σ := hilbert_modulusOfConvexity hε0_nn hε0_le2
    have h1 := nikolski_corollary_3b hfin hK hσ0 hσ_le (Or.inl hconv) n
    have hexp_le : 1 - σ / 317 ≤ 1 - 1 / (10000 * K_val ^ 2) := by
      dsimp [σ, ε0]; linarith [Constants.hilbert_eps_ge hK1]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le) (by positivity))

/-- **Corollary 3(c) (Continuous-time semigroup on uniformly convex Banach spaces / duals):**
Under `HalfPlane B K` and `Annihilated B m` (`1 ≤ m`),
`∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • B)‖ ≤ 142 * K ^ 2 * m ^ (1 - σ / 317)`. -/
theorem nikolski_corollary_3c
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {B : X →L[ℂ] X} {K_val σ : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hB : HalfPlane B K_val) (hann : Annihilated B m)
    (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / 27)
    (hconv : HasModulusOfConvexity X (27 / (50 * K_val)) σ ∨
             HasModulusOfConvexity (StrongDual ℂ X) (27 / (50 * K_val)) σ) :
    ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • B)‖ ≤ 142 * K_val ^ 2 * (m : ℝ) ^ (1 - σ / 317) := by
  intro t ht
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have hzero : NormedSpace.exp (t • B) = 0 := by ext x; exact Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  · have hK1 : 1 ≤ K_val := by simpa using hB.norm_one_le
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [zero_smul, NormedSpace.exp_zero, norm_one]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmp : 1 ≤ (m : ℝ) ^ (1 - σ / 317) := Real.one_le_rpow hm1 (by linarith)
      have hK2 : 1 ≤ K_val ^ 2 := by nlinarith
      nlinarith
    · have hsmul : t • B = (t : ℂ) • B := (Complex.coe_smul t B).symm
      rw [hsmul]
      refine hB.exp_le 0 (fun h hh N _ => ?_) ht_pos
      obtain ⟨hfinE, hKE⟩ := hB.euler_kreiss hh
      have hannE := hB.annihilated_euler hann hh
      exact nikolski_theorem_2 hm hfinE hKE hσ0 hσ_le hconv hannE N

/-- **Corollary 3(c) (Hilbert / Euclidean continuous-time semigroup, finite-dimensional):**
Under `HalfPlane B K` on a finite-dimensional complex inner product space of dimension `N ≥ 1`,
`∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • B)‖ ≤ 142 * K ^ 2 * N ^ (1 - 1 / (10000 * K ^ 2))`. -/
theorem nikolski_corollary_3c_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {N : ℕ} (hN : 1 ≤ N) (hdim : Module.finrank ℂ H = N)
    {B : H →L[ℂ] H} {K_val : ℝ} (hB : HalfPlane B K_val) :
    ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • B)‖ ≤
      142 * K_val ^ 2 * (N : ℝ) ^ (1 - 1 / (10000 * K_val ^ 2)) := by
  intro t ht
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have : Nontrivial H := Module.finrank_pos_iff.mp (by rw [hdim]; omega)
  have hK1 : 1 ≤ K_val := by simpa using hB.norm_one_le
  set ε0 : ℝ := 27 / (50 * K_val)
  set σ : ℝ := ε0 ^ 2 / 8
  have hε0_nn : 0 ≤ ε0 := by dsimp [ε0]; positivity
  have hε0_le2 : ε0 ≤ 2 := by
    dsimp [ε0]; rw [div_le_iff₀ (by positivity)]; linarith
  have hσ0 : 0 < σ := by dsimp [σ, ε0]; positivity
  have hσ_le : σ ≤ 1 / 27 := Constants.hilbert_sigma_lt_inv27 hK1
  have hconv : HasModulusOfConvexity H ε0 σ := hilbert_modulusOfConvexity hε0_nn hε0_le2
  have h1 := nikolski_corollary_3c hN hB (hdim ▸ finite_annihilated B) hσ0 hσ_le (Or.inl hconv) t ht
  have hexp_le : 1 - σ / 317 ≤ 1 - 1 / (10000 * K_val ^ 2) := by
    dsimp [σ, ε0]; linarith [Constants.hilbert_eps_ge hK1]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN1 hexp_le) (by positivity))

end MainTheorems

end Nikolski
