import Nikolski.Base
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential

/-!
# The Classical `K = 1` Euclidean Bound (`‖A^n‖ ≤ 2`)

Proves:
1. `numerical_radius_le_one_of_K_le_one`: for any bounded operator `A` on a complex Hilbert space
   with `FiniteK A` and `K A ≤ 1`, its numerical radius is at most `1`: `‖⟪x, A x⟫_ℂ‖ ≤ ‖x‖^2`.
2. `berger_power_inequality`: Pearcy's elementary root-of-unity proof that `w(A) ≤ 1` and
   `FiniteK A` imply `w(A^n) ≤ 1` for all `n ≥ 1`.
3. `norm_le_two_of_numerical_radius_le_one`: polarization gives `‖T‖ ≤ 2` whenever `w(T) ≤ 1`.
4. `nikolski_k_eq_one`: combining (1)-(3) yields `∀ n : ℕ, ‖A^n‖ ≤ 2`.
-/

noncomputable section

namespace Nikolski

open Real Complex Filter Topology
open scoped InnerProductSpace

section KEqOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `K A ≤ 1` on a complex inner product space, then the numerical radius is at most `1`:
`‖⟪x, A x⟫_ℂ‖ ≤ ‖x‖^2` for all `x : H`. -/
theorem numerical_radius_le_one_of_K_le_one {A : H →L[ℂ] H}
    (hfin : FiniteK A) (hK : K A ≤ 1) (x : H) :
    ‖⟪x, A x⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
  -- For every angle `θ`, `(e^{-i θ} ⟪x, A x⟫).re ≤ ‖x‖^2` by letting `r → ∞` in `‖(r e^{i θ} - A) x‖ ≥ (r - 1) ‖x‖`
  have hdir : ∀ θ : ℝ, (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x, A x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
    intro θ
    have hr_bound : ∀ r : ℝ, 1 < r →
        (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x, A x⟫_ℂ).re ≤
          ‖x‖ ^ 2 + (‖A x‖ ^ 2 - ‖x‖ ^ 2) / (2 * r) := by
      intro r hr
      have hr0 : 0 < r := by linarith
      set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = r := by
        dsimp [z]
        rw [norm_mul, Complex.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_ext : 1 < ‖z‖ := by rw [hz_norm]; exact hr
      have hz_mem : z ∈ resolventSet ℂ A := hfin.regular ⟨z, hz_ext⟩
      have hres_le : (r - 1) * ‖resolvent A z‖ ≤ 1 := by
        have h := (hfin.le ⟨z, hz_ext⟩).trans hK
        change (‖z‖ - 1) * ‖resolvent A z‖ ≤ 1 at h
        rwa [hz_norm] at h
      have hx_eq : x = resolvent A z (z • x - A x) := by
        have hinv : resolvent A z * (algebraMap ℂ (H →L[ℂ] H) z - A) = 1 :=
          Ring.inverse_mul_cancel _ hz_mem
        have happ := congrArg (fun T : H →L[ℂ] H => T x) hinv
        simpa [Algebra.algebraMap_eq_smul_one] using happ.symm
      have hnorm_ge : (r - 1) * ‖x‖ ≤ ‖z • x - A x‖ := by
        have h1 : ‖x‖ ≤ ‖resolvent A z‖ * ‖z • x - A x‖ := by
          conv_lhs => rw [hx_eq]
          exact ContinuousLinearMap.le_opNorm _ _
        have h2 : (r - 1) * ‖x‖ ≤ ((r - 1) * ‖resolvent A z‖) * ‖z • x - A x‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
        exact h2.trans ((mul_le_mul_of_nonneg_right hres_le (norm_nonneg _)).trans_eq (one_mul _))
      have hsq : ((r - 1) * ‖x‖) ^ 2 ≤ ‖z • x - A x‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hnorm_ge 2
      have hexpand : ‖z • x - A x‖ ^ 2 =
          r ^ 2 * ‖x‖ ^ 2 - 2 * r * (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x, A x⟫_ℂ).re + ‖A x‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hz_norm, mul_pow]
        have hinner : ⟪z • x, A x⟫_ℂ =
            (r : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x, A x⟫_ℂ) := by
          rw [inner_smul_left]
          have hconj : starRingEnd ℂ z = (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
            dsimp [z]
            rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
              Complex.conj_ofReal, Complex.conj_I]
            congr 2; ring
          rw [hconj, mul_assoc]
        have hre : RCLike.re ⟪z • x, A x⟫_ℂ =
            r * (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x, A x⟫_ℂ).re := by
          change (⟪z • x, A x⟫_ℂ).re = _
          rw [hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hre]; ring
      rw [hexpand] at hsq
      have h2r : 0 < 2 * r := by linarith
      rw [← sub_le_iff_le_add', le_div_iff₀ h2r]
      nlinarith
    have hlim : Tendsto (fun r : ℝ => ‖x‖ ^ 2 + (‖A x‖ ^ 2 - ‖x‖ ^ 2) / (2 * r))
        atTop (𝓝 (‖x‖ ^ 2 + 0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)).const_add _
    rw [add_zero] at hlim
    exact ge_of_tendsto hlim ((eventually_gt_atTop 1).mono hr_bound)
  by_cases h0 : ⟪x, A x⟫_ℂ = 0
  · rw [h0, norm_zero]; positivity
  · set θ := (⟪x, A x⟫_ℂ).arg
    have h1 := hdir θ
    have hpolar : ⟪x, A x⟫_ℂ = (‖⟪x, A x⟫_ℂ‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    have hval : (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x, A x⟫_ℂ).re = ‖⟪x, A x⟫_ℂ‖ := by
      conv_lhs => rw [hpolar]
      rw [mul_left_comm, ← Complex.exp_add]
      have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, mul_one, Complex.ofReal_re]
    rwa [hval] at h1

/-- Pearcy's elementary 1966 proof of Berger's power inequality:
if `FiniteK A` and `∀ u, ‖⟪u, A u⟫_ℂ‖ ≤ ‖u‖^2`, then `‖⟪u, A^n u⟫_ℂ‖ ≤ ‖u‖^2` for all `n ≥ 1`. -/
theorem berger_power_inequality {A : H →L[ℂ] H}
    (hfin : FiniteK A) (hw : ∀ u : H, ‖⟪u, A u⟫_ℂ‖ ≤ ‖u‖ ^ 2)
    {n : ℕ} (hn : 1 ≤ n) (u : H) :
    ‖⟪u, (A ^ n) u⟫_ℂ‖ ≤ ‖u‖ ^ 2 := by
  -- Step 1: for any `‖z‖ < 1`, `1 - z • A` has a two-sided inverse `R` with `0 ≤ (⟪R x, x⟫).re`
  have hinv_disk : ∀ z : ℂ, ‖z‖ < 1 →
      ∃ R : H →L[ℂ] H, (1 - z • A) * R = 1 ∧ R * (1 - z • A) = 1 ∧
        ∀ x : H, 0 ≤ (⟪R x, x⟫_ℂ).re := by
    intro z hz
    have hunit : ∃ R : H →L[ℂ] H, (1 - z • A) * R = 1 ∧ R * (1 - z • A) = 1 := by
      by_cases hz0 : z = 0
      · exact ⟨1, by simp [hz0], by simp [hz0]⟩
      · have hnorm_inv : 1 < ‖z⁻¹‖ := by
          rw [norm_inv]; exact one_lt_inv₀ (norm_pos_iff.mpr hz0) |>.mpr hz
        have hmem : z⁻¹ ∈ resolventSet ℂ A := hfin.regular ⟨z⁻¹, hnorm_inv⟩
        refine ⟨z⁻¹ • resolvent A z⁻¹, ?_, ?_⟩
        · have heq : (1 : H →L[ℂ] H) - z • A = z • (algebraMap ℂ (H →L[ℂ] H) z⁻¹ - A) := by
            rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hz0, one_smul]
          rw [heq, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul]
          exact Ring.mul_inverse_cancel _ hmem
        · have heq : (1 : H →L[ℂ] H) - z • A = z • (algebraMap ℂ (H →L[ℂ] H) z⁻¹ - A) := by
            rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hz0, one_smul]
          rw [heq, smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_smul]
          exact Ring.inverse_mul_cancel _ hmem
    obtain ⟨R, hR1, hR2⟩ := hunit
    refine ⟨R, hR1, hR2, fun x => ?_⟩
    set v := R x
    have hv : x = v - z • A v := by
      have h1 := congrArg (fun T : H →L[ℂ] H => T x) hR1
      simpa [v] using h1.symm
    have hre : (⟪v, x⟫_ℂ).re = ‖v‖ ^ 2 - (z * ⟪v, A v⟫_ℂ).re := by
      rw [hv, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [Complex.sub_re]
      norm_cast
    rw [hre]
    have hbound : (z * ⟪v, A v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
      calc
        (z * ⟪v, A v⟫_ℂ).re ≤ ‖z * ⟪v, A v⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖z‖ * ‖⟪v, A v⟫_ℂ‖ := norm_mul _ _
        _ ≤ 1 * ‖v‖ ^ 2 := mul_le_mul hz.le (hw v) (norm_nonneg _) zero_le_one
        _ = ‖v‖ ^ 2 := one_mul _
    linarith
  -- Step 2: for any `‖λ‖ < 1`, `(λ * ⟪u, A^n u⟫).re ≤ ‖u‖^2` via n-th root `z` and averaging over roots of unity
  have hlam : ∀ lam : ℂ, ‖lam‖ < 1 → (lam * ⟪u, (A ^ n) u⟫_ℂ).re ≤ ‖u‖ ^ 2 := by
    intro lam hlam_lt
    -- Extract `z` with `z^n = lam` and `‖z‖ < 1`
    have hex_root : ∃ z : ℂ, z ^ n = lam ∧ ‖z‖ < 1 := by
      by_cases h0 : lam = 0
      · exact ⟨0, by rw [h0, zero_pow (by omega)], by simp⟩
      · have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr h0
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        set r := ‖lam‖ ^ ((1 : ℝ) / n)
        set φ := lam.arg / n
        refine ⟨(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I), ?_, ?_⟩
        · rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul]
          have hrn : r ^ n = ‖lam‖ := by
            dsimp [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
              one_div_mul_cancel hn_pos.ne', Real.rpow_one]
          have hφn : ((n : ℂ) * ((φ : ℂ) * Complex.I)) = (lam.arg : ℂ) * Complex.I := by
            dsimp [φ]; push_cast; field_simp [hn_pos.ne']
          rw [hrn, hφn, Complex.norm_mul_exp_arg_mul_I]
        · rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact Real.rpow_lt_one hpos.le hlam_lt (by positivity)
    obtain ⟨z, hzn, hz_lt⟩ := hex_root
    -- Primitive n-th root of unity `ω = exp (2 π i / n)`
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    set ω : ℂ := Complex.exp (((2 * π / n : ℝ) : ℂ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hω_pow : ω ^ n = 1 := by
      dsimp [ω]
      rw [← Complex.exp_natCast_mul]
      have harg : (n : ℂ) * (((2 * π / n : ℝ) : ℂ) * Complex.I) = 2 * π * Complex.I := by
        push_cast; field_simp [hn_ne]
      rw [harg, Complex.exp_two_pi_mul_I]
    -- Choose `R k` inverting `1 - (ω^k * z) • A`
    have hex_R : ∀ k : ℕ, ∃ R : H →L[ℂ] H,
        (1 - (ω ^ k * z) • A) * R = 1 ∧ R * (1 - (ω ^ k * z) • A) = 1 ∧
        ∀ x : H, 0 ≤ (⟪R x, x⟫_ℂ).re := by
      intro k
      apply hinv_disk
      rw [norm_mul, norm_pow, hω_norm, one_pow, one_mul]
      exact hz_lt
    choose R hR1 hR2 hRpos using hex_R
    let S : H →L[ℂ] H := ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range n, R k
    -- Algebraic identity `S * (1 - lam • A^n) = 1`
    have hS_inv : S * (1 - lam • A ^ n) = 1 := by
      dsimp [S]
      rw [smul_mul_assoc, Finset.sum_mul]
      have hterm : ∀ k ∈ Finset.range n,
          R k * (1 - lam • A ^ n) = ∑ j ∈ Finset.range n, (ω ^ j) ^ k • (z • A) ^ j := by
        intro k _
        have hfac : (1 : H →L[ℂ] H) - lam • A ^ n =
            (1 - (ω ^ k * z) • A) * ∑ j ∈ Finset.range n, ((ω ^ k * z) • A) ^ j := by
          have hpow : ((ω ^ k * z) • A) ^ n = lam • A ^ n := by
            rw [smul_pow, mul_pow, ← pow_mul, mul_comm k n, pow_mul, hω_pow, one_pow, one_mul, hzn]
          rw [← hpow]
          have hgeom : ∀ (B : H →L[ℂ] H) (m : ℕ),
              (1 - B) * ∑ j ∈ Finset.range m, B ^ j = 1 - B ^ m := by
            intro B m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, mul_add, ihm, sub_mul, one_mul, ← pow_succ']
              abel
          exact (hgeom ((ω ^ k * z) • A) n).symm
        rw [hfac, ← mul_assoc, hR2 k, one_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_pow, mul_pow, ← pow_mul, mul_comm k j, pow_mul, ← smul_smul, ← smul_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range n,
          ∑ k ∈ Finset.range n, (ω ^ j) ^ k • (z • A) ^ j =
            if j = 0 then (n : ℂ) • (1 : H →L[ℂ] H) else 0 := by
        intro j hj
        have hj_lt : j < n := Finset.mem_range.mp hj
        rw [← Finset.sum_smul]
        split_ifs with hj0
        · subst hj0; simp
        · have hne1 : ω ^ j ≠ 1 := by
            dsimp [ω]
            rw [← Complex.exp_natCast_mul]
            intro h1
            rw [Complex.exp_eq_one_iff] at h1
            obtain ⟨m, hm⟩ := h1
            have hreal : (j : ℝ) * (2 * π / n) = (m : ℝ) * (2 * π) := by
              have hI : Complex.I ≠ 0 := Complex.I_ne_zero
              have h1' : (((j : ℝ) * (2 * π / n) : ℝ) : ℂ) * Complex.I =
                  (((m : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I := by
                push_cast at hm ⊢; linear_combination hm
              exact Complex.ofReal_injective (mul_right_cancel₀ hI h1')
            have hjn : (j : ℝ) / n = (m : ℝ) := by
              have h2pi : 2 * π ≠ 0 := (mul_pos two_pos pi_pos).ne'
              field_simp [h2pi, hn_pos.ne'] at hreal ⊢
              linarith
            have hj_pos : (0 : ℝ) < (j : ℝ) / n := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hj0) hn_pos
            have hj_lt1 : (j : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hj_lt)
            have hm_pos : 0 < m := by
              by_contra hle
              have : (m : ℝ) ≤ 0 := by exact_mod_cast (show m ≤ 0 by omega)
              linarith
            have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
            linarith
          have hsum0 : ∑ k ∈ Finset.range n, (ω ^ j) ^ k = 0 := by
            have hg := geom_sum_mul (ω ^ j) n
            have hpow : (ω ^ j) ^ n = 1 := by
              rw [← pow_mul, mul_comm j n, pow_mul, hω_pow, one_pow]
            rw [hpow, sub_self] at hg
            exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne1)
          rw [hsum0, zero_smul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr hn), smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    -- Apply `0 ≤ (⟪S x, x⟫).re` at `x = (1 - lam • A^n) u`!
    set x := u - lam • (A ^ n) u
    have hSx : S x = u := by
      have h1 := congrArg (fun T : H →L[ℂ] H => T u) hS_inv
      simpa [x] using h1
    have hpos_S : 0 ≤ (⟪S x, x⟫_ℂ).re := by
      have hS_app : S x = ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range n, R k x := by
        simp [S]
      rw [hS_app, inner_smul_left, sum_inner]
      have hconj_n : starRingEnd ℂ ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [map_inv₀, Complex.conj_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [hconj_n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hRpos k x)
    rw [hSx] at hpos_S
    have hre : (⟪u, x⟫_ℂ).re = ‖u‖ ^ 2 - (lam * ⟪u, (A ^ n) u⟫_ℂ).re := by
      dsimp [x]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [Complex.sub_re]
      norm_cast
    linarith
  -- Step 3: take `lam = r * e^{-i arg(⟪u, A^n u⟫)}` and let `r → 1⁻`
  by_cases h0 : ⟪u, (A ^ n) u⟫_ℂ = 0
  · rw [h0, norm_zero]; positivity
  · set θ := (⟪u, (A ^ n) u⟫_ℂ).arg
    have hpolar : ⟪u, (A ^ n) u⟫_ℂ = (‖⟪u, (A ^ n) u⟫_ℂ‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    have hr : ∀ r : ℝ, 0 ≤ r → r < 1 → r * ‖⟪u, (A ^ n) u⟫_ℂ‖ ≤ ‖u‖ ^ 2 := by
      intro r hr0 hr1
      set lam : ℂ := (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
      have hlam_norm : ‖lam‖ < 1 := by
        dsimp [lam]
        rw [norm_mul, Complex.norm_of_nonneg hr0,
          show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr1
      have h := hlam lam hlam_norm
      have hval : (lam * ⟪u, (A ^ n) u⟫_ℂ).re = r * ‖⟪u, (A ^ n) u⟫_ℂ‖ := by
        dsimp [lam]
        conv_lhs => rw [hpolar]
        rw [mul_assoc, mul_left_comm (Complex.exp (-(θ : ℂ) * Complex.I)), ← Complex.exp_add]
        have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
      rwa [hval] at h
    by_contra hgt
    push Not at hgt
    have hpos : 0 < ‖⟪u, (A ^ n) u⟫_ℂ‖ := (sq_nonneg ‖u‖).trans_lt hgt
    -- Pick `r = (‖u‖^2 + ‖⟪u, A^n u⟫‖) / (2 * ‖⟪u, A^n u⟫‖) ∈ (0, 1)`
    set r := (‖u‖ ^ 2 + ‖⟪u, (A ^ n) u⟫_ℂ‖) / (2 * ‖⟪u, (A ^ n) u⟫_ℂ‖)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
    have hcontra := hr r hr0 hr1
    have hr_mul : r * ‖⟪u, (A ^ n) u⟫_ℂ‖ = (‖u‖ ^ 2 + ‖⟪u, (A ^ n) u⟫_ℂ‖) / 2 := by
      dsimp [r]; field_simp [hpos.ne']
    linarith

/-- Polarization bound: if `‖⟪u, T u⟫_ℂ‖ ≤ ‖u‖^2` for all `u : H`, then `‖T‖ ≤ 2`. -/
theorem norm_le_two_of_numerical_radius_le_one {T : H →L[ℂ] H}
    (hw : ∀ u : H, ‖⟪u, T u⟫_ℂ‖ ≤ ‖u‖ ^ 2) :
    ‖T‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) fun x => ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; positivity
  · have hx_pos : 0 < ‖x‖ := by
      by_contra hle
      have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg x))
      exact hTx (by simp [hx0])
    have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    set y : H := (((‖x‖ / ‖T x‖ : ℝ) : ℂ)) • T x
    have hy_norm : ‖y‖ = ‖x‖ := by
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hx_pos hTx_pos),
        div_mul_cancel₀ _ hTx_pos.ne']
    have hpol : (4 : ℂ) * ⟪y, T x⟫_ℂ =
        ⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ +
        Complex.I * ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ -
        Complex.I * ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hnorm4 : 4 * ‖⟪y, T x⟫_ℂ‖ ≤ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have h1 : ‖(4 : ℂ) * ⟪y, T x⟫_ℂ‖ = 4 * ‖⟪y, T x⟫_ℂ‖ := by
        rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      rw [← h1, hpol]
      have htri : ‖⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ +
            Complex.I * ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ -
            Complex.I * ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ‖ ≤
          ‖⟪x + y, T (x + y)⟫_ℂ‖ + ‖⟪x - y, T (x - y)⟫_ℂ‖ +
          ‖⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ‖ +
          ‖⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ‖ := by
        have ht1 := norm_sub_le
          (⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ +
            Complex.I * ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ)
          (Complex.I * ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ)
        have ht2 := norm_add_le
          (⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ)
          (Complex.I * ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ)
        have ht3 := norm_sub_le ⟪x + y, T (x + y)⟫_ℂ ⟪x - y, T (x - y)⟫_ℂ
        have hI1 : ‖Complex.I * ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ‖ =
            ‖⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
        have hI2 : ‖Complex.I * ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ‖ =
            ‖⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
        linarith
      have hpar1 := parallelogram_law_with_norm (𝕜 := ℂ) x y
      have hpar2 := parallelogram_law_with_norm (𝕜 := ℂ) x (Complex.I • y)
      rw [norm_smul, Complex.norm_I, one_mul] at hpar2
      have hw1 := hw (x + y)
      have hw2 := hw (x - y)
      have hw3 := hw (x + Complex.I • y)
      have hw4 := hw (x - Complex.I • y)
      nlinarith
    have hinner_val : ‖⟪y, T x⟫_ℂ‖ = ‖x‖ * ‖T x‖ := by
      have hy_c : y = (((‖x‖ / ‖T x‖ : ℝ) : ℂ)) • T x := rfl
      rw [hy_c, inner_smul_left, norm_mul, inner_self_eq_norm_sq_to_K,
        Complex.conj_ofReal, Complex.norm_of_nonneg (div_nonneg hx_pos.le hTx_pos.le),
        norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg (T x)), sq]
      field_simp [hTx_pos.ne']
    rw [hinner_val, hy_norm] at hnorm4
    nlinarith

/-- **Classical `K = 1` Euclidean exact bound (`nikolski_k_eq_one`):**
For any bounded operator `A` on a complex Hilbert space `H` with `FiniteK A` and `K A ≤ 1`,
`w(A) ≤ 1` and `‖A^n‖ ≤ 2` for every `n : ℕ`. -/
theorem nikolski_k_eq_one {A : H →L[ℂ] H} (hfin : FiniteK A) (hK : K A ≤ 1) :
    (∀ x : H, ‖⟪x, A x⟫_ℂ‖ ≤ ‖x‖ ^ 2) ∧ ∀ n : ℕ, ‖A ^ n‖ ≤ 2 := by
  have hw := numerical_radius_le_one_of_K_le_one hfin hK
  refine ⟨hw, fun n => ?_⟩
  cases n with
  | zero =>
    rw [pow_zero]
    rcases subsingleton_or_nontrivial H with _ | _
    · have : (1 : H →L[ℂ] H) = 0 := by ext x; exact Subsingleton.elim _ _
      rw [this, norm_zero]; norm_num
    · rw [norm_one]; norm_num
  | succ k =>
    exact norm_le_two_of_numerical_radius_le_one
      (berger_power_inequality hfin hw (Nat.succ_pos k))

end KEqOne

end Nikolski
