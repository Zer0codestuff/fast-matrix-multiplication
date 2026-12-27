import Sp07.CertCheck
import Sp07.CertChunks.All
import Sp07.KernelDef
import Sp07.PolarEnergy
import Mathlib.Tactic

open MeasureTheory Set Filter Real Sp07.Cert
open scoped BigOperators Matrix

namespace Sp07

private lemma _root_.HasFDerivAtFilter.congr_fn_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {x : ℝ}
    (h : HasFDerivAtFilter f (ContinuousLinearMap.toSpanSingleton ℝ f') (nhds x ×ˢ pure x))
    (hfn : ∀ y, g y = f y) (hder : g' = f') : HasDerivAt g g' x := by
  rw [hder]
  exact HasDerivAt.congr_of_eventuallyEq h (Eventually.of_forall hfn)

/-! ## Section 1: Degree-17 Taylor enclosure for `cos(1/48)` and `sin(1/48)` -/

private noncomputable def cosTaylor (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * t ^ (2 * j) / ((2 * j).factorial : ℝ)

private noncomputable def sinTaylor (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

private lemma cosTaylor_zero_arg (k : ℕ) : cosTaylor (k + 1) 0 = 1 := by
  unfold cosTaylor
  rw [Finset.sum_range_succ']
  simp

private lemma sinTaylor_zero_arg (k : ℕ) : sinTaylor k 0 = 0 := by
  unfold sinTaylor
  apply Finset.sum_eq_zero
  intro j _
  simp

private lemma hasDerivAt_sinTaylor (k : ℕ) (t : ℝ) :
    HasDerivAt (sinTaylor k) (cosTaylor k t) t := by
  unfold sinTaylor cosTaylor
  have h : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range k,
      (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
      (∑ j ∈ Finset.range k,
        (-1 : ℝ) ^ j * ((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j) / ((2 * j + 1).factorial : ℝ)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hd := ((hasDerivAt_pow (2 * j + 1) t).const_mul ((-1 : ℝ) ^ j)).div_const
      (((2 * j + 1).factorial : ℕ) : ℝ)
    refine hd.congr_fn_deriv (fun _ => by simp) ?_
    simp only [Nat.add_sub_cancel]; ring
  refine h.congr_fn_deriv (fun _ => rfl) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfac : ((2 * j + 1).factorial : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * ((2 * j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * j)
  have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac]
  field_simp [hne]

private lemma hasDerivAt_cosTaylor (k : ℕ) (t : ℝ) :
    HasDerivAt (cosTaylor (k + 1)) (-sinTaylor k t) t := by
  have hsplit : ∀ x : ℝ, cosTaylor (k + 1) x =
      1 + ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
    intro x
    unfold cosTaylor
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsum : HasDerivAt (fun x : ℝ =>
      (1 : ℝ) + ∑ j ∈ Finset.range k,
        (-1 : ℝ) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ))
      (0 + ∑ j ∈ Finset.range k,
        (-1 : ℝ) ^ (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * t ^ (2 * j + 1) / ((2 * (j + 1)).factorial : ℝ)) t := by
    refine (hasDerivAt_const t (1 : ℝ)).add (HasDerivAt.fun_sum fun j _ => ?_)
    have hd := ((hasDerivAt_pow (2 * (j + 1)) t).const_mul ((-1 : ℝ) ^ (j + 1))).div_const
      (((2 * (j + 1)).factorial : ℕ) : ℝ)
    refine hd.congr_fn_deriv (fun _ => by simp) ?_
    have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hsub]; ring
  refine hsum.congr_fn_deriv (fun x => hsplit x) ?_
  rw [zero_add]
  unfold sinTaylor
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfac : ((2 * (j + 1)).factorial : ℝ) = ((2 * (j + 1) : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ) := by
    have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [h2]; exact_mod_cast Nat.factorial_succ (2 * j + 1)
  have hne : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac, pow_succ]
  field_simp [hne]
  ring

private lemma abs_le_of_hasDerivAt_pow' {g g' : ℝ → ℝ} {C : ℝ} {n : ℕ}
    (hg0 : g 0 = 0) (hd : ∀ u, HasDerivAt g (g' u) u) (hcont : Continuous g')
    (hbound : ∀ u ≥ 0, |g' u| ≤ C * u ^ n) {t : ℝ} (ht : 0 ≤ t) :
    |g t| ≤ C * t ^ (n + 1) / ((n : ℝ) + 1) := by
  have hint : ∫ u in (0 : ℝ)..t, g' u = g t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hcont.intervalIntegrable 0 t),
        hg0, sub_zero]
  rw [← hint]
  calc |∫ u in (0 : ℝ)..t, g' u|
      ≤ ∫ u in (0 : ℝ)..t, |g' u| := intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ u in (0 : ℝ)..t, C * u ^ n :=
        intervalIntegral.integral_mono_on ht (hcont.abs.intervalIntegrable 0 t)
          ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t)
          fun u hu => hbound u hu.1
    _ = C * t ^ (n + 1) / ((n : ℝ) + 1) := by
        have hF : ∀ u ∈ uIcc (0 : ℝ) t,
            HasDerivAt (fun u : ℝ => C * u ^ (n + 1) / ((n : ℝ) + 1)) (C * u ^ n) u := by
          intro u _
          have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
          have h := ((hasDerivAt_pow (n + 1) u).const_mul C).div_const ((n : ℝ) + 1)
          refine h.congr_fn_deriv (fun _ => rfl) ?_
          push_cast; field_simp [hpos]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t)]
        simp

private lemma sin_cos_taylor_err : ∀ (k : ℕ),
    (∀ t ≥ 0, |Real.sin t - sinTaylor k t| ≤ t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) ∧
    (∀ t ≥ 0, |Real.cos t - cosTaylor (k + 1) t| ≤ t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) := by
  intro k
  induction k with
  | zero =>
    have hs : ∀ t ≥ 0, |Real.sin t - sinTaylor 0 t| ≤ t ^ 1 / ((1 : ℕ).factorial : ℝ) := fun t ht => by
      have h := abs_le_of_hasDerivAt_pow' (g := Real.sin) (g' := Real.cos) (C := 1) (n := 0)
        Real.sin_zero Real.hasDerivAt_sin Real.continuous_cos
        (fun u _ => by simpa using Real.abs_cos_le_one u) ht
      simpa [sinTaylor] using h
    refine ⟨hs, fun t ht => ?_⟩
    have hc := abs_le_of_hasDerivAt_pow' (g := fun u => Real.cos u - cosTaylor 1 u)
      (g' := fun u => -Real.sin u) (C := 1) (n := 1)
      (by simp [cosTaylor])
      (fun u => ((Real.hasDerivAt_cos u).sub (hasDerivAt_const u (1 : ℝ))).congr_fn_deriv
        (fun y => by simp [cosTaylor]) (by ring))
      Real.continuous_sin.neg
      (fun u hu => by rw [abs_neg]; simpa [sinTaylor] using hs u hu) ht
    norm_num [Nat.factorial] at hc ⊢
    exact hc
  | succ k ih =>
    have hsin_c : Continuous (sinTaylor (k + 1)) :=
      Differentiable.continuous fun x => (hasDerivAt_sinTaylor (k + 1) x).differentiableAt
    have hcos_c : Continuous (cosTaylor (k + 1)) :=
      Differentiable.continuous fun x => (hasDerivAt_cosTaylor k x).differentiableAt
    have hs : ∀ t ≥ 0, |Real.sin t - sinTaylor (k + 1) t| ≤
        t ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by
      intro t ht
      have h := abs_le_of_hasDerivAt_pow'
        (g := fun u => Real.sin u - sinTaylor (k + 1) u)
        (g' := fun u => Real.cos u - cosTaylor (k + 1) u)
        (C := (((2 * k + 2).factorial : ℝ))⁻¹) (n := 2 * k + 2)
        (by simp [sinTaylor_zero_arg])
        (fun u => (Real.hasDerivAt_sin u).sub (hasDerivAt_sinTaylor (k + 1) u))
        (Real.continuous_cos.sub hcos_c)
        (fun u hu => by
          have := ih.2 u hu
          rwa [div_eq_inv_mul] at this) ht
      have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
          (((2 * k + 2 : ℕ) : ℝ) + 1) * ((2 * k + 2).factorial : ℝ) := by
        have h2 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        rw [h2]; push_cast; exact_mod_cast Nat.factorial_succ (2 * k + 2)
      have hpow : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [hfac, hpow]
      have hne1 : ((2 * k + 2).factorial : ℝ) ≠ 0 := by positivity
      have hne2 : (((2 * k + 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have heq : (((2 * k + 2).factorial : ℝ))⁻¹ * t ^ ((2 * k + 2) + 1) / (((2 * k + 2 : ℕ) : ℝ) + 1) =
          t ^ ((2 * k + 2) + 1) / ((((2 * k + 2 : ℕ) : ℝ) + 1) * ((2 * k + 2).factorial : ℝ)) := by
        field_simp [hne1, hne2]
      linarith
    refine ⟨hs, fun t ht => ?_⟩
    have hc := abs_le_of_hasDerivAt_pow'
      (g := fun u => Real.cos u - cosTaylor (k + 2) u)
      (g' := fun u => -(Real.sin u - sinTaylor (k + 1) u))
      (C := (((2 * (k + 1) + 1).factorial : ℝ))⁻¹) (n := 2 * (k + 1) + 1)
      (by simp [cosTaylor_zero_arg])
      (fun u => ((Real.hasDerivAt_cos u).sub (hasDerivAt_cosTaylor (k + 1) u)).congr_fn_deriv
        (fun _ => rfl) (by ring))
      (Real.continuous_sin.sub hsin_c).neg
      (fun u hu => by
        rw [abs_neg]
        have := hs u hu
        rwa [div_eq_inv_mul] at this) ht
    have hfac : ((2 * (k + 1) + 2).factorial : ℝ) =
        (((2 * (k + 1) + 1 : ℕ) : ℝ) + 1) * ((2 * (k + 1) + 1).factorial : ℝ) := by
      have h2 : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by omega
      rw [h2]; push_cast; exact_mod_cast Nat.factorial_succ (2 * (k + 1) + 1)
    have hpow : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by omega
    rw [hfac, hpow]
    have hne1 : ((2 * (k + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    have hne2 : (((2 * (k + 1) + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have heq : (((2 * (k + 1) + 1).factorial : ℝ))⁻¹ * t ^ ((2 * (k + 1) + 1) + 1) /
        (((2 * (k + 1) + 1 : ℕ) : ℝ) + 1) =
        t ^ ((2 * (k + 1) + 1) + 1) /
        ((((2 * (k + 1) + 1 : ℕ) : ℝ) + 1) * ((2 * (k + 1) + 1).factorial : ℝ)) := by
      field_simp [hne1, hne2]
    linarith

private lemma co_si_step_bounds :
    |(co_val : ℝ) / (B_val : ℝ) - Real.cos (1 / 48)| ≤ 2 / (B_val : ℝ) ∧
    |(si_val : ℝ) / (B_val : ℝ) - Real.sin (1 / 48)| ≤ 2 / (B_val : ℝ) := by
  have hcos_t := (sin_cos_taylor_err 8).2 (1 / 48) (by norm_num)
  have hsin_t := (sin_cos_taylor_err 8).1 (1 / 48) (by norm_num)
  have hcos_rem : (1 / 48 : ℝ) ^ (2 * 8 + 2) / ((2 * 8 + 2).factorial : ℝ) ≤ 1 / (B_val : ℝ) := by
    unfold B_val; norm_num [Nat.factorial]
  have hsin_rem : (1 / 48 : ℝ) ^ (2 * 8 + 1) / ((2 * 8 + 1).factorial : ℝ) ≤ 1 / (B_val : ℝ) := by
    unfold B_val; norm_num [Nat.factorial]
  have hco_floor : |(co_val : ℝ) / (B_val : ℝ) - cosTaylor 9 (1 / 48)| ≤ 1 / (B_val : ℝ) := by
    rw [abs_le]
    unfold cosTaylor co_val B_val
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsi_floor : |(si_val : ℝ) / (B_val : ℝ) - sinTaylor 8 (1 / 48)| ≤ 1 / (B_val : ℝ) := by
    rw [abs_le]
    unfold sinTaylor si_val B_val
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2B : 2 / (B_val : ℝ) = 1 / (B_val : ℝ) + 1 / (B_val : ℝ) := by ring
  constructor
  · have h1 := abs_sub_le ((co_val : ℝ) / (B_val : ℝ)) (cosTaylor 9 (1 / 48)) (Real.cos (1 / 48))
    rw [abs_sub_comm (cosTaylor 9 (1 / 48)) (Real.cos (1 / 48))] at h1
    change |Real.cos (1 / 48) - cosTaylor 9 (1 / 48)| ≤ _ at hcos_t
    linarith
  · have h1 := abs_sub_le ((si_val : ℝ) / (B_val : ℝ)) (sinTaylor 8 (1 / 48)) (Real.sin (1 / 48))
    rw [abs_sub_comm (sinTaylor 8 (1 / 48)) (Real.sin (1 / 48))] at h1
    linarith

/-! ## Section 2: Complex rotation error propagation -/

private lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [abs_nonneg z.re, abs_nonneg z.im, sq_abs z.re, sq_abs z.im]
  nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

private lemma complex_abs_re_le_norm (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
private lemma complex_abs_im_le_norm (z : ℂ) : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z

private lemma rot_step_bound {x0 y0 x1 y1 : ℤ} {k : ℕ}
    (hk : k < N_val)
    (hprev : ‖(⟨(x0 : ℝ) / (B_val : ℝ), (y0 : ℝ) / (B_val : ℝ)⟩ : ℂ) -
              ⟨Real.cos ((k : ℝ) / 48), Real.sin ((k : ℝ) / 48)⟩‖ ≤ 10 * (k : ℝ) / (B_val : ℝ))
    (hx_lo : B_val * x1 ≤ co_val * x0 - si_val * y0)
    (hx_hi : co_val * x0 - si_val * y0 < B_val * (x1 + 1))
    (hy_lo : B_val * y1 ≤ si_val * x0 + co_val * y0)
    (hy_hi : si_val * x0 + co_val * y0 < B_val * (y1 + 1)) :
    ‖(⟨(x1 : ℝ) / (B_val : ℝ), (y1 : ℝ) / (B_val : ℝ)⟩ : ℂ) -
      ⟨Real.cos (((k + 1 : ℕ) : ℝ) / 48), Real.sin (((k + 1 : ℕ) : ℝ) / 48)⟩‖ ≤
      10 * ((k + 1 : ℕ) : ℝ) / (B_val : ℝ) := by
  have hBpos : (0 : ℝ) < (B_val : ℝ) := by unfold B_val; norm_num
  let z0 : ℂ := ⟨(x0 : ℝ) / (B_val : ℝ), (y0 : ℝ) / (B_val : ℝ)⟩
  let z1 : ℂ := ⟨(x1 : ℝ) / (B_val : ℝ), (y1 : ℝ) / (B_val : ℝ)⟩
  let e0 : ℂ := ⟨Real.cos ((k : ℝ) / 48), Real.sin ((k : ℝ) / 48)⟩
  let e1 : ℂ := ⟨Real.cos (((k + 1 : ℕ) : ℝ) / 48), Real.sin (((k + 1 : ℕ) : ℝ) / 48)⟩
  let estep : ℂ := ⟨Real.cos (1 / 48), Real.sin (1 / 48)⟩
  let wstep : ℂ := ⟨(co_val : ℝ) / (B_val : ℝ), (si_val : ℝ) / (B_val : ℝ)⟩
  have he1_eq : e1 = estep * e0 := by
    apply Complex.ext
    · simp only [e1, estep, e0, Complex.mul_re]
      have harg : (((k + 1 : ℕ) : ℝ) / 48) = (1 / 48 : ℝ) + (k : ℝ) / 48 := by push_cast; ring
      rw [harg, Real.cos_add]
    · simp only [e1, estep, e0, Complex.mul_im]
      have harg : (((k + 1 : ℕ) : ℝ) / 48) = (1 / 48 : ℝ) + (k : ℝ) / 48 := by push_cast; ring
      rw [harg, Real.sin_add]; ring
  have hestep_norm : ‖estep‖ = 1 := by
    have hsq : ‖estep‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [estep, ← sq, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg estep]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [e0, ← sq, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg e0]
  have hw_err : ‖wstep - estep‖ ≤ 4 / (B_val : ℝ) := by
    have hcs := co_si_step_bounds
    have h1 := complex_norm_le_abs_re_add_abs_im (wstep - estep)
    simp only [wstep, estep, Complex.sub_re, Complex.sub_im] at h1
    dsimp only [wstep, estep]
    linarith [show 4 / (B_val : ℝ) = 2 / (B_val : ℝ) + 2 / (B_val : ℝ) by ring]
  have hz0_norm : ‖z0‖ ≤ 2 := by
    have h1 : ‖z0‖ ≤ ‖z0 - e0‖ + ‖e0‖ := by
      have := norm_add_le (z0 - e0) e0; simpa using this
    have hk_le : (k : ℝ) ≤ (N_val : ℝ) := by exact_mod_cast hk.le
    have hsmall : 10 * (k : ℝ) / (B_val : ℝ) ≤ 1 := by
      have hNB : 10 * (N_val : ℝ) / (B_val : ℝ) ≤ 1 := by unfold N_val B_val; norm_num
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by norm_num : (0 : ℝ) ≤ 10)) hBpos.le
      linarith
    linarith
  have hδ_err : ‖z1 - wstep * z0‖ ≤ 2 / (B_val : ℝ) := by
    have h1 := complex_norm_le_abs_re_add_abs_im (z1 - wstep * z0)
    have hre_eq : (z1 - wstep * z0).re =
        ((B_val : ℝ) * (x1 : ℝ) - ((co_val : ℝ) * (x0 : ℝ) - (si_val : ℝ) * (y0 : ℝ))) / (B_val : ℝ) ^ 2 := by
      simp only [z1, wstep, z0, Complex.sub_re, Complex.mul_re]
      field_simp [hBpos.ne']
    have him_eq : (z1 - wstep * z0).im =
        ((B_val : ℝ) * (y1 : ℝ) - ((si_val : ℝ) * (x0 : ℝ) + (co_val : ℝ) * (y0 : ℝ))) / (B_val : ℝ) ^ 2 := by
      simp only [z1, wstep, z0, Complex.sub_im, Complex.mul_im]
      field_simp [hBpos.ne']
      ring
    have hx_loR : (B_val : ℝ) * (x1 : ℝ) ≤ (co_val : ℝ) * (x0 : ℝ) - (si_val : ℝ) * (y0 : ℝ) := by exact_mod_cast hx_lo
    have hx_hiR : (co_val : ℝ) * (x0 : ℝ) - (si_val : ℝ) * (y0 : ℝ) < (B_val : ℝ) * ((x1 : ℝ) + 1) := by exact_mod_cast hx_hi
    have hy_loR : (B_val : ℝ) * (y1 : ℝ) ≤ (si_val : ℝ) * (x0 : ℝ) + (co_val : ℝ) * (y0 : ℝ) := by exact_mod_cast hy_lo
    have hy_hiR : (si_val : ℝ) * (x0 : ℝ) + (co_val : ℝ) * (y0 : ℝ) < (B_val : ℝ) * ((y1 : ℝ) + 1) := by exact_mod_cast hy_hi
    have hre : |(z1 - wstep * z0).re| ≤ 1 / (B_val : ℝ) := by
      have habs : |(B_val : ℝ) * (x1 : ℝ) - ((co_val : ℝ) * (x0 : ℝ) - (si_val : ℝ) * (y0 : ℝ))| ≤ (B_val : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      rw [hre_eq, abs_div, abs_of_pos (pow_pos hBpos 2), div_le_div_iff₀ (pow_pos hBpos 2) hBpos]
      nlinarith [hBpos]
    have him : |(z1 - wstep * z0).im| ≤ 1 / (B_val : ℝ) := by
      have habs : |(B_val : ℝ) * (y1 : ℝ) - ((si_val : ℝ) * (x0 : ℝ) + (co_val : ℝ) * (y0 : ℝ))| ≤ (B_val : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      rw [him_eq, abs_div, abs_of_pos (pow_pos hBpos 2), div_le_div_iff₀ (pow_pos hBpos 2) hBpos]
      nlinarith [hBpos]
    linarith [show 2 / (B_val : ℝ) = 1 / (B_val : ℝ) + 1 / (B_val : ℝ) by ring]
  have hdecomp : z1 - e1 = estep * (z0 - e0) + (wstep - estep) * z0 + (z1 - wstep * z0) := by
    rw [he1_eq]; ring
  change ‖z1 - e1‖ ≤ 10 * ((k + 1 : ℕ) : ℝ) / (B_val : ℝ)
  rw [hdecomp]
  have htri1 := norm_add_le (estep * (z0 - e0) + (wstep - estep) * z0) (z1 - wstep * z0)
  have htri2 := norm_add_le (estep * (z0 - e0)) ((wstep - estep) * z0)
  have hm1 : ‖estep * (z0 - e0)‖ = ‖z0 - e0‖ := by rw [norm_mul, hestep_norm, one_mul]
  have hm2 : ‖(wstep - estep) * z0‖ ≤ 8 / (B_val : ℝ) := by
    rw [norm_mul]
    have := mul_le_mul hw_err hz0_norm (norm_nonneg z0) (by positivity)
    linarith [show (4 : ℝ) / (B_val : ℝ) * 2 = 8 / (B_val : ℝ) by ring]
  push_cast
  have hadd : 10 * ((k : ℝ) + 1) / (B_val : ℝ) = 10 * (k : ℝ) / (B_val : ℝ) + 8 / (B_val : ℝ) + 2 / (B_val : ℝ) := by
    ring
  linarith

/-! ## Section 3: Exact error bounds for `F_m` and `C_m` against `f(m/48)` and `k(m/48)` -/

private lemma F_approx_of_row {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N_val) {x y F : ℤ}
    (hrot : ‖(⟨(x : ℝ) / (B_val : ℝ), (y : ℝ) / (B_val : ℝ)⟩ : ℂ) -
             ⟨Real.cos ((m : ℝ) / 48), Real.sin ((m : ℝ) / 48)⟩‖ ≤ 10 * (m : ℝ) / (B_val : ℝ))
    (hFlo : (125 * B_val * (m : ℤ) ^ 5) * F ≤
      K_val * (c2H2 * (m : ℤ) ^ 3 * x + c3H3 * (m : ℤ) ^ 2 * y + c4H4 * (m : ℤ) * x + c5H5 * y))
    (hFhi : K_val * (c2H2 * (m : ℤ) ^ 3 * x + c3H3 * (m : ℤ) ^ 2 * y + c4H4 * (m : ℤ) * x + c5H5 * y) <
      (125 * B_val * (m : ℤ) ^ 5) * (F + 1)) :
    |(F : ℝ) / (K_val : ℝ) - f ((m : ℝ) / 48)| ≤ 2 / (K_val : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hBpos : (0 : ℝ) < (B_val : ℝ) := by unfold B_val; norm_num
  have hKpos : (0 : ℝ) < (K_val : ℝ) := by unfold K_val; norm_num
  have ht_ne : (m : ℝ) / 48 ≠ 0 := by positivity
  let t : ℝ := (m : ℝ) / 48
  let xR : ℝ := (x : ℝ) / (B_val : ℝ)
  let yR : ℝ := (y : ℝ) / (B_val : ℝ)
  let approxF : ℝ :=
    ((c2H2 : ℝ) * (m : ℝ) ^ 3 * xR + (c3H3 : ℝ) * (m : ℝ) ^ 2 * yR +
     (c4H4 : ℝ) * (m : ℝ) * xR + (c5H5 : ℝ) * yR) / (125 * (m : ℝ) ^ 5)
  have hf_eq : f t =
      ((c2H2 : ℝ) * (m : ℝ) ^ 3 * Real.cos t + (c3H3 : ℝ) * (m : ℝ) ^ 2 * Real.sin t +
       (c4H4 : ℝ) * (m : ℝ) * Real.cos t + (c5H5 : ℝ) * Real.sin t) / (125 * (m : ℝ) ^ 5) := by
    simp only [f, t, ht_ne, ↓reduceIte, c2H2, c3H3, c4H4, c5H5]
    field_simp [hmpos.ne']
    ring
  have hfloor : |(F : ℝ) / (K_val : ℝ) - approxF| ≤ 1 / (K_val : ℝ) := by
    have hden_pos : (0 : ℝ) < 125 * (B_val : ℝ) * (m : ℝ) ^ 5 := by positivity
    have hloR : (125 * (B_val : ℝ) * (m : ℝ) ^ 5) * (F : ℝ) ≤
        (K_val : ℝ) * ((c2H2 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) + (c3H3 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) +
          (c4H4 : ℝ) * (m : ℝ) * (x : ℝ) + (c5H5 : ℝ) * (y : ℝ)) := by exact_mod_cast hFlo
    have hhiR : (K_val : ℝ) * ((c2H2 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) + (c3H3 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) +
          (c4H4 : ℝ) * (m : ℝ) * (x : ℝ) + (c5H5 : ℝ) * (y : ℝ)) <
        (125 * (B_val : ℝ) * (m : ℝ) ^ 5) * ((F : ℝ) + 1) := by exact_mod_cast hFhi
    have htop_eq : approxF =
        ((c2H2 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) + (c3H3 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) +
         (c4H4 : ℝ) * (m : ℝ) * (x : ℝ) + (c5H5 : ℝ) * (y : ℝ)) / (125 * (B_val : ℝ) * (m : ℝ) ^ 5) := by
      dsimp only [approxF, xR, yR]; field_simp [hBpos.ne', hmpos.ne']
    rw [htop_eq, abs_le]
    have h1 : (F : ℝ) / (K_val : ℝ) ≤
        ((c2H2 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) + (c3H3 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) +
         (c4H4 : ℝ) * (m : ℝ) * (x : ℝ) + (c5H5 : ℝ) * (y : ℝ)) / (125 * (B_val : ℝ) * (m : ℝ) ^ 5) := by
      rw [div_le_div_iff₀ hKpos hden_pos]; linarith
    have h2 : ((c2H2 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) + (c3H3 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) +
         (c4H4 : ℝ) * (m : ℝ) * (x : ℝ) + (c5H5 : ℝ) * (y : ℝ)) / (125 * (B_val : ℝ) * (m : ℝ) ^ 5) ≤
        ((F : ℝ) + 1) / (K_val : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hKpos]; linarith
    constructor <;> linarith [show ((F : ℝ) + 1) / (K_val : ℝ) = (F : ℝ) / (K_val : ℝ) + 1 / (K_val : ℝ) by ring]
  have hcos_err : |xR - Real.cos t| ≤ 10 * (N_val : ℝ) / (B_val : ℝ) := by
    have hre := complex_abs_re_le_norm ((⟨xR, yR⟩ : ℂ) - ⟨Real.cos t, Real.sin t⟩)
    simp only [Complex.sub_re] at hre
    have hmle : (m : ℝ) ≤ (N_val : ℝ) := by exact_mod_cast hmN
    have hmul : 10 * (m : ℝ) / (B_val : ℝ) ≤ 10 * (N_val : ℝ) / (B_val : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hBpos.le
    exact (hre.trans hrot).trans hmul
  have hsin_err : |yR - Real.sin t| ≤ 10 * (N_val : ℝ) / (B_val : ℝ) := by
    have him := complex_abs_im_le_norm ((⟨xR, yR⟩ : ℂ) - ⟨Real.cos t, Real.sin t⟩)
    simp only [Complex.sub_im] at him
    have hmle : (m : ℝ) ≤ (N_val : ℝ) := by exact_mod_cast hmN
    have hmul : 10 * (m : ℝ) / (B_val : ℝ) ≤ 10 * (N_val : ℝ) / (B_val : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hBpos.le
    exact (him.trans hrot).trans hmul
  have hdiff : |approxF - f t| ≤ 1 / (K_val : ℝ) := by
    rw [hf_eq]
    dsimp only [approxF]
    have hrew : ((c2H2 : ℝ) * (m : ℝ) ^ 3 * xR + (c3H3 : ℝ) * (m : ℝ) ^ 2 * yR +
        (c4H4 : ℝ) * (m : ℝ) * xR + (c5H5 : ℝ) * yR) / (125 * (m : ℝ) ^ 5) -
        ((c2H2 : ℝ) * (m : ℝ) ^ 3 * Real.cos t + (c3H3 : ℝ) * (m : ℝ) ^ 2 * Real.sin t +
        (c4H4 : ℝ) * (m : ℝ) * Real.cos t + (c5H5 : ℝ) * Real.sin t) / (125 * (m : ℝ) ^ 5) =
        (((c2H2 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t) + (c3H3 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t)) +
         ((c4H4 : ℝ) * (m : ℝ) * (xR - Real.cos t) + (c5H5 : ℝ) * (yR - Real.sin t))) / (125 * (m : ℝ) ^ 5) := by
      ring
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 125 * (m : ℝ) ^ 5)]
    have hm3 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 5 := pow_le_pow_right₀ hm_ge1 (by omega)
    have hm2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 5 := pow_le_pow_right₀ hm_ge1 (by omega)
    have hm1' : (m : ℝ) ≤ (m : ℝ) ^ 5 := by simpa using pow_le_pow_right₀ hm_ge1 (show 1 ≤ 5 by omega)
    have h1m5 : (1 : ℝ) ≤ (m : ℝ) ^ 5 := one_le_pow₀ hm_ge1
    set δ := 10 * (N_val : ℝ) / (B_val : ℝ)
    have hδnn : 0 ≤ δ := by positivity
    have htri := abs_add_le
      ((c2H2 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t) + (c3H3 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t))
      ((c4H4 : ℝ) * (m : ℝ) * (xR - Real.cos t) + (c5H5 : ℝ) * (yR - Real.sin t))
    have htriA := abs_add_le ((c2H2 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t))
      ((c3H3 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t))
    have htriB := abs_add_le ((c4H4 : ℝ) * (m : ℝ) * (xR - Real.cos t))
      ((c5H5 : ℝ) * (yR - Real.sin t))
    have hb1 : |(c2H2 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t)| ≤ |(c2H2 : ℝ)| * (m : ℝ) ^ 5 * δ := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hmpos 3)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm3 (abs_nonneg _)) hcos_err (abs_nonneg _) (by positivity)
    have hb2 : |(c3H3 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t)| ≤ |(c3H3 : ℝ)| * (m : ℝ) ^ 5 * δ := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hmpos 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm2 (abs_nonneg _)) hsin_err (abs_nonneg _) (by positivity)
    have hb3 : |(c4H4 : ℝ) * (m : ℝ) * (xR - Real.cos t)| ≤ |(c4H4 : ℝ)| * (m : ℝ) ^ 5 * δ := by
      rw [abs_mul, abs_mul, abs_of_pos hmpos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm1' (abs_nonneg _)) hcos_err (abs_nonneg _) (by positivity)
    have hb4 : |(c5H5 : ℝ) * (yR - Real.sin t)| ≤ |(c5H5 : ℝ)| * (m : ℝ) ^ 5 * δ := by
      rw [abs_mul]
      have h1' : |(c5H5 : ℝ)| ≤ |(c5H5 : ℝ)| * (m : ℝ) ^ 5 := le_mul_of_one_le_right (abs_nonneg _) h1m5
      exact mul_le_mul h1' hsin_err (abs_nonneg _) (by positivity)
    have hnum : |((c2H2 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t) + (c3H3 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t)) +
        ((c4H4 : ℝ) * (m : ℝ) * (xR - Real.cos t) + (c5H5 : ℝ) * (yR - Real.sin t))| ≤
        (|(c2H2 : ℝ)| + |(c3H3 : ℝ)| + |(c4H4 : ℝ)| + |(c5H5 : ℝ)|) * δ * (m : ℝ) ^ 5 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 125 * (m : ℝ) ^ 5)
    have hcancel : (|(c2H2 : ℝ)| + |(c3H3 : ℝ)| + |(c4H4 : ℝ)| + |(c5H5 : ℝ)|) * δ * (m : ℝ) ^ 5 /
        (125 * (m : ℝ) ^ 5) =
        (|(c2H2 : ℝ)| + |(c3H3 : ℝ)| + |(c4H4 : ℝ)| + |(c5H5 : ℝ)|) * δ / 125 := by
      field_simp [hmpos.ne']
    have hconst : (|(c2H2 : ℝ)| + |(c3H3 : ℝ)| + |(c4H4 : ℝ)| + |(c5H5 : ℝ)|) * δ / 125 ≤ 1 / (K_val : ℝ) := by
      dsimp only [δ]; unfold c2H2 c3H3 c4H4 c5H5 N_val B_val K_val; norm_num
    linarith
  have htri := abs_sub_le ((F : ℝ) / (K_val : ℝ)) approxF (f t)
  dsimp only [t] at htri
  linarith [show 2 / (K_val : ℝ) = 1 / (K_val : ℝ) + 1 / (K_val : ℝ) by ring]

private lemma C_approx_of_row {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N_val) {x y C : ℤ}
    (hrot : ‖(⟨(x : ℝ) / (B_val : ℝ), (y : ℝ) / (B_val : ℝ)⟩ : ℂ) -
             ⟨Real.cos ((m : ℝ) / 48), Real.sin ((m : ℝ) / 48)⟩‖ ≤ 10 * (m : ℝ) / (B_val : ℝ))
    (hClo : (125 * B_val * (m : ℤ) ^ 6) * C ≤
      K_val * (d2H2 * (m : ℤ) ^ 4 * y + d3H3 * (m : ℤ) ^ 3 * x + d4H4 * (m : ℤ) ^ 2 * y +
        d5H5 * (m : ℤ) * x + d6H6 * y))
    (hChi : K_val * (d2H2 * (m : ℤ) ^ 4 * y + d3H3 * (m : ℤ) ^ 3 * x + d4H4 * (m : ℤ) ^ 2 * y +
        d5H5 * (m : ℤ) * x + d6H6 * y) <
      (125 * B_val * (m : ℤ) ^ 6) * (C + 1)) :
    |(C : ℝ) / (K_val : ℝ) - k ((m : ℝ) / 48)| ≤ 2 / (K_val : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hBpos : (0 : ℝ) < (B_val : ℝ) := by unfold B_val; norm_num
  have hKpos : (0 : ℝ) < (K_val : ℝ) := by unfold K_val; norm_num
  have ht_ne : (m : ℝ) / 48 ≠ 0 := by positivity
  let t : ℝ := (m : ℝ) / 48
  let xR : ℝ := (x : ℝ) / (B_val : ℝ)
  let yR : ℝ := (y : ℝ) / (B_val : ℝ)
  let approxC : ℝ :=
    ((d2H2 : ℝ) * (m : ℝ) ^ 4 * yR + (d3H3 : ℝ) * (m : ℝ) ^ 3 * xR +
     (d4H4 : ℝ) * (m : ℝ) ^ 2 * yR + (d5H5 : ℝ) * (m : ℝ) * xR + (d6H6 : ℝ) * yR) / (125 * (m : ℝ) ^ 6)
  have hk_eq : k t =
      ((d2H2 : ℝ) * (m : ℝ) ^ 4 * Real.sin t + (d3H3 : ℝ) * (m : ℝ) ^ 3 * Real.cos t +
       (d4H4 : ℝ) * (m : ℝ) ^ 2 * Real.sin t + (d5H5 : ℝ) * (m : ℝ) * Real.cos t +
       (d6H6 : ℝ) * Real.sin t) / (125 * (m : ℝ) ^ 6) := by
    rw [k_eq_explicit ht_ne]
    simp only [kExplicit, t, d2H2, d3H3, d4H4, d5H5, d6H6]
    field_simp [hmpos.ne']
    ring
  have hfloor : |(C : ℝ) / (K_val : ℝ) - approxC| ≤ 1 / (K_val : ℝ) := by
    have hden_pos : (0 : ℝ) < 125 * (B_val : ℝ) * (m : ℝ) ^ 6 := by positivity
    have hloR : (125 * (B_val : ℝ) * (m : ℝ) ^ 6) * (C : ℝ) ≤
        (K_val : ℝ) * ((d2H2 : ℝ) * (m : ℝ) ^ 4 * (y : ℝ) + (d3H3 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) +
          (d4H4 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) + (d5H5 : ℝ) * (m : ℝ) * (x : ℝ) + (d6H6 : ℝ) * (y : ℝ)) := by
      exact_mod_cast hClo
    have hhiR : (K_val : ℝ) * ((d2H2 : ℝ) * (m : ℝ) ^ 4 * (y : ℝ) + (d3H3 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) +
          (d4H4 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) + (d5H5 : ℝ) * (m : ℝ) * (x : ℝ) + (d6H6 : ℝ) * (y : ℝ)) <
        (125 * (B_val : ℝ) * (m : ℝ) ^ 6) * ((C : ℝ) + 1) := by exact_mod_cast hChi
    have htop_eq : approxC =
        ((d2H2 : ℝ) * (m : ℝ) ^ 4 * (y : ℝ) + (d3H3 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) +
         (d4H4 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) + (d5H5 : ℝ) * (m : ℝ) * (x : ℝ) + (d6H6 : ℝ) * (y : ℝ)) /
        (125 * (B_val : ℝ) * (m : ℝ) ^ 6) := by
      dsimp only [approxC, xR, yR]; field_simp [hBpos.ne', hmpos.ne']
    rw [htop_eq, abs_le]
    have h1 : (C : ℝ) / (K_val : ℝ) ≤
        ((d2H2 : ℝ) * (m : ℝ) ^ 4 * (y : ℝ) + (d3H3 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) +
         (d4H4 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) + (d5H5 : ℝ) * (m : ℝ) * (x : ℝ) + (d6H6 : ℝ) * (y : ℝ)) /
        (125 * (B_val : ℝ) * (m : ℝ) ^ 6) := by
      rw [div_le_div_iff₀ hKpos hden_pos]; linarith
    have h2 : ((d2H2 : ℝ) * (m : ℝ) ^ 4 * (y : ℝ) + (d3H3 : ℝ) * (m : ℝ) ^ 3 * (x : ℝ) +
         (d4H4 : ℝ) * (m : ℝ) ^ 2 * (y : ℝ) + (d5H5 : ℝ) * (m : ℝ) * (x : ℝ) + (d6H6 : ℝ) * (y : ℝ)) /
        (125 * (B_val : ℝ) * (m : ℝ) ^ 6) ≤ ((C : ℝ) + 1) / (K_val : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hKpos]; linarith
    constructor <;> linarith [show ((C : ℝ) + 1) / (K_val : ℝ) = (C : ℝ) / (K_val : ℝ) + 1 / (K_val : ℝ) by ring]
  have hcos_err : |xR - Real.cos t| ≤ 10 * (N_val : ℝ) / (B_val : ℝ) := by
    have hre := complex_abs_re_le_norm ((⟨xR, yR⟩ : ℂ) - ⟨Real.cos t, Real.sin t⟩)
    simp only [Complex.sub_re] at hre
    have hmle : (m : ℝ) ≤ (N_val : ℝ) := by exact_mod_cast hmN
    have hmul : 10 * (m : ℝ) / (B_val : ℝ) ≤ 10 * (N_val : ℝ) / (B_val : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hBpos.le
    exact (hre.trans hrot).trans hmul
  have hsin_err : |yR - Real.sin t| ≤ 10 * (N_val : ℝ) / (B_val : ℝ) := by
    have him := complex_abs_im_le_norm ((⟨xR, yR⟩ : ℂ) - ⟨Real.cos t, Real.sin t⟩)
    simp only [Complex.sub_im] at him
    have hmle : (m : ℝ) ≤ (N_val : ℝ) := by exact_mod_cast hmN
    have hmul : 10 * (m : ℝ) / (B_val : ℝ) ≤ 10 * (N_val : ℝ) / (B_val : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hBpos.le
    exact (him.trans hrot).trans hmul
  have hdiff : |approxC - k t| ≤ 1 / (K_val : ℝ) := by
    rw [hk_eq]
    dsimp only [approxC]
    have hrew : ((d2H2 : ℝ) * (m : ℝ) ^ 4 * yR + (d3H3 : ℝ) * (m : ℝ) ^ 3 * xR +
        (d4H4 : ℝ) * (m : ℝ) ^ 2 * yR + (d5H5 : ℝ) * (m : ℝ) * xR + (d6H6 : ℝ) * yR) / (125 * (m : ℝ) ^ 6) -
        ((d2H2 : ℝ) * (m : ℝ) ^ 4 * Real.sin t + (d3H3 : ℝ) * (m : ℝ) ^ 3 * Real.cos t +
        (d4H4 : ℝ) * (m : ℝ) ^ 2 * Real.sin t + (d5H5 : ℝ) * (m : ℝ) * Real.cos t +
        (d6H6 : ℝ) * Real.sin t) / (125 * (m : ℝ) ^ 6) =
        (((d2H2 : ℝ) * (m : ℝ) ^ 4 * (yR - Real.sin t) + (d3H3 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t)) +
         ((d4H4 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t) + (d5H5 : ℝ) * (m : ℝ) * (xR - Real.cos t)) +
         (d6H6 : ℝ) * (yR - Real.sin t)) / (125 * (m : ℝ) ^ 6) := by
      ring
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 125 * (m : ℝ) ^ 6)]
    have hm4 : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm_ge1 (by omega)
    have hm3 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm_ge1 (by omega)
    have hm2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm_ge1 (by omega)
    have hm1' : (m : ℝ) ≤ (m : ℝ) ^ 6 := by simpa using pow_le_pow_right₀ hm_ge1 (show 1 ≤ 6 by omega)
    have h1m6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm_ge1
    set δ := 10 * (N_val : ℝ) / (B_val : ℝ)
    have hδnn : 0 ≤ δ := by positivity
    have htri0 := abs_add_le
      (((d2H2 : ℝ) * (m : ℝ) ^ 4 * (yR - Real.sin t) + (d3H3 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t)) +
       ((d4H4 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t) + (d5H5 : ℝ) * (m : ℝ) * (xR - Real.cos t)))
      ((d6H6 : ℝ) * (yR - Real.sin t))
    have htri := abs_add_le
      ((d2H2 : ℝ) * (m : ℝ) ^ 4 * (yR - Real.sin t) + (d3H3 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t))
      ((d4H4 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t) + (d5H5 : ℝ) * (m : ℝ) * (xR - Real.cos t))
    have htriA := abs_add_le ((d2H2 : ℝ) * (m : ℝ) ^ 4 * (yR - Real.sin t))
      ((d3H3 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t))
    have htriB := abs_add_le ((d4H4 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t))
      ((d5H5 : ℝ) * (m : ℝ) * (xR - Real.cos t))
    have hb1 : |(d2H2 : ℝ) * (m : ℝ) ^ 4 * (yR - Real.sin t)| ≤ |(d2H2 : ℝ)| * (m : ℝ) ^ 6 * δ := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hmpos 4)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm4 (abs_nonneg _)) hsin_err (abs_nonneg _) (by positivity)
    have hb2 : |(d3H3 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t)| ≤ |(d3H3 : ℝ)| * (m : ℝ) ^ 6 * δ := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hmpos 3)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm3 (abs_nonneg _)) hcos_err (abs_nonneg _) (by positivity)
    have hb3 : |(d4H4 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t)| ≤ |(d4H4 : ℝ)| * (m : ℝ) ^ 6 * δ := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hmpos 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm2 (abs_nonneg _)) hsin_err (abs_nonneg _) (by positivity)
    have hb4 : |(d5H5 : ℝ) * (m : ℝ) * (xR - Real.cos t)| ≤ |(d5H5 : ℝ)| * (m : ℝ) ^ 6 * δ := by
      rw [abs_mul, abs_mul, abs_of_pos hmpos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm1' (abs_nonneg _)) hcos_err (abs_nonneg _) (by positivity)
    have hb5 : |(d6H6 : ℝ) * (yR - Real.sin t)| ≤ |(d6H6 : ℝ)| * (m : ℝ) ^ 6 * δ := by
      rw [abs_mul]
      have h1' : |(d6H6 : ℝ)| ≤ |(d6H6 : ℝ)| * (m : ℝ) ^ 6 := le_mul_of_one_le_right (abs_nonneg _) h1m6
      exact mul_le_mul h1' hsin_err (abs_nonneg _) (by positivity)
    have hnum : |(((d2H2 : ℝ) * (m : ℝ) ^ 4 * (yR - Real.sin t) + (d3H3 : ℝ) * (m : ℝ) ^ 3 * (xR - Real.cos t)) +
        ((d4H4 : ℝ) * (m : ℝ) ^ 2 * (yR - Real.sin t) + (d5H5 : ℝ) * (m : ℝ) * (xR - Real.cos t)) +
        (d6H6 : ℝ) * (yR - Real.sin t))| ≤
        (|(d2H2 : ℝ)| + |(d3H3 : ℝ)| + |(d4H4 : ℝ)| + |(d5H5 : ℝ)| + |(d6H6 : ℝ)|) * δ * (m : ℝ) ^ 6 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 125 * (m : ℝ) ^ 6)
    have hcancel : (|(d2H2 : ℝ)| + |(d3H3 : ℝ)| + |(d4H4 : ℝ)| + |(d5H5 : ℝ)| + |(d6H6 : ℝ)|) * δ * (m : ℝ) ^ 6 /
        (125 * (m : ℝ) ^ 6) =
        (|(d2H2 : ℝ)| + |(d3H3 : ℝ)| + |(d4H4 : ℝ)| + |(d5H5 : ℝ)| + |(d6H6 : ℝ)|) * δ / 125 := by
      field_simp [hmpos.ne']
    have hconst : (|(d2H2 : ℝ)| + |(d3H3 : ℝ)| + |(d4H4 : ℝ)| + |(d5H5 : ℝ)| + |(d6H6 : ℝ)|) * δ / 125 ≤
        1 / (K_val : ℝ) := by
      dsimp only [δ]; unfold d2H2 d3H3 d4H4 d5H5 d6H6 N_val B_val K_val; norm_num
    linarith
  have htri := abs_sub_le ((C : ℝ) / (K_val : ℝ)) approxC (k t)
  dsimp only [t] at htri
  linarith [show 2 / (K_val : ℝ) = 1 / (K_val : ℝ) + 1 / (K_val : ℝ) by ring]

/-! ## Section 4: Structural reflection of `checkChunk initState allRows = some finalState` -/

attribute [local irreducible] Sp07.Cert.allRows

private lemma finalState_vals :
    finalState.sumP = -45100024592 ∧
    finalState.sumMinP = -51341934101 ∧
    finalState.sumQ = 230403197487739 ∧
    finalState.sumVar = 848611541042 ∧
    finalState.qFirst = 22511890037 ∧
    finalState.qLast = 202622 ∧
    finalState.sumUpos = 8624724157738 ∧
    finalState.uNeg = 8624987190174 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma checkChunk_sound :
    ∀ (rows : List CertRow) (st st_end : CertState),
      checkChunk st rows = some st_end →
      st_end = rows.foldl nextState st ∧
      st_end.idx = st.idx + rows.length ∧
      ∀ (j : ℕ) (hj : j < rows.length),
        rowValid ((rows.take j).foldl nextState st) rows[j] = true := by
  intro rows
  induction rows with
  | nil =>
    intro st st_end h
    simp only [checkChunk, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp, fun j hj => by simp at hj⟩
  | cons r rs ih =>
    intro st st_end h
    simp only [checkChunk, checkStep] at h
    cases hv : rowValid st r with
    | false => simp [hv] at h
    | true =>
      simp only [hv, ↓reduceIte] at h
      obtain ⟨hfold, hidx, hvalid⟩ := ih (nextState st r) st_end h
      refine ⟨hfold, ?_, ?_⟩
      · simp only [List.length_cons]
        have : (nextState st r).idx = st.idx + 1 := rfl
        omega
      · intro j hj
        cases j with
        | zero => simpa using hv
        | succ k =>
          have hk : k < rs.length := Nat.lt_of_succ_lt_succ hj
          simpa [List.take_succ_cons, List.foldl_cons] using hvalid k hk

private lemma foldl_take_succ (rows : List CertRow) (st : CertState) {j : ℕ} (hj : j < rows.length) :
    (rows.take (j + 1)).foldl nextState st =
      nextState ((rows.take j).foldl nextState st) rows[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

private lemma foldl_idx (rows : List CertRow) (st : CertState) :
    (rows.foldl nextState st).idx = st.idx + rows.length := by
  induction rows generalizing st with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    have : (nextState st r).idx = st.idx + 1 := rfl
    omega

private lemma allRows_len : allRows.length = N_val := by
  have ⟨_, hidx, _⟩ := checkChunk_sound allRows initState finalState check_allRows
  have h1 : finalState.idx = N_val := rfl
  have h2 : initState.idx = 0 := rfl
  omega

private def certRowAt (i : Fin N_val) : CertRow :=
  allRows[i.1]'(by rw [allRows_len]; exact i.2)

private def certStateAt (k : ℕ) : CertState :=
  (allRows.take k).foldl nextState initState

private lemma certStateAt_zero : certStateAt 0 = initState := rfl

private lemma certStateAt_final : certStateAt N_val = finalState := by
  unfold certStateAt
  have htake : allRows.take N_val = allRows := by
    rw [← allRows_len]; exact List.take_length
  rw [htake]
  exact (checkChunk_sound allRows initState finalState check_allRows).1.symm

private lemma certStateAt_succ (i : Fin N_val) :
    certStateAt (i.1 + 1) = nextState (certStateAt i.1) (certRowAt i) := by
  unfold certStateAt certRowAt
  exact foldl_take_succ allRows initState (by rw [allRows_len]; exact i.2)

private lemma certStateAt_idx {k : ℕ} (hk : k ≤ N_val) : (certStateAt k).idx = k := by
  unfold certStateAt
  rw [foldl_idx, List.length_take, allRows_len]
  have h0 : initState.idx = 0 := rfl
  omega

private lemma certRowValid (i : Fin N_val) :
    rowValid (certStateAt i.1) (certRowAt i) = true := by
  exact (checkChunk_sound allRows initState finalState check_allRows).2.2 i.1
    (by rw [allRows_len]; exact i.2)

private lemma bool_and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private lemma ile_true {x y : ℤ} (h : ile x y = true) : x ≤ y := of_decide_eq_true h
private lemma ilt_true {x y : ℤ} (h : ilt x y = true) : x < y := of_decide_eq_true h

/-! ## Section 5: Unpacking `rowValid` and proving rotation/kernel invariants -/

private lemma cert_rot_err : ∀ (k : ℕ), k ≤ N_val →
    ‖(⟨((certStateAt k).prevX : ℝ) / (B_val : ℝ), ((certStateAt k).prevY : ℝ) / (B_val : ℝ)⟩ : ℂ) -
      ⟨Real.cos ((k : ℝ) / 48), Real.sin ((k : ℝ) / 48)⟩‖ ≤ 10 * (k : ℝ) / (B_val : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hBne : (B_val : ℝ) ≠ 0 := by unfold B_val; norm_num
    have hx0 : ((certStateAt 0).prevX : ℝ) / (B_val : ℝ) = 1 := by
      change (B_val : ℝ) / (B_val : ℝ) = 1; exact div_self hBne
    have hy0 : ((certStateAt 0).prevY : ℝ) / (B_val : ℝ) = 0 := by
      change (0 : ℝ) / (B_val : ℝ) = 0; simp
    rw [hx0, hy0]
    simp [Real.cos_zero, Real.sin_zero]
  | succ k ih =>
    intro hk
    have hklt : k < N_val := by omega
    let i : Fin N_val := ⟨k, hklt⟩
    have hv := certRowValid i
    unfold rowValid at hv
    dsimp only [i] at hv
    simp only [certStateAt_idx hklt.le] at hv
    obtain ⟨h1, _⟩ := bool_and_split hv
    obtain ⟨h2, _⟩ := bool_and_split h1
    obtain ⟨h3, _⟩ := bool_and_split h2
    obtain ⟨h4, _⟩ := bool_and_split h3
    obtain ⟨h5, _⟩ := bool_and_split h4
    obtain ⟨h6, _⟩ := bool_and_split h5
    obtain ⟨h7, _⟩ := bool_and_split h6
    obtain ⟨_, hRot⟩ := bool_and_split h7
    obtain ⟨hRot3, hy_hi⟩ := bool_and_split hRot
    obtain ⟨hRot2, hy_lo⟩ := bool_and_split hRot3
    obtain ⟨hx_lo, hx_hi⟩ := bool_and_split hRot2
    have hst : certStateAt (k + 1) = nextState (certStateAt k) (certRowAt i) := certStateAt_succ i
    have hpx : (certStateAt (k + 1)).prevX = (certRowAt i).x := by rw [hst]; rfl
    have hpy : (certStateAt (k + 1)).prevY = (certRowAt i).y := by rw [hst]; rfl
    rw [hpx, hpy]
    exact rot_step_bound hklt (ih hklt.le) (ile_true hx_lo) (ilt_true hx_hi)
      (ile_true hy_lo) (ilt_true hy_hi)

private lemma cert_F_approx (k : ℕ) (hk : k ≤ N_val) :
    |((certStateAt k).prevF : ℝ) / (K_val : ℝ) - f ((k : ℝ) / 48)| ≤ 2 / (K_val : ℝ) := by
  cases k with
  | zero =>
    have hKne : (K_val : ℝ) ≠ 0 := by unfold K_val; norm_num
    have hKpos : (0 : ℝ) < (K_val : ℝ) := by unfold K_val; norm_num
    have h0 : ((certStateAt 0).prevF : ℝ) / (K_val : ℝ) = 1 := by
      change (K_val : ℝ) / (K_val : ℝ) = 1; exact div_self hKne
    rw [h0]
    simp only [Nat.cast_zero, zero_div, f, ↓reduceIte, sub_self, abs_zero]
    positivity
  | succ k =>
    have hklt : k < N_val := by omega
    let i : Fin N_val := ⟨k, hklt⟩
    have hv := certRowValid i
    unfold rowValid at hv
    dsimp only [i] at hv
    simp only [certStateAt_idx hklt.le] at hv
    obtain ⟨h1, _⟩ := bool_and_split hv
    obtain ⟨h2, _⟩ := bool_and_split h1
    obtain ⟨h3, _⟩ := bool_and_split h2
    obtain ⟨h4, _⟩ := bool_and_split h3
    obtain ⟨h5, _⟩ := bool_and_split h4
    obtain ⟨h6, _⟩ := bool_and_split h5
    obtain ⟨h7, hF⟩ := bool_and_split h6
    obtain ⟨hFlo, hFhi⟩ := bool_and_split hF
    have hst : certStateAt (k + 1) = nextState (certStateAt k) (certRowAt i) := certStateAt_succ i
    have hpF : (certStateAt (k + 1)).prevF = (certRowAt i).F := by rw [hst]; rfl
    have hpx : (certStateAt (k + 1)).prevX = (certRowAt i).x := by rw [hst]; rfl
    have hpy : (certStateAt (k + 1)).prevY = (certRowAt i).y := by rw [hst]; rfl
    have hrot := cert_rot_err (k + 1) hk
    rw [hpx, hpy] at hrot
    rw [hpF]
    have hFlo' : (125 * B_val * ((k + 1 : ℕ) : ℤ) ^ 5) * (certRowAt i).F ≤
        K_val * (c2H2 * ((k + 1 : ℕ) : ℤ) ^ 3 * (certRowAt i).x +
          c3H3 * ((k + 1 : ℕ) : ℤ) ^ 2 * (certRowAt i).y +
          c4H4 * ((k + 1 : ℕ) : ℤ) * (certRowAt i).x + c5H5 * (certRowAt i).y) := by
      have := ile_true hFlo; simpa only [Int.ofNat_eq_natCast, pow_succ, pow_zero, one_mul, mul_assoc] using this
    have hFhi' : K_val * (c2H2 * ((k + 1 : ℕ) : ℤ) ^ 3 * (certRowAt i).x +
          c3H3 * ((k + 1 : ℕ) : ℤ) ^ 2 * (certRowAt i).y +
          c4H4 * ((k + 1 : ℕ) : ℤ) * (certRowAt i).x + c5H5 * (certRowAt i).y) <
        (125 * B_val * ((k + 1 : ℕ) : ℤ) ^ 5) * ((certRowAt i).F + 1) := by
      have := ilt_true hFhi; simpa only [Int.ofNat_eq_natCast, pow_succ, pow_zero, one_mul, mul_assoc] using this
    exact F_approx_of_row (Nat.succ_pos k) hk hrot hFlo' hFhi'

private lemma cert_C_approx (m : ℕ) (hm : m ≤ N_val) :
    |((certStateAt m).prevC : ℝ) / (K_val : ℝ) - k ((m : ℝ) / 48)| ≤ 2 / (K_val : ℝ) := by
  cases m with
  | zero =>
    have hKpos : (0 : ℝ) < (K_val : ℝ) := by unfold K_val; norm_num
    have h0 : ((certStateAt 0).prevC : ℝ) / (K_val : ℝ) = 0 := by
      change (0 : ℝ) / (K_val : ℝ) = 0; simp
    have hk0 : Sp07.k (0 : ℝ) = 0 := by unfold Sp07.k; simp
    rw [h0, Nat.cast_zero, zero_div, hk0, sub_self, abs_zero]
    positivity
  | succ m =>
    have hmlt : m < N_val := by omega
    let i : Fin N_val := ⟨m, hmlt⟩
    have hv := certRowValid i
    unfold rowValid at hv
    dsimp only [i] at hv
    simp only [certStateAt_idx hmlt.le] at hv
    obtain ⟨h1, _⟩ := bool_and_split hv
    obtain ⟨h2, _⟩ := bool_and_split h1
    obtain ⟨h3, _⟩ := bool_and_split h2
    obtain ⟨h4, _⟩ := bool_and_split h3
    obtain ⟨h5, _⟩ := bool_and_split h4
    obtain ⟨h6, hC⟩ := bool_and_split h5
    obtain ⟨hClo, hChi⟩ := bool_and_split hC
    have hst : certStateAt (m + 1) = nextState (certStateAt m) (certRowAt i) := certStateAt_succ i
    have hpC : (certStateAt (m + 1)).prevC = (certRowAt i).C := by rw [hst]; rfl
    have hpx : (certStateAt (m + 1)).prevX = (certRowAt i).x := by rw [hst]; rfl
    have hpy : (certStateAt (m + 1)).prevY = (certRowAt i).y := by rw [hst]; rfl
    have hrot := cert_rot_err (m + 1) hm
    rw [hpx, hpy] at hrot
    rw [hpC]
    have hClo' : (125 * B_val * ((m + 1 : ℕ) : ℤ) ^ 6) * (certRowAt i).C ≤
        K_val * (d2H2 * ((m + 1 : ℕ) : ℤ) ^ 4 * (certRowAt i).y +
          d3H3 * ((m + 1 : ℕ) : ℤ) ^ 3 * (certRowAt i).x +
          d4H4 * ((m + 1 : ℕ) : ℤ) ^ 2 * (certRowAt i).y +
          d5H5 * ((m + 1 : ℕ) : ℤ) * (certRowAt i).x + d6H6 * (certRowAt i).y) := by
      have := ile_true hClo; simpa only [Int.ofNat_eq_natCast, pow_succ, pow_zero, one_mul, mul_assoc] using this
    have hChi' : K_val * (d2H2 * ((m + 1 : ℕ) : ℤ) ^ 4 * (certRowAt i).y +
          d3H3 * ((m + 1 : ℕ) : ℤ) ^ 3 * (certRowAt i).x +
          d4H4 * ((m + 1 : ℕ) : ℤ) ^ 2 * (certRowAt i).y +
          d5H5 * ((m + 1 : ℕ) : ℤ) * (certRowAt i).x + d6H6 * (certRowAt i).y) <
        (125 * B_val * ((m + 1 : ℕ) : ℤ) ^ 6) * ((certRowAt i).C + 1) := by
      have := ilt_true hChi; simpa only [Int.ofNat_eq_natCast, pow_succ, pow_zero, one_mul, mul_assoc] using this
    exact C_approx_of_row (Nat.succ_pos m) hm hrot hClo' hChi'

/-! ## Section 6: Accumulator identities for `finalState` -/

private lemma certStateAt_accumulators : ∀ (k : ℕ) (hk : k ≤ N_val),
    (certStateAt k).sumP = (∑ i ∈ Finset.range k, if h : i < N_val then (certRowAt ⟨i, h⟩).p else 0) ∧
    (certStateAt k).sumMinP = (∑ i ∈ Finset.range k, if h : i < N_val then min (certRowAt ⟨i, h⟩).p 0 else 0) ∧
    (certStateAt k).sumQ = (∑ i ∈ Finset.range k, if h : i < N_val then (certRowAt ⟨i, h⟩).q else 0) ∧
    (certStateAt k).sumVar = (∑ i ∈ Finset.range k, if h : i < N_val then |(certRowAt ⟨i, h⟩).C - (certStateAt i).prevC| else 0) ∧
    (certStateAt k).sumUpos = (∑ i ∈ Finset.range k, if h : i < N_val then (if i = 117 then 0 else (certRowAt ⟨i, h⟩).u) else 0) ∧
    (certStateAt k).uNeg = (if 117 < k then (certRowAt ⟨117, by decide⟩).u else 0) ∧
    (certStateAt k).qFirst = (if 0 < k then (certRowAt ⟨0, by decide⟩).q else 0) ∧
    (certStateAt k).qLast = (if N_val - 2 < k then (certRowAt ⟨N_val - 2, by decide⟩).q else 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro hk
    have hklt : k < N_val := by omega
    obtain ⟨hP, hMP, hQ, hV, hUp, hUn, hQF, hQL⟩ := ih hklt.le
    let i : Fin N_val := ⟨k, hklt⟩
    have hst : certStateAt (k + 1) = nextState (certStateAt k) (certRowAt i) := certStateAt_succ i
    have hidx : (certStateAt k).idx = k := certStateAt_idx hklt.le
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst, Finset.sum_range_succ, ← hP]; simp only [hklt, ↓reduceDIte]; rfl
    · rw [hst, Finset.sum_range_succ, ← hMP]
      simp only [hklt, ↓reduceDIte]
      change (certStateAt k).sumMinP + (if ilt (certRowAt ⟨k, hklt⟩).p 0 then (certRowAt ⟨k, hklt⟩).p else 0) = _
      congr 1
      unfold ilt
      by_cases hp : (certRowAt ⟨k, hklt⟩).p < 0
      · simp only [hp, decide_true, ↓reduceIte]; exact (min_eq_left hp.le).symm
      · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (min_eq_right (not_lt.mp hp)).symm
    · rw [hst, Finset.sum_range_succ, ← hQ]; simp only [hklt, ↓reduceDIte]; rfl
    · rw [hst, Finset.sum_range_succ, ← hV]
      simp only [hklt, ↓reduceDIte]
      change (certStateAt k).sumVar +
        (if ilt (certRowAt ⟨k, hklt⟩).C (certStateAt k).prevC then (certStateAt k).prevC - (certRowAt ⟨k, hklt⟩).C
         else (certRowAt ⟨k, hklt⟩).C - (certStateAt k).prevC) = _
      congr 1
      unfold ilt
      by_cases hc : (certRowAt ⟨k, hklt⟩).C < (certStateAt k).prevC
      · simp only [hc, decide_true, ↓reduceIte]
        rw [abs_of_neg (sub_neg.mpr hc)]; ring
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hc))]
    · rw [hst, Finset.sum_range_succ, ← hUp]
      simp only [hklt, ↓reduceDIte]
      change (if (certStateAt k).idx == 117 then (certStateAt k).sumUpos
        else (certStateAt k).sumUpos + (certRowAt i).u) = _
      rw [hidx]
      dsimp only [i]
      by_cases h117 : k = 117
      · subst h117; simp
      · simp [h117]
    · rw [hst]
      change (if (certStateAt k).idx == 117 then (certRowAt i).u else (certStateAt k).uNeg) = _
      rw [hidx, hUn]
      by_cases h117 : k = 117
      · subst h117; simp [i]
      · have hiff : (117 < k + 1) ↔ (117 < k) := by omega
        simp [h117, hiff]
    · rw [hst]
      change (if (certStateAt k).idx == 0 then (certRowAt i).q else (certStateAt k).qFirst) = _
      rw [hidx, hQF]
      cases k with
      | zero => simp [i]
      | succ k' => simp
    · rw [hst]
      change (if (certStateAt k).idx == N_val - 2 then (certRowAt i).q else (certStateAt k).qLast) = _
      rw [hidx, hQL]
      by_cases hlast : k = N_val - 2
      · subst hlast; simp [i]
      · have hiff : (N_val - 2 < k + 1) ↔ (N_val - 2 < k) := by omega
        simp [hlast, hiff]

private lemma sum_fin_eq_range_dite {α : Type*} [AddCommMonoid α] (f : Fin N_val → α) :
    (∑ i : Fin N_val, f i) = ∑ i ∈ Finset.range N_val, if h : i < N_val then f ⟨i, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < N_val then f ⟨i, h⟩ else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

/-! ## Section 7: The Certified Vector Lemma (`D = 100000 / 148999`) -/

/-- Certified Vector Lemma for `DConst = 100000 / 148999`:
    for any unitary `F, G`, eigenvalues `α, β`, and unit vector `x`,
    if `J(F D_α Fᴴ - G D_β Gᴴ) ≤ 100000 / 148999`, then
    `10⁻⁵ < ‖∫ t in Ioi 0, k t • mFlow F G α β x t‖`. -/
theorem certified_vector_lemma {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖Matrix.toEuclideanLin E w‖ ^ 2 + ‖Matrix.toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * DConst ^ 2 * ‖w‖ ^ 2) :
    (1 : ℝ) / 10 ^ 5 < ‖∫ t in Ioi (0 : ℝ), k t • mFlow F G α β x t‖ := by
  have hN : 2 ≤ N_val := by decide
  let b : ℝ := 1 / (H_val : ℝ)
  have hb : 0 < b := by dsimp only [b]; unfold H_val; norm_num
  have hNb : (N_val : ℝ) * b = 900 := by dsimp only [b]; unfold N_val H_val; norm_num
  have hSpos : (0 : ℝ) < (S_val : ℝ) := by unfold S_val; norm_num
  have hWpos : (0 : ℝ) < (W_val : ℝ) := by unfold W_val; norm_num
  have hKpos : (0 : ℝ) < (K_val : ℝ) := by unfold K_val; norm_num
  have hGSpos : (0 : ℝ) < (GS_val : ℝ) := by unfold GS_val; norm_num
  have hRpos : (0 : ℝ) < (R_val : ℝ) := by unfold R_val; norm_num
  let pCert : Fin N_val → ℝ := fun i => ((certRowAt i).p : ℝ) / (S_val : ℝ)
  let qCert : Fin (N_val - 1) → ℝ := fun j => ((certRowAt ⟨j.1, by omega⟩).q : ℝ) / (S_val : ℝ)
  let A_loCert : Fin N_val → ℝ := fun i => ((certRowAt i).A : ℝ) / ((S_val : ℝ) * (W_val : ℝ))
  let aCert : Fin N_val → ℝ := fun i => ((certRowAt i).a : ℝ) / ((S_val : ℝ) * (W_val : ℝ))
  let bCert : Fin N_val → ℝ := fun i => ((certRowAt i).b : ℝ) / ((S_val : ℝ) * (W_val : ℝ))
  let gCert : Fin N_val → ℝ := fun i => ((certRowAt i).g : ℝ) / (GS_val : ℝ)
  let m_neg : Fin N_val := ⟨117, by decide⟩
  let V_bnd : ℝ := ((finalState.sumVar : ℝ) + 4 * (N_val : ℝ)) / (K_val : ℝ) + 10 / (H_val : ℝ)
  let err_κ : ℝ := 4 * (N_val : ℝ) / (K_val : ℝ) + (N_val : ℝ) / (2 * (GS_val : ℝ))
  let ε_bnd : ℝ := (1151 : ℝ) / 1000000
  -- Extract individual boolean checks for every cell i
  have hchecks : ∀ i : Fin N_val,
      (if i.1 + 1 < N_val then 0 < (certRowAt i).q else (certRowAt i).q = 0) ∧
      ((certRowAt i).A * ((6 * (i.1 : ℤ) * (i.1 : ℤ) + 4 * (i.1 : ℤ) + 1) *
          (if i.1 + 1 < N_val then (certRowAt i).q else (certStateAt i.1).prevQ) +
        (6 * (i.1 : ℤ) * (i.1 : ℤ) + 8 * (i.1 : ℤ) + 3) *
          (if i.1 = 0 then (certRowAt i).q else (certStateAt i.1).prevQ)) ≤
        12 * W_val * (if i.1 = 0 then (certRowAt i).q else (certStateAt i.1).prevQ) *
          (if i.1 + 1 < N_val then (certRowAt i).q else (certStateAt i.1).prevQ)) ∧
      (0 < (certRowAt i).a ∧
        (if i.1 = 0 then
          (certRowAt i).a ≤ ((certRowAt i).p + (certStateAt i.1).prevQ + (certRowAt i).q) * W_val + (certRowAt i).A
        else
          (certRowAt i).a * (certStateAt i.1).prevA + (W_val * (certStateAt i.1).prevQ) * (W_val * (certStateAt i.1).prevQ) ≤
            (((certRowAt i).p + (certStateAt i.1).prevQ + (certRowAt i).q) * W_val + (certRowAt i).A) * (certStateAt i.1).prevA)) ∧
      ((if i.1 = 117 then (certRowAt i).b < 0 else 0 < (certRowAt i).b) ∧
        (if i.1 = 0 then
          (certRowAt i).b ≤ ((certRowAt i).p + (certStateAt i.1).prevQ + (certRowAt i).q) * W_val
        else if 0 < (certStateAt i.1).prevB then
          (certRowAt i).b * (certStateAt i.1).prevB + (W_val * (certStateAt i.1).prevQ) * (W_val * (certStateAt i.1).prevQ) ≤
            (((certRowAt i).p + (certStateAt i.1).prevQ + (certRowAt i).q) * W_val) * (certStateAt i.1).prevB
        else
          (certRowAt i).b * (-(certStateAt i.1).prevB) - (W_val * (certStateAt i.1).prevQ) * (W_val * (certStateAt i.1).prevQ) ≤
            (((certRowAt i).p + (certStateAt i.1).prevQ + (certRowAt i).q) * W_val) * (-(certStateAt i.1).prevB))) ∧
      (if i.1 = 0 then
        (certRowAt i).g = ((certStateAt i.1).prevF - (certRowAt i).F) * GS_over_K
      else
        (let diff := ((certRowAt i).g - ((certStateAt i.1).prevF - (certRowAt i).F) * GS_over_K) * (certStateAt i.1).prevB -
          (W_val * (certStateAt i.1).prevQ) * (certStateAt i.1).prevG;
         let absB := if 0 < (certStateAt i.1).prevB then (certStateAt i.1).prevB else -(certStateAt i.1).prevB;
         -absB ≤ 2 * diff ∧ 2 * diff ≤ absB)) ∧
      (if i.1 = 117 then (certRowAt i).u * (-(certRowAt i).b) ≤ (certRowAt i).g * (certRowAt i).g
       else (certRowAt i).g * (certRowAt i).g ≤ (certRowAt i).u * (certRowAt i).b) := by
    intro i
    have hv := certRowValid i
    unfold rowValid at hv
    simp only [certStateAt_idx i.2.le] at hv
    obtain ⟨h1, hokU⟩ := bool_and_split hv
    obtain ⟨h2, hokG⟩ := bool_and_split h1
    obtain ⟨h3, hokRad⟩ := bool_and_split h2
    obtain ⟨h4, hokAng⟩ := bool_and_split h3
    obtain ⟨h5, hokA⟩ := bool_and_split h4
    obtain ⟨h6, _⟩ := bool_and_split h5
    obtain ⟨h7, _⟩ := bool_and_split h6
    obtain ⟨hokQ, _⟩ := bool_and_split h7
    obtain ⟨_, hq_sign⟩ := bool_and_split hokQ
    obtain ⟨ha_pos_b, ha_dom_b⟩ := bool_and_split hokAng
    obtain ⟨hb_sign_b, hb_dom_b⟩ := bool_and_split hokRad
    refine ⟨?_, ?_, ⟨ilt_true ha_pos_b, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · split_ifs at hq_sign ⊢
      · exact ilt_true hq_sign
      · exact beq_iff_eq.mp hq_sign
    · have hA := ile_true hokA
      simpa only [beq_iff_eq, Int.ofNat_eq_natCast] using hA
    · split_ifs with h0
      · rw [if_pos (beq_iff_eq.mpr h0)] at ha_dom_b
        exact ile_true ha_dom_b
      · rw [if_neg (fun h => h0 (beq_iff_eq.mp h))] at ha_dom_b
        exact ile_true ha_dom_b
    · split_ifs with h117
      · rw [if_pos (beq_iff_eq.mpr h117)] at hb_sign_b
        exact ilt_true hb_sign_b
      · rw [if_neg (fun h => h117 (beq_iff_eq.mp h))] at hb_sign_b
        exact ilt_true hb_sign_b
    · split_ifs with h0 hbp
      · rw [if_pos (beq_iff_eq.mpr h0)] at hb_dom_b
        exact ile_true hb_dom_b
      · rw [if_neg (fun h => h0 (beq_iff_eq.mp h))] at hb_dom_b
        have hbp_b : ilt 0 (certStateAt i.1).prevB = true := decide_eq_true hbp
        rw [if_pos hbp_b] at hb_dom_b
        exact ile_true hb_dom_b
      · rw [if_neg (fun h => h0 (beq_iff_eq.mp h))] at hb_dom_b
        have hbp_b : ilt 0 (certStateAt i.1).prevB = false := decide_eq_false hbp
        rw [if_neg (by rw [hbp_b]; decide)] at hb_dom_b
        exact ile_true hb_dom_b
    · split_ifs with h0 hbp
      · rw [if_pos (beq_iff_eq.mpr h0)] at hokG
        exact beq_iff_eq.mp hokG
      · rw [if_neg (fun h => h0 (beq_iff_eq.mp h))] at hokG
        dsimp only at hokG ⊢
        obtain ⟨hg1, hg2⟩ := bool_and_split hokG
        have hbp_b : ilt 0 (certStateAt i.1).prevB = true := decide_eq_true hbp
        rw [if_pos hbp_b] at hg1 hg2
        exact ⟨ile_true hg1, ile_true hg2⟩
      · rw [if_neg (fun h => h0 (beq_iff_eq.mp h))] at hokG
        dsimp only at hokG ⊢
        obtain ⟨hg1, hg2⟩ := bool_and_split hokG
        have hbp_b : ilt 0 (certStateAt i.1).prevB = false := decide_eq_false hbp
        rw [if_neg (by rw [hbp_b]; decide)] at hg1 hg2
        exact ⟨ile_true hg1, ile_true hg2⟩
    · split_ifs with h117
      · rw [if_pos (beq_iff_eq.mpr h117)] at hokU
        exact ile_true hokU
      · rw [if_neg (fun h => h117 (beq_iff_eq.mp h))] at hokU
        exact ile_true hokU
  -- Prev-field helper identities for i > 0
  have hprev_eq : ∀ (i : Fin N_val) (h : 0 < i.1),
      (certStateAt i.1).prevQ = (certRowAt ⟨i.1 - 1, by omega⟩).q ∧
      (certStateAt i.1).prevA = (certRowAt ⟨i.1 - 1, by omega⟩).a ∧
      (certStateAt i.1).prevB = (certRowAt ⟨i.1 - 1, by omega⟩).b ∧
      (certStateAt i.1).prevG = (certRowAt ⟨i.1 - 1, by omega⟩).g := by
    intro i hi
    have h1 : i.1 = (i.1 - 1) + 1 := by omega
    have hst : certStateAt i.1 = nextState (certStateAt (i.1 - 1)) (certRowAt ⟨i.1 - 1, by omega⟩) := by
      conv_lhs => rw [h1]
      exact certStateAt_succ ⟨i.1 - 1, by omega⟩
    rw [hst]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hqL_eq : ∀ i : Fin N_val, qLeft qCert i = ((certStateAt i.1).prevQ : ℝ) / (S_val : ℝ) := by
    intro i
    unfold qLeft
    by_cases h : 0 < i.1
    · simp only [h, ↓reduceDIte, qCert, (hprev_eq i h).1]
    · have hi0 : i.1 = 0 := by omega
      rw [dif_neg h, hi0, certStateAt_zero]
      change (0 : ℝ) = (0 : ℝ) / (S_val : ℝ); simp
  have hqR_eq : ∀ i : Fin N_val, qRight qCert i = ((certRowAt i).q : ℝ) / (S_val : ℝ) := by
    intro i
    unfold qRight
    by_cases h : i.1 + 1 < N_val
    · simp only [h, ↓reduceDIte, qCert]
    · have hq0 := (hchecks i).1
      simp only [h, ↓reduceIte] at hq0
      simp only [h, ↓reduceDIte, hq0, Int.cast_zero, zero_div]
  -- Verify all hypotheses of vector_lemma_of_certificate
  have hq : ∀ j : Fin (N_val - 1), 0 < qCert j := fun j => by
    have hlt : j.1 + 1 < N_val := by omega
    have h1 := (hchecks ⟨j.1, by omega⟩).1
    simp only [hlt, ↓reduceIte] at h1
    have h1R : (0 : ℝ) < ((certRowAt ⟨j.1, by omega⟩).q : ℝ) := by exact_mod_cast h1
    exact div_pos h1R hSpos
  have hA_le : ∀ i : Fin N_val, A_loCert i ≤ angularDiag hN qCert i := by
    intro i
    have hA_int := (hchecks i).2.1
    set lq : ℤ := if i.1 = 0 then (certRowAt i).q else (certStateAt i.1).prevQ
    set rq : ℤ := if i.1 + 1 < N_val then (certRowAt i).q else (certStateAt i.1).prevQ
    have hlq_eq : (lq : ℝ) / (S_val : ℝ) = qEll hN qCert i := by
      unfold qEll
      by_cases h0 : i.1 = 0
      · have hnot : ¬(0 < i.1) := by omega
        dsimp only [lq]
        rw [if_pos h0, dif_neg hnot]
        dsimp only [qCert]
        exact congrArg (fun j : Fin N_val => ((certRowAt j).q : ℝ) / (S_val : ℝ)) (Fin.ext h0)
      · have hpos : 0 < i.1 := by omega
        dsimp only [lq]
        rw [if_neg h0, dif_pos hpos, (hprev_eq i hpos).1]
    have hrq_eq : (rq : ℝ) / (S_val : ℝ) = qArr hN qCert i := by
      unfold qArr
      by_cases hlt : i.1 + 1 < N_val
      · dsimp only [rq]
        rw [if_pos hlt, dif_pos hlt]
      · have hpos : 0 < i.1 := by omega
        have hi_sub : i.1 - 1 = N_val - 2 := by omega
        dsimp only [rq]
        rw [if_neg hlt, dif_neg hlt, (hprev_eq i hpos).1]
        dsimp only [qCert]
        exact congrArg (fun j : Fin N_val => ((certRowAt j).q : ℝ) / (S_val : ℝ)) (Fin.ext hi_sub)
    have hlq_pos : (0 : ℝ) < (lq : ℝ) := by
      have h1 := qEll_pos hN hq i
      rw [← hlq_eq] at h1
      exact (div_pos_iff_of_pos_right hSpos).mp h1
    have hrq_pos : (0 : ℝ) < (rq : ℝ) := by
      have h1 := qArr_pos hN hq i
      rw [← hrq_eq] at h1
      exact (div_pos_iff_of_pos_right hSpos).mp h1
    have hA_R : ((certRowAt i).A : ℝ) *
        ((6 * (i.1 : ℝ) ^ 2 + 4 * (i.1 : ℝ) + 1) * (rq : ℝ) +
         (6 * (i.1 : ℝ) ^ 2 + 8 * (i.1 : ℝ) + 3) * (lq : ℝ)) ≤
        12 * (W_val : ℝ) * (lq : ℝ) * (rq : ℝ) := by
      have hcast : ((certRowAt i).A : ℝ) *
          ((6 * (i.1 : ℝ) * (i.1 : ℝ) + 4 * (i.1 : ℝ) + 1) * (rq : ℝ) +
           (6 * (i.1 : ℝ) * (i.1 : ℝ) + 8 * (i.1 : ℝ) + 3) * (lq : ℝ)) ≤
          12 * (W_val : ℝ) * (lq : ℝ) * (rq : ℝ) := by exact_mod_cast hA_int
      nlinarith
    have hdang_pos : (0 : ℝ) < (6 * (i.1 : ℝ) ^ 2 + 4 * (i.1 : ℝ) + 1) * (rq : ℝ) +
        (6 * (i.1 : ℝ) ^ 2 + 8 * (i.1 : ℝ) + 3) * (lq : ℝ) := by positivity
    unfold angularDiag
    rw [← hlq_eq, ← hrq_eq]
    have hAng_eq : ((6 * (i.1 : ℝ) ^ 2 + 4 * (i.1 : ℝ) + 1) / (12 * ((lq : ℝ) / (S_val : ℝ))) +
        (6 * (i.1 : ℝ) ^ 2 + 8 * (i.1 : ℝ) + 3) / (12 * ((rq : ℝ) / (S_val : ℝ))))⁻¹ =
        12 * (lq : ℝ) * (rq : ℝ) /
        ((S_val : ℝ) * ((6 * (i.1 : ℝ) ^ 2 + 4 * (i.1 : ℝ) + 1) * (rq : ℝ) +
          (6 * (i.1 : ℝ) ^ 2 + 8 * (i.1 : ℝ) + 3) * (lq : ℝ))) := by
      field_simp [hSpos.ne', hlq_pos.ne', hrq_pos.ne', hdang_pos.ne']
    rw [hAng_eq]
    dsimp only [A_loCert]
    rw [div_le_div_iff₀ (mul_pos hSpos hWpos) (mul_pos hSpos hdang_pos)]
    nlinarith
  have ha_pos : ∀ i : Fin N_val, 0 < aCert i := fun i => by
    have h1 : (0 : ℝ) < ((certRowAt i).a : ℝ) := by exact_mod_cast (hchecks i).2.2.1.1
    exact div_pos h1 (mul_pos hSpos hWpos)
  have ha_dom : ∀ i : Fin N_val,
      aCert i + (if h : 0 < i.1 then (qCert ⟨i.1 - 1, by omega⟩) ^ 2 / aCert ⟨i.1 - 1, by omega⟩ else 0) ≤
        pCert i + A_loCert i + qLeft qCert i + qRight qCert i := by
    intro i
    have hd := (hchecks i).2.2.1.2
    rw [hqL_eq i, hqR_eq i]
    by_cases h0 : i.1 = 0
    · have hnot : ¬(0 < i.1) := by omega
      rw [if_pos h0] at hd
      rw [dif_neg hnot, add_zero]
      have hdR : ((certRowAt i).a : ℝ) ≤
          (((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ) +
            ((certRowAt i).A : ℝ) := by exact_mod_cast hd
      dsimp only [aCert, pCert, A_loCert]
      have hSW : (0 : ℝ) < (S_val : ℝ) * (W_val : ℝ) := mul_pos hSpos hWpos
      have := div_le_div_of_nonneg_right hdR hSW.le
      have hrhs : ((((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ) +
          ((certRowAt i).A : ℝ)) / ((S_val : ℝ) * (W_val : ℝ)) =
          ((certRowAt i).p : ℝ) / (S_val : ℝ) + ((certRowAt i).A : ℝ) / ((S_val : ℝ) * (W_val : ℝ)) +
          ((certStateAt i.1).prevQ : ℝ) / (S_val : ℝ) + ((certRowAt i).q : ℝ) / (S_val : ℝ) := by
        field_simp [hSpos.ne', hWpos.ne']; ring
      linarith
    · have hpos : 0 < i.1 := by omega
      simp only [h0, ↓reduceIte] at hd
      simp only [hpos, ↓reduceDIte]
      have hpa_pos : (0 : ℝ) < ((certStateAt i.1).prevA : ℝ) := by
        rw [(hprev_eq i hpos).2.1]
        exact_mod_cast (hchecks ⟨i.1 - 1, by omega⟩).2.2.1.1
      have hdR : ((certRowAt i).a : ℝ) * ((certStateAt i.1).prevA : ℝ) +
          ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) * ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) ≤
          ((((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ) +
            ((certRowAt i).A : ℝ)) * ((certStateAt i.1).prevA : ℝ) := by exact_mod_cast hd
      have hden : (0 : ℝ) < (S_val : ℝ) * (W_val : ℝ) * ((certStateAt i.1).prevA : ℝ) := by positivity
      have hdiv := div_le_div_of_nonneg_right hdR hden.le
      dsimp only [aCert, qCert, pCert, A_loCert]
      rw [← (hprev_eq i hpos).1, ← (hprev_eq i hpos).2.1]
      have hlhs : (((certRowAt i).a : ℝ) * ((certStateAt i.1).prevA : ℝ) +
          ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) * ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ))) /
          ((S_val : ℝ) * (W_val : ℝ) * ((certStateAt i.1).prevA : ℝ)) =
          ((certRowAt i).a : ℝ) / ((S_val : ℝ) * (W_val : ℝ)) +
          (((certStateAt i.1).prevQ : ℝ) / (S_val : ℝ)) ^ 2 / (((certStateAt i.1).prevA : ℝ) / ((S_val : ℝ) * (W_val : ℝ))) := by
        field_simp [hSpos.ne', hWpos.ne', hpa_pos.ne']
      have hrhs : (((((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ) +
          ((certRowAt i).A : ℝ)) * ((certStateAt i.1).prevA : ℝ)) /
          ((S_val : ℝ) * (W_val : ℝ) * ((certStateAt i.1).prevA : ℝ)) =
          ((certRowAt i).p : ℝ) / (S_val : ℝ) + ((certRowAt i).A : ℝ) / ((S_val : ℝ) * (W_val : ℝ)) +
          ((certStateAt i.1).prevQ : ℝ) / (S_val : ℝ) + ((certRowAt i).q : ℝ) / (S_val : ℝ) := by
        field_simp [hSpos.ne', hWpos.ne', hpa_pos.ne']; ring
      linarith
  have hb_pos : ∀ i : Fin N_val, i ≠ m_neg → 0 < bCert i := by
    intro i hne
    have h117 : i.1 ≠ 117 := fun h => hne (Fin.ext h)
    have h1 := (hchecks i).2.2.2.1.1
    simp only [h117, ↓reduceIte] at h1
    have h1R : (0 : ℝ) < ((certRowAt i).b : ℝ) := by exact_mod_cast h1
    exact div_pos h1R (mul_pos hSpos hWpos)
  have hb_neg : bCert m_neg < 0 := by
    have h1 := (hchecks m_neg).2.2.2.1.1
    simp only [m_neg, ↓reduceIte] at h1
    have h1R : ((certRowAt m_neg).b : ℝ) < 0 := by exact_mod_cast h1
    exact div_neg_of_neg_of_pos h1R (mul_pos hSpos hWpos)
  have hb_dom : ∀ i : Fin N_val,
      bCert i + (if h : 0 < i.1 then (qCert ⟨i.1 - 1, by omega⟩) ^ 2 / bCert ⟨i.1 - 1, by omega⟩ else 0) ≤
        pCert i + qLeft qCert i + qRight qCert i := by
    intro i
    have hd := (hchecks i).2.2.2.1.2
    rw [hqL_eq i, hqR_eq i]
    by_cases h0 : i.1 = 0
    · have hnot : ¬(0 < i.1) := by omega
      rw [if_pos h0] at hd
      rw [dif_neg hnot, add_zero]
      have hdR : ((certRowAt i).b : ℝ) ≤
          (((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ) := by
        exact_mod_cast hd
      dsimp only [bCert, pCert]
      have hSW : (0 : ℝ) < (S_val : ℝ) * (W_val : ℝ) := mul_pos hSpos hWpos
      have := div_le_div_of_nonneg_right hdR hSW.le
      have hrhs : ((((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ)) /
          ((S_val : ℝ) * (W_val : ℝ)) =
          ((certRowAt i).p : ℝ) / (S_val : ℝ) + ((certStateAt i.1).prevQ : ℝ) / (S_val : ℝ) +
          ((certRowAt i).q : ℝ) / (S_val : ℝ) := by
        field_simp [hSpos.ne', hWpos.ne']
      linarith
    · have hpos : 0 < i.1 := by omega
      rw [if_neg h0] at hd
      rw [dif_pos hpos]
      by_cases hbp : 0 < (certStateAt i.1).prevB
      · rw [if_pos hbp] at hd
        have hpb_pos : (0 : ℝ) < ((certStateAt i.1).prevB : ℝ) := by exact_mod_cast hbp
        have hdR : ((certRowAt i).b : ℝ) * ((certStateAt i.1).prevB : ℝ) +
            ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) * ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) ≤
            ((((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ)) *
              ((certStateAt i.1).prevB : ℝ) := by exact_mod_cast hd
        have hden : (0 : ℝ) < (S_val : ℝ) * (W_val : ℝ) * ((certStateAt i.1).prevB : ℝ) := by positivity
        have hdiv := div_le_div_of_nonneg_right hdR hden.le
        dsimp only [bCert, qCert, pCert]
        rw [← (hprev_eq i hpos).1, ← (hprev_eq i hpos).2.2.1]
        have hlhs : (((certRowAt i).b : ℝ) * ((certStateAt i.1).prevB : ℝ) +
            ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) * ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ))) /
            ((S_val : ℝ) * (W_val : ℝ) * ((certStateAt i.1).prevB : ℝ)) =
            ((certRowAt i).b : ℝ) / ((S_val : ℝ) * (W_val : ℝ)) +
            (((certStateAt i.1).prevQ : ℝ) / (S_val : ℝ)) ^ 2 /
              (((certStateAt i.1).prevB : ℝ) / ((S_val : ℝ) * (W_val : ℝ))) := by
          field_simp [hSpos.ne', hWpos.ne', hpb_pos.ne']
        have hrhs : (((((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ)) *
            ((certStateAt i.1).prevB : ℝ)) /
            ((S_val : ℝ) * (W_val : ℝ) * ((certStateAt i.1).prevB : ℝ)) =
            ((certRowAt i).p : ℝ) / (S_val : ℝ) + ((certStateAt i.1).prevQ : ℝ) / (S_val : ℝ) +
            ((certRowAt i).q : ℝ) / (S_val : ℝ) := by
          field_simp [hSpos.ne', hWpos.ne', hpb_pos.ne']
        linarith
      · rw [if_neg hbp] at hd
        have hpb_neg : ((certStateAt i.1).prevB : ℝ) < 0 := by
          rw [(hprev_eq i hpos).2.2.1]
          have h1 := (hchecks ⟨i.1 - 1, by omega⟩).2.2.2.1.1
          by_cases h117 : i.1 - 1 = 117
          · rw [if_pos h117] at h1; exact_mod_cast h1
          · rw [if_neg h117] at h1
            exfalso; apply hbp; rw [(hprev_eq i hpos).2.2.1]; exact h1
        have hbn_pos : (0 : ℝ) < -((certStateAt i.1).prevB : ℝ) := by linarith
        have hdR : ((certRowAt i).b : ℝ) * (-((certStateAt i.1).prevB : ℝ)) -
            ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) * ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) ≤
            ((((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ)) *
              (-((certStateAt i.1).prevB : ℝ)) := by exact_mod_cast hd
        have hden : (0 : ℝ) < (S_val : ℝ) * (W_val : ℝ) * (-((certStateAt i.1).prevB : ℝ)) := by positivity
        have hdiv := div_le_div_of_nonneg_right hdR hden.le
        dsimp only [bCert, qCert, pCert]
        rw [← (hprev_eq i hpos).1, ← (hprev_eq i hpos).2.2.1]
        have hlhs : (((certRowAt i).b : ℝ) * (-((certStateAt i.1).prevB : ℝ)) -
            ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) * ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ))) /
            ((S_val : ℝ) * (W_val : ℝ) * (-((certStateAt i.1).prevB : ℝ))) =
            ((certRowAt i).b : ℝ) / ((S_val : ℝ) * (W_val : ℝ)) +
            (((certStateAt i.1).prevQ : ℝ) / (S_val : ℝ)) ^ 2 /
              (((certStateAt i.1).prevB : ℝ) / ((S_val : ℝ) * (W_val : ℝ))) := by
          field_simp [hSpos.ne', hWpos.ne', hpb_neg.ne]
          ring
        have hrhs : (((((certRowAt i).p : ℝ) + ((certStateAt i.1).prevQ : ℝ) + ((certRowAt i).q : ℝ)) * (W_val : ℝ)) *
            (-((certStateAt i.1).prevB : ℝ))) /
            ((S_val : ℝ) * (W_val : ℝ) * (-((certStateAt i.1).prevB : ℝ))) =
            ((certRowAt i).p : ℝ) / (S_val : ℝ) + ((certStateAt i.1).prevQ : ℝ) / (S_val : ℝ) +
            ((certRowAt i).q : ℝ) / (S_val : ℝ) := by
          field_simp [hSpos.ne', hWpos.ne', hpb_neg.ne]
        linarith
  -- Accumulator values at finalState
  have hacc := certStateAt_accumulators N_val le_rfl
  rw [certStateAt_final] at hacc
  obtain ⟨hsumP, hsumMinP, hsumQ, hsumVar, hsumUpos, huNeg, hqFirst, hqLast⟩ := hacc
  -- 6. Schur bound
  have hschur : 1 / (R_val : ℝ) + ∑ i : Fin N_val, (gCert i) ^ 2 / bCert i ≤ 0 := by
    have hterm : ∀ i : Fin N_val, (gCert i) ^ 2 / bCert i ≤
        ((S_val : ℝ) * (W_val : ℝ) / (GS_val : ℝ) ^ 2) *
          (if i.1 = 117 then -((certRowAt i).u : ℝ) else ((certRowAt i).u : ℝ)) := by
      intro i
      have hu := (hchecks i).2.2.2.2.2
      dsimp only [gCert, bCert]
      by_cases h117 : i.1 = 117
      · rw [if_pos h117] at hu ⊢
        have hb0 : ((certRowAt i).b : ℝ) < 0 := by
          have h1 := (hchecks i).2.2.2.1.1
          rw [if_pos h117] at h1
          exact_mod_cast h1
        have hnb : (0 : ℝ) < -((certRowAt i).b : ℝ) := by linarith
        have huR : ((certRowAt i).u : ℝ) * (-((certRowAt i).b : ℝ)) ≤
            ((certRowAt i).g : ℝ) * ((certRowAt i).g : ℝ) := by exact_mod_cast hu
        have hrat : (((certRowAt i).g : ℝ) / (GS_val : ℝ)) ^ 2 /
            (((certRowAt i).b : ℝ) / ((S_val : ℝ) * (W_val : ℝ))) =
            -((S_val : ℝ) * (W_val : ℝ) / (GS_val : ℝ) ^ 2) *
              (((certRowAt i).g : ℝ) * ((certRowAt i).g : ℝ) / (-((certRowAt i).b : ℝ))) := by
          field_simp [hSpos.ne', hWpos.ne', hGSpos.ne', hb0.ne]
        rw [hrat]
        have hle : ((certRowAt i).u : ℝ) ≤
            ((certRowAt i).g : ℝ) * ((certRowAt i).g : ℝ) / (-((certRowAt i).b : ℝ)) :=
          (le_div_iff₀ hnb).mpr huR
        have hfac : (0 : ℝ) ≤ (S_val : ℝ) * (W_val : ℝ) / (GS_val : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hle hfac
        linarith
      · rw [if_neg h117] at hu ⊢
        have hb0 : (0 : ℝ) < ((certRowAt i).b : ℝ) := by
          have h1 := (hchecks i).2.2.2.1.1
          rw [if_neg h117] at h1
          exact_mod_cast h1
        have huR : ((certRowAt i).g : ℝ) * ((certRowAt i).g : ℝ) ≤
            ((certRowAt i).u : ℝ) * ((certRowAt i).b : ℝ) := by exact_mod_cast hu
        have hrat : (((certRowAt i).g : ℝ) / (GS_val : ℝ)) ^ 2 /
            (((certRowAt i).b : ℝ) / ((S_val : ℝ) * (W_val : ℝ))) =
            ((S_val : ℝ) * (W_val : ℝ) / (GS_val : ℝ) ^ 2) *
              (((certRowAt i).g : ℝ) * ((certRowAt i).g : ℝ) / ((certRowAt i).b : ℝ)) := by
          field_simp [hSpos.ne', hWpos.ne', hGSpos.ne', hb0.ne']
        rw [hrat]
        have hle : ((certRowAt i).g : ℝ) * ((certRowAt i).g : ℝ) / ((certRowAt i).b : ℝ) ≤
            ((certRowAt i).u : ℝ) := (div_le_iff₀ hb0).mpr huR
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hsum_le : ∑ i : Fin N_val, (gCert i) ^ 2 / bCert i ≤
        ((S_val : ℝ) * (W_val : ℝ) / (GS_val : ℝ) ^ 2) *
          ((finalState.sumUpos : ℝ) - (finalState.uNeg : ℝ)) := by
      have h1 : ∑ i : Fin N_val, (gCert i) ^ 2 / bCert i ≤
          ∑ i : Fin N_val, ((S_val : ℝ) * (W_val : ℝ) / (GS_val : ℝ) ^ 2) *
            (if i.1 = 117 then -((certRowAt i).u : ℝ) else ((certRowAt i).u : ℝ)) :=
        Finset.sum_le_sum fun i _ => hterm i
      rw [← Finset.mul_sum] at h1
      have hsum_eq : ∑ i : Fin N_val,
          (if i.1 = 117 then -((certRowAt i).u : ℝ) else ((certRowAt i).u : ℝ)) =
          (finalState.sumUpos : ℝ) - (finalState.uNeg : ℝ) := by
        have hsum_int : (∑ i : Fin N_val,
            (if i.1 = 117 then -(certRowAt i).u else (certRowAt i).u)) =
            finalState.sumUpos - finalState.uNeg := by
          have hsp : ∑ i : Fin N_val, (if i.1 = 117 then -(certRowAt i).u else (certRowAt i).u) =
              (∑ i : Fin N_val, if i.1 = 117 then 0 else (certRowAt i).u) -
              (∑ i : Fin N_val, if i.1 = 117 then (certRowAt i).u else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          rw [hsp, sum_fin_eq_range_dite, ← hsumUpos]
          have h117_only : (∑ i : Fin N_val, if i.1 = 117 then (certRowAt i).u else 0) =
              (certRowAt m_neg).u := by
            rw [Finset.sum_eq_single m_neg]
            · simp [m_neg]
            · intro i _ hne
              have : i.1 ≠ 117 := fun h => hne (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ m_neg) h
          rw [h117_only]
          have hun : finalState.uNeg = (certRowAt m_neg).u := by
            rw [huNeg]; simp [N_val, m_neg]
          rw [hun]
        have hcast := congrArg (Int.cast (R := ℝ)) hsum_int
        push_cast at hcast
        simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_neg] using hcast
      rw [hsum_eq] at h1
      exact h1
    have hnum : 1 / (R_val : ℝ) + ((S_val : ℝ) * (W_val : ℝ) / (GS_val : ℝ) ^ 2) *
        ((finalState.sumUpos : ℝ) - (finalState.uNeg : ℝ)) ≤ 0 := by
      rw [finalState_vals.2.2.2.2.2.2.1, finalState_vals.2.2.2.2.2.2.2]
      unfold R_val S_val W_val GS_val; norm_num
    linarith
  -- 7. Total variation bound V_bnd
  have hV : ∑ i : Fin N_val, ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv t| ≤ V_bnd := by
    have hcell : ∀ i : Fin N_val,
        ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv t| ≤
          (|((certRowAt i).C : ℝ) - ((certStateAt i.1).prevC : ℝ)| + 4) / (K_val : ℝ) +
          b * ∫ u in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv2 u| := by
      intro i
      have hcv := cell_variation_bound (a := (i.1 : ℝ) * b) (c := ((i.1 : ℝ) + 1) * b) (by linarith)
      have hlen : ((i.1 : ℝ) + 1) * b - (i.1 : ℝ) * b = b := by ring
      rw [hlen] at hcv
      have hc0 := cert_C_approx i.1 i.2.le
      have hc1 := cert_C_approx (i.1 + 1) i.2
      have hst : certStateAt (i.1 + 1) = nextState (certStateAt i.1) (certRowAt i) := certStateAt_succ i
      have hpC : (certStateAt (i.1 + 1)).prevC = (certRowAt i).C := by rw [hst]; rfl
      rw [hpC] at hc1
      have ha0 : (i.1 : ℝ) * b = (i.1 : ℝ) / 48 := by dsimp only [b]; unfold H_val; norm_num; ring
      have ha1 : ((i.1 : ℝ) + 1) * b = ((i.1 + 1 : ℕ) : ℝ) / 48 := by
        dsimp only [b]; unfold H_val; push_cast; norm_num; ring
      rw [← ha0] at hc0
      rw [← ha1] at hc1
      have hkdiff : |k (((i.1 : ℝ) + 1) * b) - k ((i.1 : ℝ) * b)| ≤
          (|((certRowAt i).C : ℝ) - ((certStateAt i.1).prevC : ℝ)| + 4) / (K_val : ℝ) := by
        have hrew : k (((i.1 : ℝ) + 1) * b) - k ((i.1 : ℝ) * b) =
            (k (((i.1 : ℝ) + 1) * b) - ((certRowAt i).C : ℝ) / (K_val : ℝ)) +
            (((certRowAt i).C : ℝ) / (K_val : ℝ) - ((certStateAt i.1).prevC : ℝ) / (K_val : ℝ)) +
            (((certStateAt i.1).prevC : ℝ) / (K_val : ℝ) - k ((i.1 : ℝ) * b)) := by ring
        rw [hrew]
        have h1 := abs_add_le
          ((k (((i.1 : ℝ) + 1) * b) - ((certRowAt i).C : ℝ) / (K_val : ℝ)) +
            (((certRowAt i).C : ℝ) / (K_val : ℝ) - ((certStateAt i.1).prevC : ℝ) / (K_val : ℝ)))
          (((certStateAt i.1).prevC : ℝ) / (K_val : ℝ) - k ((i.1 : ℝ) * b))
        have h2 := abs_add_le
          (k (((i.1 : ℝ) + 1) * b) - ((certRowAt i).C : ℝ) / (K_val : ℝ))
          (((certRowAt i).C : ℝ) / (K_val : ℝ) - ((certStateAt i.1).prevC : ℝ) / (K_val : ℝ))
        rw [abs_sub_comm (k (((i.1 : ℝ) + 1) * b))] at h2
        have hsub : |((certRowAt i).C : ℝ) / (K_val : ℝ) - ((certStateAt i.1).prevC : ℝ) / (K_val : ℝ)| =
            |((certRowAt i).C : ℝ) - ((certStateAt i.1).prevC : ℝ)| / (K_val : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hKpos]
        have hadd : (|((certRowAt i).C : ℝ) - ((certStateAt i.1).prevC : ℝ)| + 4) / (K_val : ℝ) =
            2 / (K_val : ℝ) + |((certRowAt i).C : ℝ) - ((certStateAt i.1).prevC : ℝ)| / (K_val : ℝ) +
            2 / (K_val : ℝ) := by ring
        linarith
      linarith
    have hsum1 : ∑ i : Fin N_val, ∫ t in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv t| ≤
        ∑ i : Fin N_val,
          ((|((certRowAt i).C : ℝ) - ((certStateAt i.1).prevC : ℝ)| + 4) / (K_val : ℝ) +
            b * ∫ u in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv2 u|) :=
      Finset.sum_le_sum fun i _ => hcell i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hvar_sum : ∑ i : Fin N_val,
        (|((certRowAt i).C : ℝ) - ((certStateAt i.1).prevC : ℝ)| + 4) / (K_val : ℝ) =
        ((finalState.sumVar : ℝ) + 4 * (N_val : ℝ)) / (K_val : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have hV_eq : ∑ i : Fin N_val, |((certRowAt i).C : ℝ) - ((certStateAt i.1).prevC : ℝ)| =
          (finalState.sumVar : ℝ) := by
        have hV_int : ∑ i : Fin N_val, |(certRowAt i).C - (certStateAt i.1).prevC| = finalState.sumVar := by
          rw [sum_fin_eq_range_dite, ← hsumVar]
        have hcast := congrArg (Int.cast (R := ℝ)) hV_int
        push_cast at hcast
        simpa only [Int.cast_abs, Int.cast_sub] using hcast
      rw [hV_eq]; ring
    have hk2_sum : ∑ i : Fin N_val, ∫ u in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv2 u| ≤ 10 := by
      have hadj : ∑ i : Fin N_val, ∫ u in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv2 u| =
          ∫ u in (0 : ℝ)..((N_val : ℝ) * b), |kDeriv2 u| := by
        rw [Fin.sum_univ_eq_sum_range (fun j => ∫ u in ((j : ℝ) * b)..(((j : ℝ) + 1) * b), |kDeriv2 u|)]
        have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (a := fun j : ℕ => (j : ℝ) * b) (f := fun u => |kDeriv2 u|) (n := N_val)
          (fun j _ => continuous_kDeriv2.abs.intervalIntegrable _ _)
        simpa only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] using h
      rw [hadj, intervalIntegral.integral_of_le (by positivity)]
      have hsub : ∫ u in Ioc (0 : ℝ) ((N_val : ℝ) * b), |kDeriv2 u| ≤ ∫ u in Ioi (0 : ℝ), |kDeriv2 u| :=
        setIntegral_mono_set integral_abs_kDeriv2_le.1
          (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun u hu => hu.1)
      exact hsub.trans integral_abs_kDeriv2_le.2
    have hb10 : b * ∑ i : Fin N_val, ∫ u in ((i.1 : ℝ) * b)..(((i.1 : ℝ) + 1) * b), |kDeriv2 u| ≤
        10 / (H_val : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk2_sum hb.le
      have heq : b * 10 = 10 / (H_val : ℝ) := by dsimp only [b]; ring
      linarith
    dsimp only [V_bnd]
    linarith
  -- 8. Forward-solve weight error err_κ
  have hκ_err :
      let κ' : Fin N_val → ℝ := fun i =>
        gCert i - if h : 0 < i.1 then (qCert ⟨i.1 - 1, by omega⟩ / bCert ⟨i.1 - 1, by omega⟩) * gCert ⟨i.1 - 1, by omega⟩ else 0
      ∑ i : Fin N_val, |(f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) - κ' i| ≤ err_κ := by
    intro κ'
    have hcell : ∀ i : Fin N_val,
        |(f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) - κ' i| ≤
          4 / (K_val : ℝ) + 1 / (2 * (GS_val : ℝ)) := by
      intro i
      have hf0 := cert_F_approx i.1 i.2.le
      have hf1 := cert_F_approx (i.1 + 1) i.2
      have hst : certStateAt (i.1 + 1) = nextState (certStateAt i.1) (certRowAt i) := certStateAt_succ i
      have hpF : (certStateAt (i.1 + 1)).prevF = (certRowAt i).F := by rw [hst]; rfl
      rw [hpF] at hf1
      have ha0 : (i.1 : ℝ) * b = (i.1 : ℝ) / 48 := by dsimp only [b]; unfold H_val; norm_num; ring
      have ha1 : ((i.1 : ℝ) + 1) * b = ((i.1 + 1 : ℕ) : ℝ) / 48 := by
        dsimp only [b]; unfold H_val; push_cast; norm_num; ring
      rw [← ha0] at hf0
      rw [← ha1] at hf1
      let wtR : ℝ := (((certStateAt i.1).prevF : ℝ) - ((certRowAt i).F : ℝ)) / (K_val : ℝ)
      have hwt_err : |(f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) - wtR| ≤ 4 / (K_val : ℝ) := by
        have hrew : (f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) - wtR =
            (f ((i.1 : ℝ) * b) - ((certStateAt i.1).prevF : ℝ) / (K_val : ℝ)) +
            (((certRowAt i).F : ℝ) / (K_val : ℝ) - f (((i.1 : ℝ) + 1) * b)) := by
          dsimp only [wtR]; ring
        rw [hrew]
        have htri := abs_add_le
          (f ((i.1 : ℝ) * b) - ((certStateAt i.1).prevF : ℝ) / (K_val : ℝ))
          (((certRowAt i).F : ℝ) / (K_val : ℝ) - f (((i.1 : ℝ) + 1) * b))
        rw [abs_sub_comm (f ((i.1 : ℝ) * b))] at htri
        linarith [show 4 / (K_val : ℝ) = 2 / (K_val : ℝ) + 2 / (K_val : ℝ) by ring]
      have hGS_ratio : (GS_over_K : ℝ) / (GS_val : ℝ) = 1 / (K_val : ℝ) := by
        unfold GS_over_K GS_val K_val; norm_num
      have hκ_step : |wtR - κ' i| ≤ 1 / (2 * (GS_val : ℝ)) := by
        have hg := (hchecks i).2.2.2.2.1
        by_cases h0 : i.1 = 0
        · have hnot : ¬(0 < i.1) := by omega
          rw [if_pos h0] at hg
          have hgR : ((certRowAt i).g : ℝ) =
              (((certStateAt i.1).prevF : ℝ) - ((certRowAt i).F : ℝ)) * (GS_over_K : ℝ) := by
            exact_mod_cast hg
          have hκ0 : κ' i = wtR := by
            dsimp only [κ', gCert, wtR]
            rw [dif_neg hnot, sub_zero, hgR, mul_div_assoc, hGS_ratio]; ring
          rw [hκ0, sub_self, abs_zero]
          positivity
        · have hpos : 0 < i.1 := by omega
          rw [if_neg h0] at hg
          have hpb_ne : ((certStateAt i.1).prevB : ℝ) ≠ 0 := by
            rw [(hprev_eq i hpos).2.2.1]
            by_cases h117 : i.1 - 1 = 117
            · have h1 := (hchecks ⟨i.1 - 1, by omega⟩).2.2.2.1.1
              rw [if_pos h117] at h1
              have h1R : ((certRowAt ⟨i.1 - 1, by omega⟩).b : ℝ) < 0 := by exact_mod_cast h1
              exact h1R.ne
            · have h1 := (hchecks ⟨i.1 - 1, by omega⟩).2.2.2.1.1
              rw [if_neg h117] at h1
              have h1R : (0 : ℝ) < ((certRowAt ⟨i.1 - 1, by omega⟩).b : ℝ) := by exact_mod_cast h1
              exact h1R.ne'
          have hκ_diff_eq : κ' i - wtR =
              ((((certRowAt i).g : ℝ) - (((certStateAt i.1).prevF : ℝ) - ((certRowAt i).F : ℝ)) * (GS_over_K : ℝ)) *
                ((certStateAt i.1).prevB : ℝ) -
                ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) * ((certStateAt i.1).prevG : ℝ)) /
              ((GS_val : ℝ) * ((certStateAt i.1).prevB : ℝ)) := by
            dsimp only [κ', gCert, qCert, bCert, wtR]
            rw [dif_pos hpos, ← (hprev_eq i hpos).1, ← (hprev_eq i hpos).2.2.1, ← (hprev_eq i hpos).2.2.2]
            have hGSK : (GS_val : ℝ) = (GS_over_K : ℝ) * (K_val : ℝ) := by
              unfold GS_val GS_over_K K_val; norm_num
            rw [hGSK]
            have hGSKpos : (0 : ℝ) < (GS_over_K : ℝ) := by unfold GS_over_K; norm_num
            field_simp [hSpos.ne', hWpos.ne', hKpos.ne', hGSKpos.ne', hpb_ne]
            ring
          rw [abs_sub_comm, hκ_diff_eq, abs_div, abs_mul, abs_of_pos hGSpos]
          have habsB_pos : 0 < |((certStateAt i.1).prevB : ℝ)| := abs_pos.mpr hpb_ne
          rw [div_le_div_iff₀ (mul_pos hGSpos habsB_pos) (by positivity)]
          set diffR : ℝ := (((certRowAt i).g : ℝ) -
              (((certStateAt i.1).prevF : ℝ) - ((certRowAt i).F : ℝ)) * (GS_over_K : ℝ)) *
              ((certStateAt i.1).prevB : ℝ) -
              ((W_val : ℝ) * ((certStateAt i.1).prevQ : ℝ)) * ((certStateAt i.1).prevG : ℝ)
          have hdiff_le : |diffR| * 2 ≤ |((certStateAt i.1).prevB : ℝ)| := by
            dsimp only at hg
            by_cases hbp : 0 < (certStateAt i.1).prevB
            · rw [if_pos hbp] at hg
              have hbpR : (0 : ℝ) < ((certStateAt i.1).prevB : ℝ) := by exact_mod_cast hbp
              rw [abs_of_pos hbpR]
              have hg1 : -((certStateAt i.1).prevB : ℝ) ≤ 2 * diffR := by
                dsimp only [diffR]; exact_mod_cast hg.1
              have hg2 : 2 * diffR ≤ ((certStateAt i.1).prevB : ℝ) := by
                dsimp only [diffR]; exact_mod_cast hg.2
              have hle : |2 * diffR| ≤ ((certStateAt i.1).prevB : ℝ) := abs_le.mpr ⟨hg1, hg2⟩
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
              linarith
            · rw [if_neg hbp] at hg
              have hbpR : ((certStateAt i.1).prevB : ℝ) < 0 := lt_of_le_of_ne (by exact_mod_cast not_lt.mp hbp) hpb_ne
              rw [abs_of_neg hbpR]
              have hg1 : -(-((certStateAt i.1).prevB : ℝ)) ≤ 2 * diffR := by
                dsimp only [diffR]; exact_mod_cast hg.1
              have hg2 : 2 * diffR ≤ -((certStateAt i.1).prevB : ℝ) := by
                dsimp only [diffR]; exact_mod_cast hg.2
              have hle : |2 * diffR| ≤ -((certStateAt i.1).prevB : ℝ) := abs_le.mpr ⟨hg1, hg2⟩
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
              linarith
          have hmul := mul_le_mul_of_nonneg_right hdiff_le hGSpos.le
          linarith
      have htri := abs_sub_le (f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) wtR (κ' i)
      linarith
    calc ∑ i : Fin N_val, |(f ((i.1 : ℝ) * b) - f (((i.1 : ℝ) + 1) * b)) - κ' i|
        ≤ ∑ _ : Fin N_val, (4 / (K_val : ℝ) + 1 / (2 * (GS_val : ℝ))) :=
          Finset.sum_le_sum fun i _ => hcell i
      _ = err_κ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [err_κ]; ring
  -- 9. Final scalar inequalities hε and hΔ
  have hε : (1 : ℝ) / 10 ^ 5 + 1102 / 10 ^ 6 + (DConst * b ^ 2 / 8) * V_bnd + err_κ ≤ ε_bnd := by
    dsimp only [b, V_bnd, err_κ, ε_bnd]
    rw [finalState_vals.2.2.2.1]
    unfold DConst N_val H_val K_val GS_val
    norm_num
  refine vector_lemma_of_certificate (N := N_val) hN F G α β x b hb hNb hx hJ
    pCert A_loCert aCert bCert gCert qCert
    (R_val : ℝ) V_bnd err_κ ε_bnd m_neg
    hq hA_le hRpos ha_pos ha_dom hb_pos hb_neg hb_dom hschur hV hκ_err hε ?_
  have hP_eq : ∑ i : Fin N_val, pCert i = (finalState.sumP : ℝ) / (S_val : ℝ) := by
    dsimp only [pCert]; rw [← Finset.sum_div]
    have hPint : ∑ i : Fin N_val, (certRowAt i).p = finalState.sumP := by
      rw [sum_fin_eq_range_dite, ← hsumP]
    rw [← Int.cast_sum, hPint]
  have hMinP_eq : ∑ i : Fin N_val, min (pCert i) 0 = (finalState.sumMinP : ℝ) / (S_val : ℝ) := by
    have hterm : ∀ i : Fin N_val, min (pCert i) 0 = ((min (certRowAt i).p 0 : ℤ) : ℝ) / (S_val : ℝ) := by
      intro i; dsimp only [pCert]
      by_cases hp : (certRowAt i).p ≤ 0
      · have hpR : ((certRowAt i).p : ℝ) / (S_val : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hp) hSpos.le
        rw [min_eq_left hpR, min_eq_left hp]
      · have hpR : (0 : ℝ) ≤ ((certRowAt i).p : ℝ) / (S_val : ℝ) :=
          div_nonneg (by exact_mod_cast (not_le.mp hp).le) hSpos.le
        rw [min_eq_right hpR, min_eq_right (not_le.mp hp).le, Int.cast_zero, zero_div]
    simp_rw [hterm, ← Finset.sum_div]
    have hMPint : ∑ i : Fin N_val, min (certRowAt i).p 0 = finalState.sumMinP := by
      rw [sum_fin_eq_range_dite, ← hsumMinP]
    rw [← Int.cast_sum, hMPint]
  have hQ_eq : totalWeightL hN qCert =
      ((finalState.sumQ : ℝ) + ((finalState.qFirst : ℝ) + (finalState.qLast : ℝ)) / 2) / (S_val : ℝ) := by
    unfold totalWeightL
    have hsumQ_eq : ∑ j : Fin (N_val - 1), qCert j = (finalState.sumQ : ℝ) / (S_val : ℝ) := by
      dsimp only [qCert]; rw [← Finset.sum_div]
      have hQint : ∑ j : Fin (N_val - 1), (certRowAt ⟨j.1, by omega⟩).q = finalState.sumQ := by
        have hAll : ∑ i : Fin N_val, (certRowAt i).q = finalState.sumQ := by
          rw [sum_fin_eq_range_dite, ← hsumQ]
        rw [← hAll]
        have hsplit : ∑ i : Fin N_val, (certRowAt i).q =
            (∑ j : Fin (N_val - 1), (certRowAt ⟨j.1, by omega⟩).q) +
            (certRowAt ⟨N_val - 1, by decide⟩).q := by
          exact Fin.sum_univ_castSucc (n := 43199) (f := fun i : Fin 43200 => (certRowAt i).q)
        have hlast0 : (certRowAt ⟨N_val - 1, by decide⟩).q = 0 := by
          have h1 := (hchecks ⟨N_val - 1, by decide⟩).1
          simp [N_val] at h1; exact h1
        linarith
      rw [← Int.cast_sum, hQint]
    have hq0 : qCert ⟨0, by decide⟩ = (finalState.qFirst : ℝ) / (S_val : ℝ) := by
      dsimp only [qCert]; rw [hqFirst]; simp [N_val]
    have hqL : qCert ⟨N_val - 2, by decide⟩ = (finalState.qLast : ℝ) / (S_val : ℝ) := by
      dsimp only [qCert]; rw [hqLast]; simp [N_val]
    rw [hsumQ_eq, hq0, hqL]; ring
  rw [hP_eq, hMinP_eq, hQ_eq]
  dsimp only [b, ε_bnd]
  rw [finalState_vals.1, finalState_vals.2.1, finalState_vals.2.2.1,
      finalState_vals.2.2.2.2.1, finalState_vals.2.2.2.2.2.1]
  unfold DConst H_val S_val R_val
  norm_num

end Sp07
