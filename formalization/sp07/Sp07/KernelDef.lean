import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open MeasureTheory Set Filter Topology Real
open scoped BigOperators

namespace Sp07

/-- Helper to align both function and derivative expression in HasDerivAt without Pi-op mismatches. -/
private lemma _root_.HasFDerivAtFilter.congr_fn_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {x : ℝ}
    (h : HasFDerivAtFilter f (ContinuousLinearMap.toSpanSingleton ℝ f') (𝓝 x ×ˢ pure x))
    (hfn : ∀ y, g y = f y) (hder : g' = f') : HasDerivAt g g' x := by
  rw [hder]
  exact HasDerivAt.congr_of_eventuallyEq h (Eventually.of_forall hfn)

/-- Weight parameter a = 29/125 of the two-term radial kernel W. -/
noncomputable def aConst : ℝ := 29 / 125

/-- Target inverse constant D = 100000/148999. -/
noncomputable def DConst : ℝ := 100000 / 148999

lemma DConst_pos : 0 < DConst := by unfold DConst; norm_num

/-- Radial weight W(z) = (1 - a)(1 - |z|^2)_+^{3/2} + a (1 - |z|^2)_+^{5/2}. -/
noncomputable def W (z : ℂ) : ℝ :=
  if ‖z‖ ≤ 1 then
    (1 - aConst) * (1 - ‖z‖ ^ 2) ^ ((3 : ℝ) / 2) + aConst * (1 - ‖z‖ ^ 2) ^ ((5 : ℝ) / 2)
  else 0

lemma W_eq_zero_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : W z = 0 := by
  unfold W
  by_cases h : ‖z‖ ≤ 1
  · have h1 : ‖z‖ = 1 := le_antisymm h hz
    simp [h1]
  · simp [h]

lemma W_zero : W 0 = 1 := by
  unfold W aConst
  norm_num

/-- Marginal polynomial P(z) = (3/16)(1-a)(1-z^2)^2 + (5/32)a(1-z^2)^3 on [-1, 1]. -/
noncomputable def P (z : ℝ) : ℝ :=
  (3 / 16 : ℝ) * (1 - aConst) * (1 - z ^ 2) ^ 2 + (5 / 32 : ℝ) * aConst * (1 - z ^ 2) ^ 3

@[fun_prop]
lemma continuous_P : Continuous P := by unfold P aConst; fun_prop

lemma P_nonneg {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : 0 ≤ P z := by
  have hz2 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  unfold P aConst
  positivity

/-- Marginal integral mass M_P = ∫_{-1}^1 P(z) dz = 817 / 4375 ≤ 1/5. -/
lemma integral_P : ∫ z in (-1 : ℝ)..1, P z = 817 / 4375 := by
  let F : ℝ → ℝ := fun z =>
    (3 / 16 : ℝ) * (1 - aConst) * (z - 2 / 3 * z ^ 3 + 1 / 5 * z ^ 5) +
    (5 / 32 : ℝ) * aConst * (z - z ^ 3 + 3 / 5 * z ^ 5 - 1 / 7 * z ^ 7)
  have hderiv : ∀ z ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (P z) z := by
    intro z _
    have h1 := ((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).const_mul (2 / 3 : ℝ))).add
      ((hasDerivAt_pow 5 z).const_mul (1 / 5 : ℝ))
    have h2 := (((hasDerivAt_id z).sub (hasDerivAt_pow 3 z)).add
      ((hasDerivAt_pow 5 z).const_mul (3 / 5 : ℝ))).sub
      ((hasDerivAt_pow 7 z).const_mul (1 / 7 : ℝ))
    have hF := (h1.const_mul ((3 / 16 : ℝ) * (1 - aConst))).add
      (h2.const_mul ((5 / 32 : ℝ) * aConst))
    refine hF.congr_fn_deriv (fun y => by simp [F]) ?_
    simp [P, aConst]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_P.intervalIntegrable (-1) 1)]
  unfold F aConst
  norm_num

/-- Radial kernel k(t) = t * ∫_{-1}^1 P(z) cos(t z) dz. -/
noncomputable def k (t : ℝ) : ℝ :=
  t * ∫ z in (-1 : ℝ)..1, P z * Real.cos (t * z)

/-- Explicit elementary antiderivative f(t) of -k(t) for t ≠ 0, with f(0) = 1. -/
noncomputable def f (t : ℝ) : ℝ :=
  if t = 0 then 1
  else (-288 * Real.cos t / t ^ 2 - 147 * Real.sin t / t ^ 3 -
        1305 * Real.cos t / t ^ 4 + 1305 * Real.sin t / t ^ 5) / 125

/-- Explicit closed form of k(t) for t ≠ 0. -/
noncomputable def kExplicit (t : ℝ) : ℝ :=
  (-288 * Real.sin t / t ^ 2 - 429 * Real.cos t / t ^ 3 -
   1746 * Real.sin t / t ^ 4 - 6525 * Real.cos t / t ^ 5 +
   6525 * Real.sin t / t ^ 6) / 125

/-- Exact closed form of k(t) for t ≠ 0 via single-shot FTC on the explicit polynomial antiderivative. -/
theorem k_eq_explicit {t : ℝ} (ht : t ≠ 0) : k t = kExplicit t := by
  let p0 : ℝ → ℝ := fun z => P z
  let p1 : ℝ → ℝ := fun z => (3 / 16 : ℝ) * (1 - aConst) * (-4 * z + 4 * z ^ 3) +
                              (5 / 32 : ℝ) * aConst * (-6 * z + 12 * z ^ 3 - 6 * z ^ 5)
  let p2 : ℝ → ℝ := fun z => (3 / 16 : ℝ) * (1 - aConst) * (-4 + 12 * z ^ 2) +
                              (5 / 32 : ℝ) * aConst * (-6 + 36 * z ^ 2 - 30 * z ^ 4)
  let p3 : ℝ → ℝ := fun z => (3 / 16 : ℝ) * (1 - aConst) * (24 * z) +
                              (5 / 32 : ℝ) * aConst * (72 * z - 120 * z ^ 3)
  let p4 : ℝ → ℝ := fun z => (3 / 16 : ℝ) * (1 - aConst) * 24 +
                              (5 / 32 : ℝ) * aConst * (72 - 360 * z ^ 2)
  let p5 : ℝ → ℝ := fun z => (5 / 32 : ℝ) * aConst * (-720 * z)
  let p6 : ℝ → ℝ := fun _ => (5 / 32 : ℝ) * aConst * (-720)
  let G : ℝ → ℝ := fun z =>
    p0 z * Real.sin (t * z) / t + p1 z * Real.cos (t * z) / t ^ 2 -
    p2 z * Real.sin (t * z) / t ^ 3 - p3 z * Real.cos (t * z) / t ^ 4 +
    p4 z * Real.sin (t * z) / t ^ 5 + p5 z * Real.cos (t * z) / t ^ 6 -
    p6 z * Real.sin (t * z) / t ^ 7
  have hdp0 : ∀ z, HasDerivAt p0 (p1 z) z := fun z => by
    have hq := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z)
    have h := ((hq.pow 2).const_mul ((3 / 16 : ℝ) * (1 - aConst))).add
      ((hq.pow 3).const_mul ((5 / 32 : ℝ) * aConst))
    refine h.congr_fn_deriv (fun y => by simp [p0, P]) ?_
    simp [p1, aConst]; ring
  have hdp1 : ∀ z, HasDerivAt p1 (p2 z) z := fun z => by
    have ha := ((hasDerivAt_id z).const_mul (-4 : ℝ)).add ((hasDerivAt_pow 3 z).const_mul (4 : ℝ))
    have hb := (((hasDerivAt_id z).const_mul (-6 : ℝ)).add
      ((hasDerivAt_pow 3 z).const_mul (12 : ℝ))).sub ((hasDerivAt_pow 5 z).const_mul (6 : ℝ))
    have h := (ha.const_mul ((3 / 16 : ℝ) * (1 - aConst))).add
      (hb.const_mul ((5 / 32 : ℝ) * aConst))
    refine h.congr_fn_deriv (fun y => by simp [p1]) ?_
    simp [p2, aConst]; ring
  have hdp2 : ∀ z, HasDerivAt p2 (p3 z) z := fun z => by
    have ha := (hasDerivAt_const z (-4 : ℝ)).add ((hasDerivAt_pow 2 z).const_mul (12 : ℝ))
    have hb := ((hasDerivAt_const z (-6 : ℝ)).add
      ((hasDerivAt_pow 2 z).const_mul (36 : ℝ))).sub ((hasDerivAt_pow 4 z).const_mul (30 : ℝ))
    have h := (ha.const_mul ((3 / 16 : ℝ) * (1 - aConst))).add
      (hb.const_mul ((5 / 32 : ℝ) * aConst))
    refine h.congr_fn_deriv (fun y => by simp [p2]) ?_
    simp [p3, aConst]; ring
  have hdp3 : ∀ z, HasDerivAt p3 (p4 z) z := fun z => by
    have ha := (hasDerivAt_id z).const_mul (24 : ℝ)
    have hb := ((hasDerivAt_id z).const_mul (72 : ℝ)).sub ((hasDerivAt_pow 3 z).const_mul (120 : ℝ))
    have h := (ha.const_mul ((3 / 16 : ℝ) * (1 - aConst))).add
      (hb.const_mul ((5 / 32 : ℝ) * aConst))
    refine h.congr_fn_deriv (fun y => by simp [p3]) ?_
    simp [p4, aConst]; ring
  have hdp4 : ∀ z, HasDerivAt p4 (p5 z) z := fun z => by
    have ha := hasDerivAt_const z ((3 / 16 : ℝ) * (1 - aConst) * 24)
    have hb := (hasDerivAt_const z (72 : ℝ)).sub ((hasDerivAt_pow 2 z).const_mul (360 : ℝ))
    have h := ha.add (hb.const_mul ((5 / 32 : ℝ) * aConst))
    refine h.congr_fn_deriv (fun y => by simp [p4]) ?_
    simp [p5, aConst]; ring
  have hdp5 : ∀ z, HasDerivAt p5 (p6 z) z := fun z => by
    have h := ((hasDerivAt_id z).const_mul (-720 : ℝ)).const_mul ((5 / 32 : ℝ) * aConst)
    refine h.congr_fn_deriv (fun y => by simp [p5]) ?_
    simp [p6]
  have hdp6 : ∀ z, HasDerivAt p6 0 z := fun z => hasDerivAt_const z _
  have hdsin : ∀ z, HasDerivAt (fun z => Real.sin (t * z)) (Real.cos (t * z) * t) z := fun z => by
    have h := (Real.hasDerivAt_sin (t * z)).comp z ((hasDerivAt_id z).const_mul t)
    exact h.congr_fn_deriv (fun _ => rfl) (by ring)
  have hdcos : ∀ z, HasDerivAt (fun z => Real.cos (t * z)) (-Real.sin (t * z) * t) z := fun z => by
    have h := (Real.hasDerivAt_cos (t * z)).comp z ((hasDerivAt_id z).const_mul t)
    exact h.congr_fn_deriv (fun _ => rfl) (by ring)
  have hdG : ∀ z ∈ uIcc (-1 : ℝ) 1, HasDerivAt G (P z * Real.cos (t * z)) z := by
    intro z _
    have h0 := (((hdp0 z).mul (hdsin z)).div_const t)
    have h1 := (((hdp1 z).mul (hdcos z)).div_const (t ^ 2))
    have h2 := (((hdp2 z).mul (hdsin z)).div_const (t ^ 3))
    have h3 := (((hdp3 z).mul (hdcos z)).div_const (t ^ 4))
    have h4 := (((hdp4 z).mul (hdsin z)).div_const (t ^ 5))
    have h5 := (((hdp5 z).mul (hdcos z)).div_const (t ^ 6))
    have h6 := (((hdp6 z).mul (hdsin z)).div_const (t ^ 7))
    have htot := ((((((h0.add h1).sub h2).sub h3).add h4).add h5).sub h6)
    refine htot.congr_fn_deriv (fun y => by simp [G]) ?_
    simp only [p0]
    field_simp [ht]
    ring
  have hcont : Continuous (fun z => P z * Real.cos (t * z)) := by fun_prop
  unfold k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdG (hcont.intervalIntegrable (-1) 1)]
  unfold G p0 p1 p2 p3 p4 p5 p6 P aConst kExplicit
  simp only [mul_neg, mul_one, Real.sin_neg, Real.cos_neg]
  field_simp [ht]
  ring

/-- Derivative relation f'(t) = -k(t) for all t ≠ 0. -/
theorem hasDerivAt_f {t : ℝ} (ht : t ≠ 0) : HasDerivAt f (-k t) t := by
  rw [k_eq_explicit ht]
  have hf_eq : f =ᶠ[𝓝 t] fun s =>
      (-288 * Real.cos s / s ^ 2 - 147 * Real.sin s / s ^ 3 -
       1305 * Real.cos s / s ^ 4 + 1305 * Real.sin s / s ^ 5) / 125 := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    simp [f, hs]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hf_eq
  have h1 := ((Real.hasDerivAt_cos t).const_mul (-288 : ℝ)).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)
  have h2 := ((Real.hasDerivAt_sin t).const_mul (147 : ℝ)).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht)
  have h3 := ((Real.hasDerivAt_cos t).const_mul (1305 : ℝ)).div (hasDerivAt_pow 4 t) (pow_ne_zero 4 ht)
  have h4 := ((Real.hasDerivAt_sin t).const_mul (1305 : ℝ)).div (hasDerivAt_pow 5 t) (pow_ne_zero 5 ht)
  have htot := (((h1.sub h2).sub h3).add h4).div_const 125
  refine htot.congr_fn_deriv (fun y => by simp) ?_
  unfold kExplicit
  norm_num
  field_simp [ht]
  ring

/-- Continuity of k on ℝ. -/
@[fun_prop]
theorem continuous_k : Continuous k := by
  unfold k
  apply Continuous.mul continuous_id
  have h2 : Continuous (fun p : ℝ × ℝ => P p.2 * Real.cos (p.1 * p.2)) := by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-1) 1

/-- Reusable FTC monomial bound on [0, t] for elementary Taylor remainders. -/
private lemma abs_le_of_hasDerivAt_pow {g g' : ℝ → ℝ} {C : ℝ} {n : ℕ}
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
          push_cast
          field_simp [hpos]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t)]
        simp

/-- Continuity of f at 0 (f(t) → 1 as t → 0) via degree-5 Taylor remainder of sin and cos. -/
theorem tendsto_f_zero : Tendsto f (𝓝 0) (𝓝 1) := by
  have h1 : ∀ s ≥ 0, |Real.sin s| ≤ 1 * s ^ 1 := fun s hs => by
    have h := abs_le_of_hasDerivAt_pow (g := Real.sin) (g' := Real.cos) (C := 1) (n := 0)
      Real.sin_zero Real.hasDerivAt_sin Real.continuous_cos
      (fun u _ => by simpa using Real.abs_cos_le_one u) hs
    simpa using h
  have h2 : ∀ s ≥ 0, |Real.cos s - 1| ≤ (1 / 2) * s ^ 2 := fun s hs => by
    have h := abs_le_of_hasDerivAt_pow (g := fun u => Real.cos u - 1)
      (g' := fun u => -Real.sin u) (C := 1) (n := 1)
      (by simp) (fun u => (Real.hasDerivAt_cos u).sub_const 1)
      Real.continuous_sin.neg (fun u hu => by rw [abs_neg]; exact h1 u hu) hs
    linarith [show 1 * s ^ (1 + 1) / ((1 : ℝ) + 1) = (1 / 2) * s ^ 2 by ring]
  have h3 : ∀ s ≥ 0, |Real.sin s - s| ≤ (1 / 6) * s ^ 3 := fun s hs => by
    have h := abs_le_of_hasDerivAt_pow (g := fun u => Real.sin u - u)
      (g' := fun u => Real.cos u - 1) (C := 1 / 2) (n := 2)
      (by simp) (fun u => ((Real.hasDerivAt_sin u).sub (hasDerivAt_id u)).congr_fn_deriv (fun _ => rfl) rfl)
      (by fun_prop) h2 hs
    linarith [show (1 / 2) * s ^ (2 + 1) / ((2 : ℝ) + 1) = (1 / 6) * s ^ 3 by ring]
  have h4 : ∀ s ≥ 0, |Real.cos s - (1 - s ^ 2 / 2)| ≤ (1 / 24) * s ^ 4 := fun s hs => by
    have h := abs_le_of_hasDerivAt_pow (g := fun u => Real.cos u - (1 - u ^ 2 / 2))
      (g' := fun u => -(Real.sin u - u)) (C := 1 / 6) (n := 3)
      (by simp)
      (fun u => ((Real.hasDerivAt_cos u).sub
        ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2))).congr_fn_deriv
        (fun _ => by simp) (by norm_num; ring))
      (by fun_prop) (fun u hu => by rw [abs_neg]; exact h3 u hu) hs
    linarith [show (1 / 6) * s ^ (3 + 1) / ((3 : ℝ) + 1) = (1 / 24) * s ^ 4 by ring]
  have h5 : ∀ s ≥ 0, |Real.sin s - (s - s ^ 3 / 6)| ≤ (1 / 120) * s ^ 5 := fun s hs => by
    have h := abs_le_of_hasDerivAt_pow (g := fun u => Real.sin u - (u - u ^ 3 / 6))
      (g' := fun u => Real.cos u - (1 - u ^ 2 / 2)) (C := 1 / 24) (n := 4)
      (by simp)
      (fun u => ((Real.hasDerivAt_sin u).sub
        ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_fn_deriv
        (fun _ => by simp) (by norm_num; ring))
      (by fun_prop) h4 hs
    linarith [show (1 / 24) * s ^ (4 + 1) / ((4 : ℝ) + 1) = (1 / 120) * s ^ 5 by ring]
  have h6 : ∀ s ≥ 0, |Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)| ≤ (1 / 720) * s ^ 6 := fun s hs => by
    have h := abs_le_of_hasDerivAt_pow (g := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24))
      (g' := fun u => -(Real.sin u - (u - u ^ 3 / 6))) (C := 1 / 120) (n := 5)
      (by simp)
      (fun u => ((Real.hasDerivAt_cos u).sub
        (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24))).congr_fn_deriv
        (fun _ => by simp) (by norm_num; ring))
      (by fun_prop) (fun u hu => by rw [abs_neg]; exact h5 u hu) hs
    linarith [show (1 / 120) * s ^ (5 + 1) / ((5 : ℝ) + 1) = (1 / 720) * s ^ 6 by ring]
  have h7 : ∀ s ≥ 0, |Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)| ≤ (1 / 5040) * s ^ 7 := fun s hs => by
    have h := abs_le_of_hasDerivAt_pow (g := fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120))
      (g' := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24)) (C := 1 / 720) (n := 6)
      (by simp)
      (fun u => ((Real.hasDerivAt_sin u).sub
        (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120))).congr_fn_deriv
        (fun _ => by simp) (by norm_num; ring))
      (by fun_prop) h6 hs
    linarith [show (1 / 720) * s ^ (6 + 1) / ((6 : ℝ) + 1) = (1 / 5040) * s ^ 7 by ring]
  have hcos_taylor : ∀ t : ℝ, |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)| ≤ |t| ^ 6 / 720 := by
    intro t
    rcases le_total 0 t with ht | ht
    · have := h6 t ht; rw [abs_of_nonneg ht]; linarith
    · have hnt := h6 (-t) (neg_nonneg.mpr ht)
      rw [Real.cos_neg] at hnt
      have heq2 : (-t) ^ 2 = t ^ 2 := by ring
      have heq4 : (-t) ^ 4 = t ^ 4 := by ring
      rw [heq2, heq4] at hnt
      rw [abs_of_nonpos ht]
      linarith
  have hsin_taylor : ∀ t : ℝ, |Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120)| ≤ |t| ^ 7 / 5040 := by
    intro t
    rcases le_total 0 t with ht | ht
    · have := h7 t ht; rw [abs_of_nonneg ht]; linarith
    · have hnt := h7 (-t) (neg_nonneg.mpr ht)
      have h2 : Real.sin (-t) - (-t - (-t) ^ 3 / 6 + (-t) ^ 5 / 120) =
          -(Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120)) := by rw [Real.sin_neg]; ring
      rw [h2, abs_neg] at hnt
      rw [abs_of_nonpos ht]
      linarith
  have hbound : ∀ t : ℝ, |t| ≤ 1 → |f t - 1| ≤ 20 * t ^ 2 := by
    intro t ht1
    by_cases ht0 : t = 0
    · simp [ht0, f]
    · simp only [f, ht0, ↓reduceIte]
      set rc := Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)
      set rs := Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120)
      have hcos_eq : Real.cos t = 1 - t ^ 2 / 2 + t ^ 4 / 24 + rc := by simp [rc]
      have hsin_eq : Real.sin t = t - t ^ 3 / 6 + t ^ 5 / 120 + rs := by simp [rs]
      have hdiff : (-288 * Real.cos t / t ^ 2 - 147 * Real.sin t / t ^ 3 -
          1305 * Real.cos t / t ^ 4 + 1305 * Real.sin t / t ^ 5) / 125 - 1 =
          (-288 * rc / t ^ 2 - 147 * rs / t ^ 3 - 1305 * rc / t ^ 4 + 1305 * rs / t ^ 5) / 125 -
          529 * t ^ 2 / 5000 := by
        rw [hcos_eq, hsin_eq]
        field_simp [ht0]
        ring
      rw [hdiff]
      have hrc : |rc| ≤ |t| ^ 6 / 720 := hcos_taylor t
      have hrs : |rs| ≤ |t| ^ 7 / 5040 := hsin_taylor t
      have htpos : 0 < |t| := abs_pos.mpr ht0
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      have ht4 : |t| ^ 4 ≤ t ^ 2 := by
        have hle : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
        have : |t| ^ 4 = |t| ^ 2 * |t| ^ 2 := by ring
        nlinarith [sq_nonneg t]
      have h1' : |rc / t ^ 2| ≤ t ^ 2 / 720 := by
        rw [abs_div, abs_pow]
        have := div_le_div_of_nonneg_right hrc (pow_nonneg htpos.le 2)
        have heq : |t| ^ 6 / 720 / |t| ^ 2 = |t| ^ 4 / 720 := by field_simp [htpos.ne']
        linarith
      have h2' : |rs / t ^ 3| ≤ t ^ 2 / 5040 := by
        rw [abs_div, abs_pow]
        have := div_le_div_of_nonneg_right hrs (pow_nonneg htpos.le 3)
        have heq : |t| ^ 7 / 5040 / |t| ^ 3 = |t| ^ 4 / 5040 := by field_simp [htpos.ne']
        linarith
      have h3' : |rc / t ^ 4| ≤ t ^ 2 / 720 := by
        rw [abs_div, abs_pow]
        have := div_le_div_of_nonneg_right hrc (pow_nonneg htpos.le 4)
        have heq : |t| ^ 6 / 720 / |t| ^ 4 = t ^ 2 / 720 := by rw [← hsq]; field_simp [htpos.ne']
        linarith
      have h4' : |rs / t ^ 5| ≤ t ^ 2 / 5040 := by
        rw [abs_div, abs_pow]
        have := div_le_div_of_nonneg_right hrs (pow_nonneg htpos.le 5)
        have heq : |t| ^ 7 / 5040 / |t| ^ 5 = t ^ 2 / 5040 := by rw [← hsq]; field_simp [htpos.ne']
        linarith
      have htri : |(-288 * rc / t ^ 2 - 147 * rs / t ^ 3 - 1305 * rc / t ^ 4 + 1305 * rs / t ^ 5) / 125 -
          529 * t ^ 2 / 5000| ≤
          (288 * |rc / t ^ 2| + 147 * |rs / t ^ 3| + 1305 * |rc / t ^ 4| + 1305 * |rs / t ^ 5|) / 125 +
          529 * t ^ 2 / 5000 := by
        have hrew : (-288 * rc / t ^ 2 - 147 * rs / t ^ 3 - 1305 * rc / t ^ 4 + 1305 * rs / t ^ 5) =
            (-288 * (rc / t ^ 2) + (-147) * (rs / t ^ 3) + (-1305) * (rc / t ^ 4) + 1305 * (rs / t ^ 5)) := by ring
        rw [hrew]
        calc |((-288 * (rc / t ^ 2) + -147 * (rs / t ^ 3) + -1305 * (rc / t ^ 4) + 1305 * (rs / t ^ 5)) / 125) -
              529 * t ^ 2 / 5000|
            ≤ |(-288 * (rc / t ^ 2) + -147 * (rs / t ^ 3) + -1305 * (rc / t ^ 4) + 1305 * (rs / t ^ 5)) / 125| +
              |529 * t ^ 2 / 5000| := abs_sub _ _
          _ ≤ (288 * |rc / t ^ 2| + 147 * |rs / t ^ 3| + 1305 * |rc / t ^ 4| + 1305 * |rs / t ^ 5|) / 125 +
              529 * t ^ 2 / 5000 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 125),
                  abs_of_nonneg (by positivity : 0 ≤ 529 * t ^ 2 / 5000)]
              have ha := abs_add_le (-288 * (rc / t ^ 2) + -147 * (rs / t ^ 3) + -1305 * (rc / t ^ 4))
                (1305 * (rs / t ^ 5))
              have hb := abs_add_le (-288 * (rc / t ^ 2) + -147 * (rs / t ^ 3)) (-1305 * (rc / t ^ 4))
              have hc := abs_add_le (-288 * (rc / t ^ 2)) (-147 * (rs / t ^ 3))
              simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 288),
                abs_of_pos (by norm_num : (0 : ℝ) < 147),
                abs_of_pos (by norm_num : (0 : ℝ) < 1305)] at ha hb hc
              linarith
      linarith [sq_nonneg t]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min 1 (Real.sqrt (ε / 20)), lt_min one_pos (Real.sqrt_pos.mpr (by positivity)), fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  rw [Real.dist_eq]
  have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht (min_le_left _ _)).le
  have hts : |t| < Real.sqrt (ε / 20) := lt_of_lt_of_le ht (min_le_right _ _)
  have hsq : t ^ 2 < ε / 20 := by
    have hpos : 0 ≤ ε / 20 := by positivity
    have hlt : |t| < |Real.sqrt (ε / 20)| := by rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hlt2 := sq_lt_sq.mpr hlt
    rwa [Real.sq_sqrt hpos] at hlt2
  linarith [hbound t ht1]

/-- Continuity of f on all of ℝ. -/
@[fun_prop]
theorem continuous_f : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, show f 0 = 1 by simp [f]]
    exact tendsto_f_zero
  · exact (hasDerivAt_f ht).continuousAt

/-- Fundamental theorem of calculus for k = -f' on any interval [a, b] with 0 ≤ a ≤ b. -/
theorem integral_k_eq_f_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, k t = f a - f b := by
  have h_open : ∀ t ∈ Ioo a b, HasDerivAt (fun s => -f s) (k t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_le_of_lt ha ht.1).ne'
    exact (hasDerivAt_f ht0).neg.congr_fn_deriv (fun _ => rfl) (neg_neg _).symm
  have hcont : ContinuousOn (fun s => -f s) (Icc a b) := continuous_f.neg.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont h_open
    (continuous_k.intervalIntegrable a b)
  linarith

/-- Decay bound |f(t)| ≤ 25 / t^2 for t ≥ 1. -/
theorem abs_f_le {t : ℝ} (ht : 1 ≤ t) : |f t| ≤ 25 / t ^ 2 := by
  have ht0 : t ≠ 0 := by linarith
  have htpos : 0 < t := by linarith
  simp only [f, ht0, ↓reduceIte]
  have hrew : (-288 * Real.cos t / t ^ 2 - 147 * Real.sin t / t ^ 3 -
      1305 * Real.cos t / t ^ 4 + 1305 * Real.sin t / t ^ 5) / 125 =
      (-288 * (Real.cos t / t ^ 2) + -147 * (Real.sin t / t ^ 3) +
       -1305 * (Real.cos t / t ^ 4) + 1305 * (Real.sin t / t ^ 5)) / 125 := by ring
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 125)]
  have h1 : |Real.cos t / t ^ 2| ≤ 1 / t ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos htpos 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (pow_nonneg htpos.le 2)
  have h2 : |Real.sin t / t ^ 3| ≤ 1 / t ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos htpos 3)]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (pow_nonneg htpos.le 3)).trans
      (one_div_le_one_div_of_le (pow_pos htpos 2) (pow_le_pow_right₀ ht (by omega)))
  have h3 : |Real.cos t / t ^ 4| ≤ 1 / t ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos htpos 4)]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (pow_nonneg htpos.le 4)).trans
      (one_div_le_one_div_of_le (pow_pos htpos 2) (pow_le_pow_right₀ ht (by omega)))
  have h4 : |Real.sin t / t ^ 5| ≤ 1 / t ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos htpos 5)]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (pow_nonneg htpos.le 5)).trans
      (one_div_le_one_div_of_le (pow_pos htpos 2) (pow_le_pow_right₀ ht (by omega)))
  have ha := abs_add_le (-288 * (Real.cos t / t ^ 2) + -147 * (Real.sin t / t ^ 3) +
    -1305 * (Real.cos t / t ^ 4)) (1305 * (Real.sin t / t ^ 5))
  have hb := abs_add_le (-288 * (Real.cos t / t ^ 2) + -147 * (Real.sin t / t ^ 3))
    (-1305 * (Real.cos t / t ^ 4))
  have hc := abs_add_le (-288 * (Real.cos t / t ^ 2)) (-147 * (Real.sin t / t ^ 3))
  simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 288),
    abs_of_pos (by norm_num : (0 : ℝ) < 147),
    abs_of_pos (by norm_num : (0 : ℝ) < 1305)] at ha hb hc
  have hsum : (288 * (1 / t ^ 2) + 147 * (1 / t ^ 2) + 1305 * (1 / t ^ 2) + 1305 * (1 / t ^ 2)) / 125 ≤
      25 * (1 / t ^ 2) := by
    have : 0 < 1 / t ^ 2 := by positivity
    nlinarith
  have h25 : 25 / t ^ 2 = 25 * (1 / t ^ 2) := by ring
  linarith

/-- Decay bound |k(t)| ≤ 130 / t^2 for t ≥ 1. -/
theorem abs_k_le {t : ℝ} (ht : 1 ≤ t) : |k t| ≤ 130 / t ^ 2 := by
  have ht0 : t ≠ 0 := by linarith
  have htpos : 0 < t := by linarith
  rw [k_eq_explicit ht0]
  unfold kExplicit
  have hrew : (-288 * Real.sin t / t ^ 2 - 429 * Real.cos t / t ^ 3 -
      1746 * Real.sin t / t ^ 4 - 6525 * Real.cos t / t ^ 5 + 6525 * Real.sin t / t ^ 6) / 125 =
      (-288 * (Real.sin t / t ^ 2) + -429 * (Real.cos t / t ^ 3) +
       -1746 * (Real.sin t / t ^ 4) + -6525 * (Real.cos t / t ^ 5) +
       6525 * (Real.sin t / t ^ 6)) / 125 := by ring
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 125)]
  have h2 : |Real.sin t / t ^ 2| ≤ 1 / t ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos htpos 2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (pow_nonneg htpos.le 2)
  have h3 : |Real.cos t / t ^ 3| ≤ 1 / t ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos htpos 3)]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (pow_nonneg htpos.le 3)).trans
      (one_div_le_one_div_of_le (pow_pos htpos 2) (pow_le_pow_right₀ ht (by omega)))
  have h4 : |Real.sin t / t ^ 4| ≤ 1 / t ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos htpos 4)]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (pow_nonneg htpos.le 4)).trans
      (one_div_le_one_div_of_le (pow_pos htpos 2) (pow_le_pow_right₀ ht (by omega)))
  have h5 : |Real.cos t / t ^ 5| ≤ 1 / t ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos htpos 5)]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (pow_nonneg htpos.le 5)).trans
      (one_div_le_one_div_of_le (pow_pos htpos 2) (pow_le_pow_right₀ ht (by omega)))
  have h6 : |Real.sin t / t ^ 6| ≤ 1 / t ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos htpos 6)]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (pow_nonneg htpos.le 6)).trans
      (one_div_le_one_div_of_le (pow_pos htpos 2) (pow_le_pow_right₀ ht (by omega)))
  have ha := abs_add_le (-288 * (Real.sin t / t ^ 2) + -429 * (Real.cos t / t ^ 3) +
    -1746 * (Real.sin t / t ^ 4) + -6525 * (Real.cos t / t ^ 5)) (6525 * (Real.sin t / t ^ 6))
  have hb := abs_add_le (-288 * (Real.sin t / t ^ 2) + -429 * (Real.cos t / t ^ 3) +
    -1746 * (Real.sin t / t ^ 4)) (-6525 * (Real.cos t / t ^ 5))
  have hc := abs_add_le (-288 * (Real.sin t / t ^ 2) + -429 * (Real.cos t / t ^ 3))
    (-1746 * (Real.sin t / t ^ 4))
  have hd := abs_add_le (-288 * (Real.sin t / t ^ 2)) (-429 * (Real.cos t / t ^ 3))
  simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 288),
    abs_of_pos (by norm_num : (0 : ℝ) < 429), abs_of_pos (by norm_num : (0 : ℝ) < 1746),
    abs_of_pos (by norm_num : (0 : ℝ) < 6525)] at ha hb hc hd
  have hsum : (288 * (1 / t ^ 2) + 429 * (1 / t ^ 2) + 1746 * (1 / t ^ 2) +
      6525 * (1 / t ^ 2) + 6525 * (1 / t ^ 2)) / 125 ≤ 130 * (1 / t ^ 2) := by
    have : 0 < 1 / t ^ 2 := by positivity
    nlinarith
  have h130 : 130 / t ^ 2 = 130 * (1 / t ^ 2) := by ring
  linarith

/-- k is absolutely integrable on (0, ∞). -/
theorem integrableOn_k : IntegrableOn k (Ioi (0 : ℝ)) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · exact IntegrableOn.mono_set continuous_k.continuousOn.integrableOn_Icc Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun t : ℝ => 130 * t ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 130
    refine hdom.mono' continuous_k.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    rw [Real.norm_eq_abs]
    calc |k t| ≤ 130 / t ^ 2 := abs_k_le ht1
      _ = 130 * t ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_two, div_eq_mul_inv]

/-- Helper: 1 / t^n is integrable on Ioi T for n ≥ 2 and T > 0. -/
lemma integrableOn_Ioi_inv_pow {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ n) (Ioi T) := by
  have hlt : (-(n : ℝ)) < -1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrpow := integrableOn_Ioi_rpow_of_lt hlt hT
  refine IntegrableOn.congr_fun hrpow (fun t ht => ?_) measurableSet_Ioi
  have htpos : 0 < t := lt_trans hT ht
  rw [Real.rpow_neg htpos.le, Real.rpow_natCast, one_div]

/-- Explicit integral ∫_T^∞ 1 / t^n dt = 1 / ((n - 1) * T^(n - 1)) for n ≥ 2 and T > 0. -/
lemma integral_Ioi_inv_pow {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n) :
    ∫ t in Ioi T, (1 : ℝ) / t ^ n = 1 / (((n : ℝ) - 1) * T ^ (n - 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hderiv : ∀ x ∈ Ici T,
      HasDerivAt (fun t : ℝ => -1 / (((n : ℝ) - 1) * t ^ (n - 1))) (1 / x ^ n) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hT hx).ne'
    have hd := (hasDerivAt_pow (n - 1) x).const_mul ((n : ℝ) - 1)
    have hdiv := (hasDerivAt_const x (-1 : ℝ)).div hd (mul_ne_zero hn1.ne' (pow_ne_zero _ hx0))
    refine hdiv.congr_fn_deriv (fun _ => rfl) ?_
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hpow : x ^ n = x ^ (n - 1 - 1) * x ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hpow1 : x ^ (n - 1) = x ^ (n - 1 - 1) * x := by
      rw [← pow_succ]; congr 1; omega
    rw [hcast, hpow, hpow1]
    field_simp [hx0, hn1.ne']
    ring
  have htend : Tendsto (fun t : ℝ => -1 / (((n : ℝ) - 1) * t ^ (n - 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (n - 1)) atTop atTop :=
      tendsto_pow_atTop (by omega)
    have h2 : Tendsto (fun t : ℝ => ((n : ℝ) - 1) * t ^ (n - 1)) atTop atTop :=
      Tendsto.const_mul_atTop hn1 h1
    exact tendsto_const_nhds.div_atTop h2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_inv_pow hT hn) htend]
  ring

/-- ∫_0^π |cos s| ds = 2. -/
private lemma integral_abs_cos_zero_pi : ∫ s in (0 : ℝ)..Real.pi, |Real.cos s| = 2 := by
  have h1 : ∫ s in (0 : ℝ)..(Real.pi / 2), |Real.cos s| = 1 := by
    have heq : EqOn (fun s => |Real.cos s|) Real.cos (uIcc 0 (Real.pi / 2)) := by
      intro s hs
      rw [uIcc_of_le (by positivity)] at hs
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos]
    simp
  have h2 : ∫ s in (Real.pi / 2)..Real.pi, |Real.cos s| = 1 := by
    have heq : EqOn (fun s => |Real.cos s|) (fun s => -Real.cos s) (uIcc (Real.pi / 2) Real.pi) := by
      intro s hs
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hs
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2, Real.pi_pos]))
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_cos]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_cos.abs.intervalIntegrable 0 (Real.pi / 2))
    (Real.continuous_cos.abs.intervalIntegrable (Real.pi / 2) Real.pi), h1, h2]
  norm_num

/-- Sharp oscillatory tail bound ∫_T^∞ |cos t| / t^2 dt ≤ (2 / π) / T + 2 / T^2 for T > 0. -/
lemma integral_Ioi_abs_cos_div_sq_le {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, |Real.cos t| / t ^ 2 ≤ (2 / Real.pi) / T + 2 / T ^ 2 := by
  let g : ℝ → ℝ := fun s => |Real.cos s| - 2 / Real.pi
  let G : ℝ → ℝ := fun u => ∫ s in T..u, g s
  have hg_cont : Continuous g := Real.continuous_cos.abs.sub continuous_const
  have hg_per : Function.Periodic g Real.pi := fun s => by
    simp only [g, Real.cos_add_pi, abs_neg]
  have hg_zero_period : ∀ a : ℝ, ∫ s in a..(a + Real.pi), g s = 0 := by
    intro a
    rw [Function.Periodic.intervalIntegral_add_eq hg_per a 0, zero_add]
    simp only [g]
    rw [intervalIntegral.integral_sub (Real.continuous_cos.abs.intervalIntegrable 0 Real.pi)
      (continuous_const.intervalIntegrable 0 Real.pi), integral_abs_cos_zero_pi,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [Real.pi_pos.ne']
    ring
  have hG_bound : ∀ u ≥ T, |G u| ≤ 2 := by
    intro u hu
    let m : ℕ := Nat.floor ((u - T) / Real.pi)
    have hm_le : (m : ℝ) * Real.pi ≤ u - T := by
      have := Nat.floor_le (div_nonneg (sub_nonneg.mpr hu) Real.pi_pos.le)
      exact (le_div_iff₀ Real.pi_pos).mp this
    have hu_lt : u - T < ((m : ℝ) + 1) * Real.pi := by
      have := Nat.lt_floor_add_one ((u - T) / Real.pi)
      exact (div_lt_iff₀ Real.pi_pos).mp this
    have hshift : ∀ k : ℕ, ∫ s in T..(T + (k : ℝ) * Real.pi), g s = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : T + ((k + 1 : ℕ) : ℝ) * Real.pi = (T + (k : ℝ) * Real.pi) + Real.pi := by
          push_cast; ring
        rw [hstep, ← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _), ih, zero_add,
          hg_zero_period]
    have hG_eq : G u = ∫ s in (T + (m : ℝ) * Real.pi)..u, g s := by
      unfold G
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable T (T + (m : ℝ) * Real.pi))
        (hg_cont.intervalIntegrable (T + (m : ℝ) * Real.pi) u), hshift m, zero_add]
    rw [hG_eq]
    set a := T + (m : ℝ) * Real.pi
    have hau : a ≤ u := by linarith
    have hua : u ≤ a + Real.pi := by linarith
    have hpart1_nn : 0 ≤ ∫ s in a..u, |Real.cos s| :=
      intervalIntegral.integral_nonneg hau fun s _ => abs_nonneg _
    have hpart1_le : ∫ s in a..u, |Real.cos s| ≤ 2 := by
      have hsub : (∫ s in a..u, |Real.cos s|) + ∫ s in u..(a + Real.pi), |Real.cos s| =
          ∫ s in a..(a + Real.pi), |Real.cos s| :=
        intervalIntegral.integral_add_adjacent_intervals
          (Real.continuous_cos.abs.intervalIntegrable a u)
          (Real.continuous_cos.abs.intervalIntegrable u (a + Real.pi))
      have hrem_nn : 0 ≤ ∫ s in u..(a + Real.pi), |Real.cos s| :=
        intervalIntegral.integral_nonneg hua fun s _ => abs_nonneg _
      have hper_cos : Function.Periodic (fun s => |Real.cos s|) Real.pi := fun s => by
        simp [Real.cos_add_pi]
      have hfull : ∫ s in a..(a + Real.pi), |Real.cos s| = 2 := by
        rw [Function.Periodic.intervalIntegral_add_eq hper_cos a 0, zero_add, integral_abs_cos_zero_pi]
      linarith
    have hpart2_eq : ∫ _ in a..u, (2 / Real.pi : ℝ) = (u - a) * (2 / Real.pi) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hpart2_nn : 0 ≤ (u - a) * (2 / Real.pi) := by
      have : 0 ≤ u - a := sub_nonneg.mpr hau
      positivity
    have hpart2_le : (u - a) * (2 / Real.pi) ≤ 2 := by
      have : u - a ≤ Real.pi := by linarith
      calc (u - a) * (2 / Real.pi) ≤ Real.pi * (2 / Real.pi) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 := by field_simp [Real.pi_pos.ne']
    have hdiff : ∫ s in a..u, g s = (∫ s in a..u, |Real.cos s|) - (u - a) * (2 / Real.pi) := by
      simp only [g]
      rw [intervalIntegral.integral_sub (Real.continuous_cos.abs.intervalIntegrable a u)
        (continuous_const.intervalIntegrable a u), hpart2_eq]
    rw [hdiff, abs_le]
    constructor <;> linarith
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable T t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]; exact fun t => (hG_deriv t).continuousAt
  have h_ibp : ∀ R ≥ T, ∫ t in T..R, g t / t ^ 2 =
      G R / R ^ 2 + ∫ t in T..R, G t * (2 / t ^ 3) := by
    intro R hR
    have hderiv_prod : ∀ t ∈ uIcc T R,
        HasDerivAt (fun s => G s / s ^ 2) (g t / t ^ 2 - G t * (2 / t ^ 3)) t := by
      intro t ht
      rw [uIcc_of_le hR] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hT ht.1).ne'
      have hd := (hG_deriv t).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
      refine hd.congr_fn_deriv (fun _ => rfl) ?_
      norm_num; field_simp [ht0]
    have hcont1 : IntervalIntegrable (fun t => g t / t ^ 2) volume T R :=
      (hg_cont.continuousOn.div (continuous_pow 2).continuousOn
        (fun t (ht : t ∈ Icc T R) => pow_ne_zero 2 (lt_of_lt_of_le hT ht.1).ne')).intervalIntegrable_of_Icc hR
    have hcont2 : IntervalIntegrable (fun t => G t * (2 / t ^ 3)) volume T R :=
      (hG_cont.continuousOn.mul (continuousOn_const.div (continuous_pow 3).continuousOn
        (fun t (ht : t ∈ Icc T R) => pow_ne_zero 3 (lt_of_lt_of_le hT ht.1).ne'))).intervalIntegrable_of_Icc hR
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod (hcont1.sub hcont2)
    have hGT : G T = 0 := by simp [G]
    rw [intervalIntegral.integral_sub hcont1 hcont2, hGT, zero_div, sub_zero] at hftc
    linarith
  have hint_abs : IntegrableOn (fun t : ℝ => |Real.cos t| / t ^ 2) (Ioi T) := by
    refine (integrableOn_Ioi_inv_pow hT (by omega : 2 ≤ 2)).mono'
      ((Real.continuous_cos.abs.continuousOn.div (continuous_pow 2).continuousOn
        (fun t (ht : t ∈ Ioi T) => pow_ne_zero 2 (lt_trans hT ht).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hT ht
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (pow_pos htpos 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (pow_nonneg htpos.le 2)
  have hint_inv2 : IntegrableOn (fun t : ℝ => (2 / Real.pi) / t ^ 2) (Ioi T) := by
    have hdom := (integrableOn_Ioi_inv_pow hT (by omega : 2 ≤ 2)).const_mul (2 / Real.pi)
    refine IntegrableOn.congr_fun hdom (fun t _ => by ring) measurableSet_Ioi
  have hint_g : IntegrableOn (fun t : ℝ => g t / t ^ 2) (Ioi T) := by
    have hsub := hint_abs.sub hint_inv2
    refine IntegrableOn.congr_fun hsub (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, g, sub_div]
  have hint_rhs : IntegrableOn (fun t : ℝ => G t * (2 / t ^ 3)) (Ioi T) := by
    have hdom := (integrableOn_Ioi_inv_pow hT (by omega : 2 ≤ 3)).const_mul 4
    refine hdom.mono'
      ((hG_cont.continuousOn.mul (continuousOn_const.div (continuous_pow 3).continuousOn
        (fun t (ht : t ∈ Ioi T) => pow_ne_zero 3 (lt_trans hT ht).ne'))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hT ht
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos htpos 3)]
    have hG := hG_bound t ht.le
    calc |G t| * (2 / t ^ 3) ≤ 2 * (2 / t ^ 3) :=
          mul_le_mul_of_nonneg_right hG (by positivity)
      _ = 4 * (1 / t ^ 3) := by ring
  have hlim_lhs : Tendsto (fun R => ∫ t in T..R, g t / t ^ 2) atTop
      (𝓝 (∫ t in Ioi T, g t / t ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi T hint_g tendsto_id
  have hlim_term : Tendsto (fun R => G R / R ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun R : ℝ => 2 / R ^ 2) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega)))
    filter_upwards [eventually_ge_atTop T] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le hT hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hRpos 2)]
    exact div_le_div_of_nonneg_right (hG_bound R hR) (pow_nonneg hRpos.le 2)
  have hlim_rhs : Tendsto (fun R => G R / R ^ 2 + ∫ t in T..R, G t * (2 / t ^ 3)) atTop
      (𝓝 (0 + ∫ t in Ioi T, G t * (2 / t ^ 3))) :=
    hlim_term.add (intervalIntegral_tendsto_integral_Ioi T hint_rhs tendsto_id)
  have hlim_lhs' : Tendsto (fun R => G R / R ^ 2 + ∫ t in T..R, G t * (2 / t ^ 3)) atTop
      (𝓝 (∫ t in Ioi T, g t / t ^ 2)) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [eventually_ge_atTop T] with R hR
    exact h_ibp R hR
  have heq_Ioi : ∫ t in Ioi T, g t / t ^ 2 = ∫ t in Ioi T, G t * (2 / t ^ 3) := by
    have := tendsto_nhds_unique hlim_lhs' hlim_rhs
    simpa using this
  have hbound_rhs : ∫ t in Ioi T, G t * (2 / t ^ 3) ≤ 2 / T ^ 2 := by
    have hint4 := (integrableOn_Ioi_inv_pow hT (by omega : 2 ≤ 3)).const_mul 4
    calc ∫ t in Ioi T, G t * (2 / t ^ 3)
        ≤ ∫ t in Ioi T, 4 * (1 / t ^ 3) := by
          refine setIntegral_mono_ae_restrict hint_rhs hint4 ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have htpos : 0 < t := lt_trans hT ht
          have hG := (abs_le.mp (hG_bound t ht.le)).2
          calc G t * (2 / t ^ 3) ≤ 2 * (2 / t ^ 3) :=
                mul_le_mul_of_nonneg_right hG (by positivity)
            _ = 4 * (1 / t ^ 3) := by ring
      _ = 4 * ∫ t in Ioi T, (1 : ℝ) / t ^ 3 := integral_const_mul 4 _
      _ = 4 * (1 / (((3 : ℕ) : ℝ) - 1) / T ^ (3 - 1)) := by
          rw [integral_Ioi_inv_pow hT (by omega : 2 ≤ 3)]; ring
      _ = 2 / T ^ 2 := by norm_num; ring
  have hsplit_g : ∫ t in Ioi T, g t / t ^ 2 =
      (∫ t in Ioi T, |Real.cos t| / t ^ 2) - (∫ t in Ioi T, (2 / Real.pi) / t ^ 2) := by
    have hfun : EqOn (fun t => g t / t ^ 2) (fun t => |Real.cos t| / t ^ 2 - (2 / Real.pi) / t ^ 2)
        (Ioi T) := fun t _ => by simp only [g, sub_div]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_sub hint_abs hint_inv2]
  have hmean : ∫ t in Ioi T, (2 / Real.pi) / t ^ 2 = (2 / Real.pi) / T := by
    have hfun : EqOn (fun t : ℝ => (2 / Real.pi) / t ^ 2)
        (fun t : ℝ => (2 / Real.pi) * (1 / t ^ 2)) (Ioi T) := fun t _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
        integral_Ioi_inv_pow hT (by omega : 2 ≤ 2)]
    norm_num
    ring
  linarith

/-- Section 3 tail bound B_T < 1102 / 10^6 at T = 900 for any C¹ curve m with ‖m‖ ≤ 1, ‖m'‖ ≤ D. -/
theorem tail_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m m' : ℝ → E} (hm_deriv : ∀ t ≥ (900 : ℝ), HasDerivAt m (m' t) t)
    (hm'_cont : ContinuousOn m' (Ici (900 : ℝ)))
    (hm_norm : ∀ t ≥ (900 : ℝ), ‖m t‖ ≤ 1)
    (hm'_norm : ∀ t ≥ (900 : ℝ), ‖m' t‖ ≤ DConst) :
    IntegrableOn (fun t => k t • m t) (Ioi (900 : ℝ)) ∧
    ‖∫ t in Ioi (900 : ℝ), k t • m t‖ ≤ 1102 / 10 ^ 6 := by
  have hT : (0 : ℝ) < 900 := by norm_num
  have hm_cont : ContinuousOn m (Ici (900 : ℝ)) := fun t ht =>
    (hm_deriv t ht).continuousAt.continuousWithinAt
  have hint_km : IntegrableOn (fun t => k t • m t) (Ioi (900 : ℝ)) := by
    have hdom := IntegrableOn.mono_set integrableOn_k.norm (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 900))
    refine hdom.mono' ((continuous_k.continuousOn.smul hm_cont).mono Ioi_subset_Ici_self
      |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_eq_abs]
    calc |k t| * ‖m t‖ ≤ |k t| * 1 := mul_le_mul_of_nonneg_left (hm_norm t ht.le) (abs_nonneg _)
      _ = |k t| := mul_one _
  refine ⟨hint_km, ?_⟩
  have hint_f : IntegrableOn (fun t => |f t|) (Ioi (900 : ℝ)) := by
    have hdom := (integrableOn_Ioi_inv_pow hT (by omega : 2 ≤ 2)).const_mul 25
    refine hdom.mono' continuous_f.abs.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := by linarith [ht.out]
    rw [Real.norm_eq_abs, abs_abs]
    have := abs_f_le ht1
    linarith [show 25 * (1 / t ^ 2) = 25 / t ^ 2 by ring]
  have hint_fm' : IntegrableOn (fun t => f t • m' t) (Ioi (900 : ℝ)) := by
    have hdom := hint_f.const_mul DConst
    refine hdom.mono' ((continuous_f.continuousOn.smul hm'_cont).mono Ioi_subset_Ici_self
      |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_eq_abs]
    calc |f t| * ‖m' t‖ ≤ |f t| * DConst :=
          mul_le_mul_of_nonneg_left (hm'_norm t ht.le) (abs_nonneg _)
      _ = DConst * |f t| := mul_comm _ _
  have h_ibp : ∀ R ≥ (900 : ℝ),
      ∫ t in (900 : ℝ)..R, k t • m t =
        f 900 • m 900 - f R • m R + ∫ t in (900 : ℝ)..R, f t • m' t := by
    intro R hR
    have hd : ∀ t ∈ uIcc (900 : ℝ) R,
        HasDerivAt (fun s => (-f s) • m s) (k t • m t + (-f t) • m' t) t := by
      intro t ht
      rw [uIcc_of_le hR] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hdf : HasDerivAt (fun s => -f s) (k t) t :=
        (hasDerivAt_f ht0).neg.congr_fn_deriv (fun _ => rfl) (neg_neg _).symm
      exact (hdf.smul (hm_deriv t ht.1)).congr_fn_deriv (fun _ => rfl) (add_comm _ _)
    have hcont1 : IntervalIntegrable (fun t => k t • m t) volume 900 R :=
      (continuous_k.continuousOn.smul (hm_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hR
    have hcont2 : IntervalIntegrable (fun t => (-f t) • m' t) volume 900 R :=
      (continuous_f.neg.continuousOn.smul (hm'_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hR
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont1.add hcont2)
    rw [intervalIntegral.integral_add hcont1 hcont2] at hftc
    have hneg : ∫ t in (900 : ℝ)..R, (-f t) • m' t = -(∫ t in (900 : ℝ)..R, f t • m' t) := by
      simp_rw [neg_smul]
      exact intervalIntegral.integral_neg
    rw [hneg] at hftc
    have hsub : (-f R) • m R - (-f 900) • m 900 = f 900 • m 900 - f R • m R := by
      simp only [neg_smul]; abel
    rw [hsub] at hftc
    rw [← sub_eq_add_neg] at hftc
    exact eq_add_of_sub_eq hftc
  have hlim_lhs : Tendsto (fun R => ∫ t in (900 : ℝ)..R, k t • m t) atTop
      (𝓝 (∫ t in Ioi (900 : ℝ), k t • m t)) :=
    intervalIntegral_tendsto_integral_Ioi 900 hint_km tendsto_id
  have hlim_end : Tendsto (fun R => f R • m R) atTop (𝓝 (0 : E)) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun R : ℝ => 25 / R ^ 2) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega)))
    filter_upwards [eventually_ge_atTop (900 : ℝ)] with R hR
    rw [norm_smul, Real.norm_eq_abs]
    calc |f R| * ‖m R‖ ≤ |f R| * 1 := mul_le_mul_of_nonneg_left (hm_norm R hR) (abs_nonneg _)
      _ = |f R| := mul_one _
      _ ≤ 25 / R ^ 2 := abs_f_le (by linarith)
  have hlim_rhs : Tendsto (fun R => f 900 • m 900 - f R • m R + ∫ t in (900 : ℝ)..R, f t • m' t)
      atTop (𝓝 (f 900 • m 900 - 0 + ∫ t in Ioi (900 : ℝ), f t • m' t)) :=
    ((tendsto_const_nhds.sub hlim_end).add
      (intervalIntegral_tendsto_integral_Ioi 900 hint_fm' tendsto_id))
  have hlim_lhs' : Tendsto (fun R => f 900 • m 900 - f R • m R + ∫ t in (900 : ℝ)..R, f t • m' t)
      atTop (𝓝 (∫ t in Ioi (900 : ℝ), k t • m t)) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [eventually_ge_atTop (900 : ℝ)] with R hR
    exact h_ibp R hR
  have heq_Ioi : ∫ t in Ioi (900 : ℝ), k t • m t =
      f 900 • m 900 + ∫ t in Ioi (900 : ℝ), f t • m' t := by
    have h := tendsto_nhds_unique hlim_lhs' hlim_rhs
    simpa using h
  rw [heq_Ioi]
  have hf_term : ∀ t ≥ (900 : ℝ),
      |f t| ≤ (288 * (|Real.cos t| / t ^ 2) + 147 * (1 / t ^ 3) +
               1305 * (1 / t ^ 4) + 1305 * (1 / t ^ 5)) / 125 := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have htpos : 0 < t := by linarith
    simp only [f, ht0, ↓reduceIte]
    have hrew : (-288 * Real.cos t / t ^ 2 - 147 * Real.sin t / t ^ 3 -
        1305 * Real.cos t / t ^ 4 + 1305 * Real.sin t / t ^ 5) / 125 =
        (-288 * (Real.cos t / t ^ 2) + -147 * (Real.sin t / t ^ 3) +
         -1305 * (Real.cos t / t ^ 4) + 1305 * (Real.sin t / t ^ 5)) / 125 := by ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 125)]
    have h2 : |Real.cos t / t ^ 2| = |Real.cos t| / t ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos htpos 2)]
    have h3 : |Real.sin t / t ^ 3| ≤ 1 / t ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos htpos 3)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (pow_nonneg htpos.le 3)
    have h4 : |Real.cos t / t ^ 4| ≤ 1 / t ^ 4 := by
      rw [abs_div, abs_of_pos (pow_pos htpos 4)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (pow_nonneg htpos.le 4)
    have h5 : |Real.sin t / t ^ 5| ≤ 1 / t ^ 5 := by
      rw [abs_div, abs_of_pos (pow_pos htpos 5)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (pow_nonneg htpos.le 5)
    have ha := abs_add_le (-288 * (Real.cos t / t ^ 2) + -147 * (Real.sin t / t ^ 3) +
      -1305 * (Real.cos t / t ^ 4)) (1305 * (Real.sin t / t ^ 5))
    have hb := abs_add_le (-288 * (Real.cos t / t ^ 2) + -147 * (Real.sin t / t ^ 3))
      (-1305 * (Real.cos t / t ^ 4))
    have hc := abs_add_le (-288 * (Real.cos t / t ^ 2)) (-147 * (Real.sin t / t ^ 3))
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 288),
      abs_of_pos (by norm_num : (0 : ℝ) < 147),
      abs_of_pos (by norm_num : (0 : ℝ) < 1305)] at ha hb hc
    linarith
  have hf900 : |f 900| ≤ (288 / (900 : ℝ) ^ 2 + 147 / (900 : ℝ) ^ 3 +
      1305 / (900 : ℝ) ^ 4 + 1305 / (900 : ℝ) ^ 5) / 125 := by
    have h := hf_term 900 le_rfl
    have hcos : |Real.cos 900| / (900 : ℝ) ^ 2 ≤ 1 / (900 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (Real.abs_cos_le_one 900) (by positivity)
    linarith
  have hint_c : IntegrableOn (fun t : ℝ => |Real.cos t| / t ^ 2) (Ioi (900 : ℝ)) := by
    refine (integrableOn_Ioi_inv_pow hT (by omega : 2 ≤ 2)).mono'
      ((Real.continuous_cos.abs.continuousOn.div (continuous_pow 2).continuousOn
        (fun t (ht : t ∈ Ioi (900 : ℝ)) => pow_ne_zero 2 (lt_trans hT ht).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hT ht
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (pow_pos htpos 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (pow_nonneg htpos.le 2)
  have hint_f_bound : ∫ t in Ioi (900 : ℝ), |f t| ≤
      (288 * ((637 / 1000) / 900 + 2 / (900 : ℝ) ^ 2) +
       147 / (2 * (900 : ℝ) ^ 2) +
       1305 / (3 * (900 : ℝ) ^ 3) +
       1305 / (4 * (900 : ℝ) ^ 4)) / 125 := by
    have h2pi : 2 / Real.pi < 637 / 1000 := by
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      rw [div_lt_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 1000)]
      linarith
    have i1 : IntegrableOn (fun t : ℝ => 288 * (|Real.cos t| / t ^ 2)) (Ioi (900 : ℝ)) :=
      hint_c.const_mul 288
    have i2 : IntegrableOn (fun t : ℝ => 147 * (1 / t ^ 3)) (Ioi (900 : ℝ)) :=
      (integrableOn_Ioi_inv_pow hT (by omega : 2 ≤ 3)).const_mul 147
    have i3 : IntegrableOn (fun t : ℝ => 1305 * (1 / t ^ 4)) (Ioi (900 : ℝ)) :=
      (integrableOn_Ioi_inv_pow hT (by omega : 2 ≤ 4)).const_mul 1305
    have i4 : IntegrableOn (fun t : ℝ => 1305 * (1 / t ^ 5)) (Ioi (900 : ℝ)) :=
      (integrableOn_Ioi_inv_pow hT (by omega : 2 ≤ 5)).const_mul 1305
    have i12 : IntegrableOn (fun t : ℝ => 288 * (|Real.cos t| / t ^ 2) + 147 * (1 / t ^ 3)) (Ioi (900 : ℝ)) :=
      i1.add i2
    have i123 : IntegrableOn (fun t : ℝ => 288 * (|Real.cos t| / t ^ 2) + 147 * (1 / t ^ 3) +
        1305 * (1 / t ^ 4)) (Ioi (900 : ℝ)) := i12.add i3
    have hdom_int : IntegrableOn (fun t : ℝ =>
        (288 * (|Real.cos t| / t ^ 2) + 147 * (1 / t ^ 3) +
         1305 * (1 / t ^ 4) + 1305 * (1 / t ^ 5)) / 125) (Ioi (900 : ℝ)) :=
      (i123.add i4).div_const 125
    have hmono := setIntegral_mono_ae_restrict hint_f hdom_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hf_term t ht.le)
    have heval : ∫ t in Ioi (900 : ℝ),
        (288 * (|Real.cos t| / t ^ 2) + 147 * (1 / t ^ 3) +
         1305 * (1 / t ^ 4) + 1305 * (1 / t ^ 5)) / 125 =
        (288 * (∫ t in Ioi (900 : ℝ), |Real.cos t| / t ^ 2) +
         147 * (∫ t in Ioi (900 : ℝ), (1 : ℝ) / t ^ 3) +
         1305 * (∫ t in Ioi (900 : ℝ), (1 : ℝ) / t ^ 4) +
         1305 * (∫ t in Ioi (900 : ℝ), (1 : ℝ) / t ^ 5)) / 125 := by
      rw [integral_div, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [heval, integral_Ioi_inv_pow hT (by omega : 2 ≤ 3),
        integral_Ioi_inv_pow hT (by omega : 2 ≤ 4),
        integral_Ioi_inv_pow hT (by omega : 2 ≤ 5)] at hmono
    have hcos_Ioi := integral_Ioi_abs_cos_div_sq_le hT
    have hcos_num : ∫ t in Ioi (900 : ℝ), |Real.cos t| / t ^ 2 ≤
        (637 / 1000) / 900 + 2 / (900 : ℝ) ^ 2 := by
      have : (2 / Real.pi) / 900 ≤ (637 / 1000) / 900 :=
        div_le_div_of_nonneg_right h2pi.le (by norm_num)
      linarith
    norm_num at hmono ⊢
    linarith
  have hnorm_int : ‖∫ t in Ioi (900 : ℝ), f t • m' t‖ ≤ DConst * ∫ t in Ioi (900 : ℝ), |f t| := by
    calc ‖∫ t in Ioi (900 : ℝ), f t • m' t‖
        ≤ ∫ t in Ioi (900 : ℝ), ‖f t • m' t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (900 : ℝ), DConst * |f t| := by
          refine setIntegral_mono_ae_restrict hint_fm'.norm (hint_f.const_mul DConst) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_smul, Real.norm_eq_abs]
          calc |f t| * ‖m' t‖ ≤ |f t| * DConst :=
                mul_le_mul_of_nonneg_left (hm'_norm t ht.le) (abs_nonneg _)
            _ = DConst * |f t| := mul_comm _ _
      _ = DConst * ∫ t in Ioi (900 : ℝ), |f t| := integral_const_mul DConst _
  calc ‖f 900 • m 900 + ∫ t in Ioi (900 : ℝ), f t • m' t‖
      ≤ ‖f 900 • m 900‖ + ‖∫ t in Ioi (900 : ℝ), f t • m' t‖ := norm_add_le _ _
    _ ≤ |f 900| + DConst * ∫ t in Ioi (900 : ℝ), |f t| := by
        have h1 : ‖f 900 • m 900‖ ≤ |f 900| := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |f 900| * ‖m 900‖ ≤ |f 900| * 1 :=
                mul_le_mul_of_nonneg_left (hm_norm 900 le_rfl) (abs_nonneg _)
            _ = |f 900| := mul_one _
        linarith
    _ ≤ (288 / (900 : ℝ) ^ 2 + 147 / (900 : ℝ) ^ 3 +
          1305 / (900 : ℝ) ^ 4 + 1305 / (900 : ℝ) ^ 5) / 125 +
        DConst * ((288 * ((637 / 1000) / 900 + 2 / (900 : ℝ) ^ 2) +
          147 / (2 * (900 : ℝ) ^ 2) + 1305 / (3 * (900 : ℝ) ^ 3) +
          1305 / (4 * (900 : ℝ) ^ 4)) / 125) := by
        have := mul_le_mul_of_nonneg_left hint_f_bound DConst_pos.le
        linarith
    _ ≤ 1102 / 10 ^ 6 := by
        unfold DConst
        norm_num

/-- Fubini swap for interval integrals of a continuous function of two variables. -/
lemma intervalIntegral_swap_continuous {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  have hle : ∀ a₁ b₁ c₁ d₁, a₁ ≤ b₁ → c₁ ≤ d₁ →
      ∫ x in a₁..b₁, ∫ y in c₁..d₁, F x y = ∫ y in c₁..d₁, ∫ x in a₁..b₁, F x y := by
    intro a₁ b₁ c₁ d₁ hab hcd
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    have hint : Integrable (Function.uncurry F)
        ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc c₁ d₁))) := by
      rw [Measure.prod_restrict]
      exact IntegrableOn.mono_set
        (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact hle a b c d hab hcd
  · simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]
    rw [hle a b d c hab hdc]
  · rw [intervalIntegral.integral_symm b a]
    simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    rw [hle b a c d hba hcd]
  · rw [intervalIntegral.integral_symm b a]
    simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg,
      intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    rw [hle b a d c hba hdc]

/-- Explicit first derivative k'(t) via integral representation. -/
noncomputable def kDeriv (t : ℝ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, P z * (Real.cos (t * z) - t * z * Real.sin (t * z))

/-- Explicit second derivative k''(t) via integral representation. -/
noncomputable def kDeriv2 (t : ℝ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, P z * (-2 * z * Real.sin (t * z) - t * z ^ 2 * Real.cos (t * z))

@[fun_prop]
theorem continuous_kDeriv : Continuous kDeriv := by
  unfold kDeriv
  have h : Continuous (fun p : ℝ × ℝ =>
      P p.2 * (Real.cos (p.1 * p.2) - p.1 * p.2 * Real.sin (p.1 * p.2))) := by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h (-1) 1

@[fun_prop]
theorem continuous_kDeriv2 : Continuous kDeriv2 := by
  unfold kDeriv2
  have h : Continuous (fun p : ℝ × ℝ =>
      P p.2 * (-2 * p.2 * Real.sin (p.1 * p.2) - p.1 * p.2 ^ 2 * Real.cos (p.1 * p.2))) := by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h (-1) 1

/-- k'(t) is the derivative of k(t) everywhere on ℝ (proved by Fubini + 1D FTC). -/
theorem hasDerivAt_k (t : ℝ) : HasDerivAt k (kDeriv t) t := by
  have hEq : ∀ x : ℝ, ∫ s in (0 : ℝ)..x, kDeriv s = k x := by
    intro x
    unfold kDeriv k
    have hcont : Continuous (Function.uncurry fun s z : ℝ =>
        P z * (Real.cos (s * z) - s * z * Real.sin (s * z))) := by
      change Continuous (fun p : ℝ × ℝ => P p.2 * (Real.cos (p.1 * p.2) - p.1 * p.2 * Real.sin (p.1 * p.2)))
      fun_prop
    rw [intervalIntegral_swap_continuous hcont 0 x (-1) 1]
    have hinner : ∀ z : ℝ,
        ∫ s in (0 : ℝ)..x, P z * (Real.cos (s * z) - s * z * Real.sin (s * z)) =
          P z * (x * Real.cos (x * z)) := by
      intro z
      have hd : ∀ s ∈ uIcc (0 : ℝ) x,
          HasDerivAt (fun s => P z * (s * Real.cos (s * z)))
            (P z * (Real.cos (s * z) - s * z * Real.sin (s * z))) s := by
        intro s _
        have hcos : HasDerivAt (fun s => Real.cos (s * z)) (-Real.sin (s * z) * z) s :=
          ((Real.hasDerivAt_cos (s * z)).comp s ((hasDerivAt_id s).mul_const z)).congr_fn_deriv
            (fun _ => rfl) (by ring)
        exact (((hasDerivAt_id s).mul hcos).const_mul (P z)).congr_fn_deriv (fun _ => rfl) (by simp only [id_eq]; ring)
      have hc : Continuous (fun s => P z * (Real.cos (s * z) - s * z * Real.sin (s * z))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)]
      simp
    simp_rw [hinner]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext z; ring
  have h := intervalIntegral.integral_hasDerivAt_right
    (continuous_kDeriv.intervalIntegrable 0 t)
    (continuous_kDeriv.stronglyMeasurableAtFilter _ _)
    continuous_kDeriv.continuousAt
  have hfun : (fun x => ∫ s in (0 : ℝ)..x, kDeriv s) = k := funext hEq
  rwa [hfun] at h

/-- k''(t) is the derivative of k'(t) everywhere on ℝ (proved by Fubini + 1D FTC). -/
theorem hasDerivAt_kDeriv (t : ℝ) : HasDerivAt kDeriv (kDeriv2 t) t := by
  have hEq : ∀ x : ℝ, ∫ s in (0 : ℝ)..x, kDeriv2 s = kDeriv x - kDeriv 0 := by
    intro x
    unfold kDeriv2 kDeriv
    have hcont : Continuous (Function.uncurry fun s z : ℝ =>
        P z * (-2 * z * Real.sin (s * z) - s * z ^ 2 * Real.cos (s * z))) := by
      change Continuous (fun p : ℝ × ℝ =>
        P p.2 * (-2 * p.2 * Real.sin (p.1 * p.2) - p.1 * p.2 ^ 2 * Real.cos (p.1 * p.2)))
      fun_prop
    rw [intervalIntegral_swap_continuous hcont 0 x (-1) 1]
    have hinner : ∀ z : ℝ,
        ∫ s in (0 : ℝ)..x, P z * (-2 * z * Real.sin (s * z) - s * z ^ 2 * Real.cos (s * z)) =
          P z * (Real.cos (x * z) - x * z * Real.sin (x * z)) -
          P z * (Real.cos (0 * z) - 0 * z * Real.sin (0 * z)) := by
      intro z
      have hd : ∀ s ∈ uIcc (0 : ℝ) x,
          HasDerivAt (fun s => P z * (Real.cos (s * z) - s * z * Real.sin (s * z)))
            (P z * (-2 * z * Real.sin (s * z) - s * z ^ 2 * Real.cos (s * z))) s := by
        intro s _
        have hcos : HasDerivAt (fun s => Real.cos (s * z)) (-Real.sin (s * z) * z) s :=
          ((Real.hasDerivAt_cos (s * z)).comp s ((hasDerivAt_id s).mul_const z)).congr_fn_deriv
            (fun _ => rfl) (by ring)
        have hsin : HasDerivAt (fun s => Real.sin (s * z)) (Real.cos (s * z) * z) s :=
          ((Real.hasDerivAt_sin (s * z)).comp s ((hasDerivAt_id s).mul_const z)).congr_fn_deriv
            (fun _ => rfl) (by ring)
        have hsz : HasDerivAt (fun s => s * z) z s :=
          ((hasDerivAt_id s).mul_const z).congr_fn_deriv (fun _ => rfl) (by ring)
        exact ((hcos.sub (hsz.mul hsin)).const_mul (P z)).congr_fn_deriv (fun _ => rfl) (by ring)
      have hc : Continuous (fun s => P z * (-2 * z * Real.sin (s * z) - s * z ^ 2 * Real.cos (s * z))) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)]
    simp_rw [hinner]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  have h := (intervalIntegral.integral_hasDerivAt_right
    (continuous_kDeriv2.intervalIntegrable 0 t)
    (continuous_kDeriv2.stronglyMeasurableAtFilter _ _)
    continuous_kDeriv2.continuousAt).add_const (kDeriv 0)
  have hfun : (fun x => (∫ s in (0 : ℝ)..x, kDeriv2 s) + kDeriv 0) = kDeriv := by
    ext x; rw [hEq x]; ring
  rwa [hfun] at h

/-- Second derivative of sin(t) / t^n for t ≠ 0. -/
private lemma hasDerivAt_sin_div_pow_two {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    HasDerivAt (fun s => Real.cos s / s ^ n - (n : ℝ) * Real.sin s / s ^ (n + 1))
      (-Real.sin t / t ^ n - 2 * (n : ℝ) * Real.cos t / t ^ (n + 1) +
        (n : ℝ) * ((n : ℝ) + 1) * Real.sin t / t ^ (n + 2)) t ∧
    HasDerivAt (fun s => Real.sin s / s ^ n)
      (Real.cos t / t ^ n - (n : ℝ) * Real.sin t / t ^ (n + 1)) t := by
  have h1 : HasDerivAt (fun s => Real.sin s / s ^ n)
      (Real.cos t / t ^ n - (n : ℝ) * Real.sin t / t ^ (n + 1)) t := by
    have h := (Real.hasDerivAt_sin t).div (hasDerivAt_pow n t) (pow_ne_zero n ht)
    refine h.congr_fn_deriv (fun _ => rfl) ?_
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp [ht, pow_ne_zero m ht]
  have h2 : HasDerivAt (fun s => Real.cos s / s ^ n)
      (-Real.sin t / t ^ n - (n : ℝ) * Real.cos t / t ^ (n + 1)) t := by
    have h := (Real.hasDerivAt_cos t).div (hasDerivAt_pow n t) (pow_ne_zero n ht)
    refine h.congr_fn_deriv (fun _ => rfl) ?_
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp [ht, pow_ne_zero m ht]
  have h3 : HasDerivAt (fun s => (n : ℝ) * Real.sin s / s ^ (n + 1))
      ((n : ℝ) * (Real.cos t / t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * Real.sin t / t ^ (n + 2))) t := by
    have hs := ((Real.hasDerivAt_sin t).div (hasDerivAt_pow (n + 1) t) (pow_ne_zero (n + 1) ht)).const_mul (n : ℝ)
    refine hs.congr_fn_deriv (fun s => by simp [Pi.div_apply]; ring) ?_
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [ht, pow_ne_zero n ht]
  refine ⟨(h2.sub h3).congr_fn_deriv (fun _ => rfl) (by push_cast; ring), h1⟩

/-- Second derivative of cos(t) / t^n for t ≠ 0. -/
private lemma hasDerivAt_cos_div_pow_two {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    HasDerivAt (fun s => -Real.sin s / s ^ n - (n : ℝ) * Real.cos s / s ^ (n + 1))
      (-Real.cos t / t ^ n + 2 * (n : ℝ) * Real.sin t / t ^ (n + 1) +
        (n : ℝ) * ((n : ℝ) + 1) * Real.cos t / t ^ (n + 2)) t ∧
    HasDerivAt (fun s => Real.cos s / s ^ n)
      (-Real.sin t / t ^ n - (n : ℝ) * Real.cos t / t ^ (n + 1)) t := by
  have h1 : HasDerivAt (fun s => Real.cos s / s ^ n)
      (-Real.sin t / t ^ n - (n : ℝ) * Real.cos t / t ^ (n + 1)) t := by
    have h := (Real.hasDerivAt_cos t).div (hasDerivAt_pow n t) (pow_ne_zero n ht)
    refine h.congr_fn_deriv (fun _ => rfl) ?_
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp [ht, pow_ne_zero m ht]
  have h2 : HasDerivAt (fun s => -Real.sin s / s ^ n)
      (-Real.cos t / t ^ n + (n : ℝ) * Real.sin t / t ^ (n + 1)) t := by
    have h := ((Real.hasDerivAt_sin t).neg).div (hasDerivAt_pow n t) (pow_ne_zero n ht)
    refine h.congr_fn_deriv (fun _ => rfl) ?_
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one, Pi.neg_apply]
      field_simp [ht, pow_ne_zero m ht]
      ring
  have h3 : HasDerivAt (fun s => (n : ℝ) * Real.cos s / s ^ (n + 1))
      ((n : ℝ) * (-Real.sin t / t ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * Real.cos t / t ^ (n + 2))) t := by
    have hs := ((Real.hasDerivAt_cos t).div (hasDerivAt_pow (n + 1) t) (pow_ne_zero (n + 1) ht)).const_mul (n : ℝ)
    refine hs.congr_fn_deriv (fun s => by simp [Pi.div_apply]; ring) ?_
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [ht, pow_ne_zero n ht]
  refine ⟨(h2.sub h3).congr_fn_deriv (fun _ => rfl) (by push_cast; ring), h1⟩

/-- Global L¹ bound on k'' : ∫_0^∞ |k''(t)| dt ≤ 10 (Section 3 V_2 < 10). -/
theorem integral_abs_kDeriv2_le :
    IntegrableOn (fun t => |kDeriv2 t|) (Ioi (0 : ℝ)) ∧
    ∫ t in Ioi (0 : ℝ), |kDeriv2 t| ≤ 10 := by
  let sD2 : ℕ → ℝ → ℝ := fun n t =>
    -Real.sin t / t ^ n - 2 * (n : ℝ) * Real.cos t / t ^ (n + 1) +
      (n : ℝ) * ((n : ℝ) + 1) * Real.sin t / t ^ (n + 2)
  let cD2 : ℕ → ℝ → ℝ := fun n t =>
    -Real.cos t / t ^ n + 2 * (n : ℝ) * Real.sin t / t ^ (n + 1) +
      (n : ℝ) * ((n : ℝ) + 1) * Real.cos t / t ^ (n + 2)
  have hkD2_eq : ∀ t : ℝ, t ≠ 0 →
      kDeriv2 t = (-288 * sD2 2 t - 429 * cD2 3 t - 1746 * sD2 4 t -
        6525 * cD2 5 t + 6525 * sD2 6 t) / 125 := by
    intro t ht
    let sD1 : ℕ → ℝ → ℝ := fun n s => Real.cos s / s ^ n - (n : ℝ) * Real.sin s / s ^ (n + 1)
    let cD1 : ℕ → ℝ → ℝ := fun n s => -Real.sin s / s ^ n - (n : ℝ) * Real.cos s / s ^ (n + 1)
    let g1 : ℝ → ℝ := fun s =>
      (-288 * sD1 2 s - 429 * cD1 3 s - 1746 * sD1 4 s - 6525 * cD1 5 s + 6525 * sD1 6 s) / 125
    have hg1_eq : kDeriv =ᶠ[𝓝 t] g1 := by
      filter_upwards [eventually_ne_nhds ht] with s hs
      have hk_loc : k =ᶠ[𝓝 s] kExplicit := by
        filter_upwards [eventually_ne_nhds hs] with u hu
        exact k_eq_explicit hu
      have hd_exp : HasDerivAt kExplicit (g1 s) s := by
        have h2 := ((hasDerivAt_sin_div_pow_two hs 2).2).const_mul (-288 : ℝ)
        have h3 := ((hasDerivAt_cos_div_pow_two hs 3).2).const_mul (429 : ℝ)
        have h4 := ((hasDerivAt_sin_div_pow_two hs 4).2).const_mul (1746 : ℝ)
        have h5 := ((hasDerivAt_cos_div_pow_two hs 5).2).const_mul (6525 : ℝ)
        have h6 := ((hasDerivAt_sin_div_pow_two hs 6).2).const_mul (6525 : ℝ)
        have htot := ((((h2.sub h3).sub h4).sub h5).add h6).div_const 125
        exact htot.congr_fn_deriv (fun u => by simp only [kExplicit, Pi.sub_apply, Pi.add_apply]; ring)
          (by simp only [g1, sD1, cD1])
      exact (hasDerivAt_k s).unique (hd_exp.congr_of_eventuallyEq hk_loc)
    have hd_g1 : HasDerivAt g1
        ((-288 * sD2 2 t - 429 * cD2 3 t - 1746 * sD2 4 t - 6525 * cD2 5 t + 6525 * sD2 6 t) / 125) t := by
      have h2 := ((hasDerivAt_sin_div_pow_two ht 2).1).const_mul (-288 : ℝ)
      have h3 := ((hasDerivAt_cos_div_pow_two ht 3).1).const_mul (429 : ℝ)
      have h4 := ((hasDerivAt_sin_div_pow_two ht 4).1).const_mul (1746 : ℝ)
      have h5 := ((hasDerivAt_cos_div_pow_two ht 5).1).const_mul (6525 : ℝ)
      have h6 := ((hasDerivAt_sin_div_pow_two ht 6).1).const_mul (6525 : ℝ)
      exact (((((h2.sub h3).sub h4).sub h5).add h6).div_const 125).congr_fn_deriv
        (fun _ => by simp only [g1, sD1, cD1, Pi.sub_apply, Pi.add_apply]) rfl
    exact (hasDerivAt_kDeriv t).unique (hd_g1.congr_of_eventuallyEq hg1_eq)
  have hsD2_le : ∀ n t, 0 < t →
      |sD2 n t| ≤ 1 / t ^ n + 2 * (n : ℝ) * (1 / t ^ (n + 1)) +
        (n : ℝ) * ((n : ℝ) + 1) * (1 / t ^ (n + 2)) := by
    intro n t ht
    unfold sD2
    have h1 := abs_add_le (-Real.sin t / t ^ n - 2 * (n : ℝ) * Real.cos t / t ^ (n + 1))
      ((n : ℝ) * ((n : ℝ) + 1) * Real.sin t / t ^ (n + 2))
    have h2 := abs_sub (-Real.sin t / t ^ n) (2 * (n : ℝ) * Real.cos t / t ^ (n + 1))
    have ha : |-Real.sin t / t ^ n| ≤ 1 / t ^ n := by
      rw [abs_div, abs_neg, abs_of_pos (pow_pos ht n)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (pow_nonneg ht.le n)
    have hb : |2 * (n : ℝ) * Real.cos t / t ^ (n + 1)| ≤ 2 * (n : ℝ) * (1 / t ^ (n + 1)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
          abs_of_pos (pow_pos ht (n + 1)), mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one t)) (pow_nonneg ht.le _)
    have hc : |(n : ℝ) * ((n : ℝ) + 1) * Real.sin t / t ^ (n + 2)| ≤
        (n : ℝ) * ((n : ℝ) + 1) * (1 / t ^ (n + 2)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1)),
          abs_of_pos (pow_pos ht (n + 2)), mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one t)) (pow_nonneg ht.le _)
    linarith
  have hcD2_le : ∀ n t, 0 < t →
      |cD2 n t| ≤ 1 / t ^ n + 2 * (n : ℝ) * (1 / t ^ (n + 1)) +
        (n : ℝ) * ((n : ℝ) + 1) * (1 / t ^ (n + 2)) := by
    intro n t ht
    unfold cD2
    have h1 := abs_add_le (-Real.cos t / t ^ n + 2 * (n : ℝ) * Real.sin t / t ^ (n + 1))
      ((n : ℝ) * ((n : ℝ) + 1) * Real.cos t / t ^ (n + 2))
    have h2 := abs_add_le (-Real.cos t / t ^ n) (2 * (n : ℝ) * Real.sin t / t ^ (n + 1))
    have ha : |-Real.cos t / t ^ n| ≤ 1 / t ^ n := by
      rw [abs_div, abs_neg, abs_of_pos (pow_pos ht n)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (pow_nonneg ht.le n)
    have hb : |2 * (n : ℝ) * Real.sin t / t ^ (n + 1)| ≤ 2 * (n : ℝ) * (1 / t ^ (n + 1)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
          abs_of_pos (pow_pos ht (n + 1)), mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one t)) (pow_nonneg ht.le _)
    have hc : |(n : ℝ) * ((n : ℝ) + 1) * Real.cos t / t ^ (n + 2)| ≤
        (n : ℝ) * ((n : ℝ) + 1) * (1 / t ^ (n + 2)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1)),
          abs_of_pos (pow_pos ht (n + 2)), mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one t)) (pow_nonneg ht.le _)
    linarith
  let M : ℝ → ℝ := fun t =>
    (288 * (1 / t ^ 2) + 1581 * (1 / t ^ 3) + 6048 * (1 / t ^ 4) +
     25641 * (1 / t ^ 5) + 106695 * (1 / t ^ 6) + 274050 * (1 / t ^ 7) +
     274050 * (1 / t ^ 8)) / 125
  have hM_ge : ∀ t > (5 : ℝ), |kDeriv2 t| ≤ M t := by
    intro t ht
    have htpos : 0 < t := by linarith
    rw [hkD2_eq t htpos.ne', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 125)]
    have ha := abs_add_le (-288 * sD2 2 t - 429 * cD2 3 t - 1746 * sD2 4 t - 6525 * cD2 5 t)
      (6525 * sD2 6 t)
    have hb := abs_sub (-288 * sD2 2 t - 429 * cD2 3 t - 1746 * sD2 4 t) (6525 * cD2 5 t)
    have hc := abs_sub (-288 * sD2 2 t - 429 * cD2 3 t) (1746 * sD2 4 t)
    have hd := abs_sub (-288 * sD2 2 t) (429 * cD2 3 t)
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 288),
      abs_of_pos (by norm_num : (0 : ℝ) < 429), abs_of_pos (by norm_num : (0 : ℝ) < 1746),
      abs_of_pos (by norm_num : (0 : ℝ) < 6525)] at ha hb hc hd
    have h2 := hsD2_le 2 t htpos
    have h3 := hcD2_le 3 t htpos
    have h4 := hsD2_le 4 t htpos
    have h5 := hcD2_le 5 t htpos
    have h6 := hsD2_le 6 t htpos
    norm_num at h2 h3 h4 h5 h6
    unfold M
    simp only [one_div]
    linarith
  have h5 : (0 : ℝ) < 5 := by norm_num
  have i2 : IntegrableOn (fun t : ℝ => 288 * (1 / t ^ 2)) (Ioi (5 : ℝ)) :=
    (integrableOn_Ioi_inv_pow h5 (by omega : 2 ≤ 2)).const_mul 288
  have i3 : IntegrableOn (fun t : ℝ => 1581 * (1 / t ^ 3)) (Ioi (5 : ℝ)) :=
    (integrableOn_Ioi_inv_pow h5 (by omega : 2 ≤ 3)).const_mul 1581
  have i4 : IntegrableOn (fun t : ℝ => 6048 * (1 / t ^ 4)) (Ioi (5 : ℝ)) :=
    (integrableOn_Ioi_inv_pow h5 (by omega : 2 ≤ 4)).const_mul 6048
  have i5 : IntegrableOn (fun t : ℝ => 25641 * (1 / t ^ 5)) (Ioi (5 : ℝ)) :=
    (integrableOn_Ioi_inv_pow h5 (by omega : 2 ≤ 5)).const_mul 25641
  have i6 : IntegrableOn (fun t : ℝ => 106695 * (1 / t ^ 6)) (Ioi (5 : ℝ)) :=
    (integrableOn_Ioi_inv_pow h5 (by omega : 2 ≤ 6)).const_mul 106695
  have i7 : IntegrableOn (fun t : ℝ => 274050 * (1 / t ^ 7)) (Ioi (5 : ℝ)) :=
    (integrableOn_Ioi_inv_pow h5 (by omega : 2 ≤ 7)).const_mul 274050
  have i8 : IntegrableOn (fun t : ℝ => 274050 * (1 / t ^ 8)) (Ioi (5 : ℝ)) :=
    (integrableOn_Ioi_inv_pow h5 (by omega : 2 ≤ 8)).const_mul 274050
  have s23 : IntegrableOn (fun t : ℝ => 288 * (1 / t ^ 2) + 1581 * (1 / t ^ 3)) (Ioi (5 : ℝ)) :=
    i2.add i3
  have s24 : IntegrableOn (fun t : ℝ => 288 * (1 / t ^ 2) + 1581 * (1 / t ^ 3) +
      6048 * (1 / t ^ 4)) (Ioi (5 : ℝ)) := s23.add i4
  have s25 : IntegrableOn (fun t : ℝ => 288 * (1 / t ^ 2) + 1581 * (1 / t ^ 3) +
      6048 * (1 / t ^ 4) + 25641 * (1 / t ^ 5)) (Ioi (5 : ℝ)) := s24.add i5
  have s26 : IntegrableOn (fun t : ℝ => 288 * (1 / t ^ 2) + 1581 * (1 / t ^ 3) +
      6048 * (1 / t ^ 4) + 25641 * (1 / t ^ 5) + 106695 * (1 / t ^ 6)) (Ioi (5 : ℝ)) := s25.add i6
  have s27 : IntegrableOn (fun t : ℝ => 288 * (1 / t ^ 2) + 1581 * (1 / t ^ 3) +
      6048 * (1 / t ^ 4) + 25641 * (1 / t ^ 5) + 106695 * (1 / t ^ 6) +
      274050 * (1 / t ^ 7)) (Ioi (5 : ℝ)) := s26.add i7
  have hint_M : IntegrableOn M (Ioi (5 : ℝ)) := (s27.add i8).div_const 125
  have hint_tail : IntegrableOn (fun t => |kDeriv2 t|) (Ioi (5 : ℝ)) := by
    refine hint_M.mono' continuous_kDeriv2.abs.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_abs]
    exact hM_ge t ht
  have hint_head : IntegrableOn (fun t => |kDeriv2 t|) (Ioc (0 : ℝ) 5) :=
    IntegrableOn.mono_set continuous_kDeriv2.abs.continuousOn.integrableOn_Icc Ioc_subset_Icc_self
  have hsplit : Ioi (0 : ℝ) = Ioc 0 5 ∪ Ioi 5 := (Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 5)).symm
  have hint_all : IntegrableOn (fun t => |kDeriv2 t|) (Ioi (0 : ℝ)) := by
    rw [hsplit]; exact hint_head.union hint_tail
  refine ⟨hint_all, ?_⟩
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_head hint_tail]
  have hhead_bound : ∫ t in Ioc (0 : ℝ) 5, |kDeriv2 t| ≤ (45 / 2) * (817 / 4375) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5)]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 5, |kDeriv2 t| ≤ (t + 2) * (817 / 4375) := by
      intro t ht
      unfold kDeriv2
      calc |∫ z in (-1 : ℝ)..1, P z * (-2 * z * Real.sin (t * z) - t * z ^ 2 * Real.cos (t * z))|
          ≤ ∫ z in (-1 : ℝ)..1, |P z * (-2 * z * Real.sin (t * z) - t * z ^ 2 * Real.cos (t * z))| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ z in (-1 : ℝ)..1, (t + 2) * P z := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
              (Continuous.intervalIntegrable (by fun_prop) (-1) 1) fun z hz => ?_
            rw [abs_mul, abs_of_nonneg (P_nonneg hz)]
            have hz1 : |z| ≤ 1 := abs_le.mpr hz
            have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
            have htri : |-2 * z * Real.sin (t * z) - t * z ^ 2 * Real.cos (t * z)| ≤ t + 2 := by
              have hsub := abs_sub (-2 * z * Real.sin (t * z)) (t * z ^ 2 * Real.cos (t * z))
              have hA : |-2 * z * Real.sin (t * z)| ≤ 2 := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                have := mul_le_mul hz1 (Real.abs_sin_le_one (t * z)) (abs_nonneg _) zero_le_one
                linarith
              have hB : |t * z ^ 2 * Real.cos (t * z)| ≤ t := by
                rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sq_nonneg z)]
                have := mul_le_mul hz2 (Real.abs_cos_le_one (t * z)) (abs_nonneg _) zero_le_one
                have := mul_le_mul_of_nonneg_left this ht.1
                linarith
              linarith
            have := mul_le_mul_of_nonneg_left htri (P_nonneg hz)
            linarith
        _ = (t + 2) * (817 / 4375) := by
            rw [intervalIntegral.integral_const_mul, integral_P]
    calc ∫ t in (0 : ℝ)..5, |kDeriv2 t|
        ≤ ∫ t in (0 : ℝ)..5, (t + 2) * (817 / 4375) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (continuous_kDeriv2.abs.intervalIntegrable 0 5)
            (Continuous.intervalIntegrable (by fun_prop) 0 5) hpt
      _ = (45 / 2) * (817 / 4375) := by
          have hd : ∀ t ∈ uIcc (0 : ℝ) 5,
              HasDerivAt (fun t : ℝ => (t ^ 2 / 2 + 2 * t) * (817 / 4375))
                ((t + 2) * (817 / 4375)) t := by
            intro t _
            have h := (((hasDerivAt_pow 2 t).div_const 2).add
              ((hasDerivAt_id t).const_mul 2)).mul_const (817 / 4375 : ℝ)
            exact h.congr_fn_deriv (fun _ => by simp) (by norm_num)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable (by fun_prop) 0 5)]
          norm_num
  have htail_bound : ∫ t in Ioi (5 : ℝ), |kDeriv2 t| ≤ ∫ t in Ioi (5 : ℝ), M t :=
    setIntegral_mono_ae_restrict hint_tail hint_M
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hM_ge t ht)
  have hM_eval : ∫ t in Ioi (5 : ℝ), M t =
      (288 * (1 / (1 * (5 : ℝ) ^ 1)) + 1581 * (1 / (2 * (5 : ℝ) ^ 2)) +
       6048 * (1 / (3 * (5 : ℝ) ^ 3)) + 25641 * (1 / (4 * (5 : ℝ) ^ 4)) +
       106695 * (1 / (5 * (5 : ℝ) ^ 5)) + 274050 * (1 / (6 * (5 : ℝ) ^ 6)) +
       274050 * (1 / (7 * (5 : ℝ) ^ 7))) / 125 := by
    unfold M
    rw [integral_div, integral_add s27 i8, integral_add s26 i7, integral_add s25 i6,
        integral_add s24 i5, integral_add s23 i4, integral_add i2 i3,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_Ioi_inv_pow h5 (by omega : 2 ≤ 2),
        integral_Ioi_inv_pow h5 (by omega : 2 ≤ 3),
        integral_Ioi_inv_pow h5 (by omega : 2 ≤ 4),
        integral_Ioi_inv_pow h5 (by omega : 2 ≤ 5),
        integral_Ioi_inv_pow h5 (by omega : 2 ≤ 6),
        integral_Ioi_inv_pow h5 (by omega : 2 ≤ 7),
        integral_Ioi_inv_pow h5 (by omega : 2 ≤ 8)]
    norm_num
  rw [hM_eval] at htail_bound
  norm_num at hhead_bound htail_bound ⊢
  linarith

/-- Cell total-variation bound: ∫_a^c |k'| ≤ |k c - k a| + (c - a) ∫_a^c |k''|. -/
theorem cell_variation_bound {a c : ℝ} (hac : a ≤ c) :
    ∫ t in a..c, |kDeriv t| ≤ |k c - k a| + (c - a) * ∫ u in a..c, |kDeriv2 u| := by
  rcases eq_or_lt_of_le hac with rfl | hlt
  · simp
  have hbpos : 0 < c - a := sub_pos.mpr hlt
  let μ : ℝ := (k c - k a) / (c - a)
  have hmean : ∫ s in a..c, kDeriv s = k c - k a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_k s)
      (continuous_kDeriv.intervalIntegrable a c)
  have hpt : ∀ t ∈ Icc a c, |kDeriv t| ≤ |μ| + ∫ u in a..c, |kDeriv2 u| := by
    intro t ht
    have hdiff : kDeriv t - μ = (c - a)⁻¹ * ∫ s in a..c, (kDeriv t - kDeriv s) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a c)
        (continuous_kDeriv.intervalIntegrable a c), intervalIntegral.integral_const,
        smul_eq_mul, hmean]
      unfold μ
      field_simp [hbpos.ne']
    have hdev : |kDeriv t - μ| ≤ ∫ u in a..c, |kDeriv2 u| := by
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hbpos)]
      have h1 : |∫ s in a..c, (kDeriv t - kDeriv s)| ≤
          ∫ s in a..c, |kDeriv t - kDeriv s| :=
        intervalIntegral.abs_integral_le_integral_abs hac
      have h2 : ∫ s in a..c, |kDeriv t - kDeriv s| ≤
          ∫ _ in a..c, (∫ u in a..c, |kDeriv2 u|) := by
        refine intervalIntegral.integral_mono_on hac
          (Continuous.intervalIntegrable (by fun_prop) a c)
          (continuous_const.intervalIntegrable a c) fun s hs => ?_
        have hftc : kDeriv t - kDeriv s = ∫ u in s..t, kDeriv2 u := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_kDeriv u)
            (continuous_kDeriv2.intervalIntegrable s t)]
        rw [hftc]
        rcases le_total s t with hst | hts
        · calc |∫ u in s..t, kDeriv2 u|
              ≤ ∫ u in s..t, |kDeriv2 u| := intervalIntegral.abs_integral_le_integral_abs hst
            _ ≤ ∫ u in a..c, |kDeriv2 u| := by
                have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (continuous_kDeriv2.abs.intervalIntegrable a s)
                  (continuous_kDeriv2.abs.intervalIntegrable s t)
                have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (continuous_kDeriv2.abs.intervalIntegrable a t)
                  (continuous_kDeriv2.abs.intervalIntegrable t c)
                have nn1 : 0 ≤ ∫ u in a..s, |kDeriv2 u| :=
                  intervalIntegral.integral_nonneg hs.1 fun u _ => abs_nonneg _
                have nn2 : 0 ≤ ∫ u in t..c, |kDeriv2 u| :=
                  intervalIntegral.integral_nonneg ht.2 fun u _ => abs_nonneg _
                linarith
        · rw [intervalIntegral.integral_symm t s, abs_neg]
          calc |∫ u in t..s, kDeriv2 u|
              ≤ ∫ u in t..s, |kDeriv2 u| := intervalIntegral.abs_integral_le_integral_abs hts
            _ ≤ ∫ u in a..c, |kDeriv2 u| := by
                have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (continuous_kDeriv2.abs.intervalIntegrable a t)
                  (continuous_kDeriv2.abs.intervalIntegrable t s)
                have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (continuous_kDeriv2.abs.intervalIntegrable a s)
                  (continuous_kDeriv2.abs.intervalIntegrable s c)
                have nn1 : 0 ≤ ∫ u in a..t, |kDeriv2 u| :=
                  intervalIntegral.integral_nonneg ht.1 fun u _ => abs_nonneg _
                have nn2 : 0 ≤ ∫ u in s..c, |kDeriv2 u| :=
                  intervalIntegral.integral_nonneg hs.2 fun u _ => abs_nonneg _
                linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      calc (c - a)⁻¹ * |∫ s in a..c, (kDeriv t - kDeriv s)|
          ≤ (c - a)⁻¹ * ((c - a) * ∫ u in a..c, |kDeriv2 u|) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hbpos.le)
        _ = ∫ u in a..c, |kDeriv2 u| := by field_simp [hbpos.ne']
    have htri := abs_add_le (kDeriv t - μ) μ
    simp only [sub_add_cancel] at htri
    linarith
  calc ∫ t in a..c, |kDeriv t|
      ≤ ∫ _ in a..c, (|μ| + ∫ u in a..c, |kDeriv2 u|) :=
        intervalIntegral.integral_mono_on hac (continuous_kDeriv.abs.intervalIntegrable a c)
          (continuous_const.intervalIntegrable a c) hpt
    _ = (c - a) * (|μ| + ∫ u in a..c, |kDeriv2 u|) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = |k c - k a| + (c - a) * ∫ u in a..c, |kDeriv2 u| := by
        unfold μ
        rw [abs_div, abs_of_pos hbpos]
        field_simp [hbpos.ne']

/-- Section 3 cell covariance bound (7): for any D-Lipschitz m on [a, c] with cell mean m_I,
    ‖∫_a^c k(t) (m(t) - m_I) dt‖ ≤ (D (c - a)^2 / 8) ∫_a^c |k'(u)| du. -/
theorem cell_mean_cov_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a c D : ℝ} (hlt : a < c) (hD : 0 ≤ D) {m : ℝ → E}
    (hm_cont : ContinuousOn m (Icc a c))
    (hm_lip : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, ‖m s - m t‖ ≤ D * |s - t|) :
    ‖∫ t in a..c, k t • (m t - (c - a)⁻¹ • ∫ s in a..c, m s)‖ ≤
      (D * (c - a) ^ 2 / 8) * ∫ u in a..c, |kDeriv u| := by
  have hac : a ≤ c := hlt.le
  have hbpos : 0 < c - a := sub_pos.mpr hlt
  let mI : E := (c - a)⁻¹ • ∫ s in a..c, m s
  have hm_int : IntervalIntegrable m volume a c := hm_cont.intervalIntegrable_of_Icc hac
  have hkm_int : IntervalIntegrable (fun t => k t • m t) volume a c :=
    (continuous_k.continuousOn.smul hm_cont).intervalIntegrable_of_Icc hac
  have hinner_m : ∀ s : ℝ,
      ∫ t in a..c, (k s - k t) • (m s - m t) =
        (c - a) • (k s • m s) - k s • (∫ t in a..c, m t) -
        (∫ t in a..c, k t) • m s + ∫ t in a..c, k t • m t := by
    intro s
    have hexp : ∀ t, (k s - k t) • (m s - m t) =
        (k s • m s - k s • m t) - (k t • m s - k t • m t) := fun t => by
      rw [sub_smul, smul_sub, smul_sub]
    simp_rw [hexp]
    have i1 : IntervalIntegrable (fun _ => k s • m s) volume a c := continuous_const.intervalIntegrable a c
    have i2 : IntervalIntegrable (fun t => k s • m t) volume a c := hm_int.smul (k s)
    have i3 : IntervalIntegrable (fun t => k t • m s) volume a c :=
      Continuous.intervalIntegrable (by fun_prop) a c
    rw [intervalIntegral.integral_sub (i1.sub i2) (i3.sub hkm_int),
        intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_sub i3 hkm_int,
        intervalIntegral.integral_const, intervalIntegral.integral_smul,
        intervalIntegral.integral_smul_const]
    abel
  have hsymm : ∫ s in a..c, ∫ t in a..c, (k s - k t) • (m s - m t) =
      (2 * (c - a)) • ∫ t in a..c, k t • (m t - mI) := by
    simp_rw [hinner_m]
    have j1 : IntervalIntegrable (fun s => (c - a) • (k s • m s)) volume a c := hkm_int.smul (c - a)
    have j2 : IntervalIntegrable (fun s => k s • ∫ t in a..c, m t) volume a c :=
      Continuous.intervalIntegrable (by fun_prop) a c
    have j3 : IntervalIntegrable (fun s => (∫ t in a..c, k t) • m s) volume a c := hm_int.smul _
    have j4 : IntervalIntegrable (fun _ => ∫ t in a..c, k t • m t) volume a c :=
      continuous_const.intervalIntegrable a c
    rw [intervalIntegral.integral_add ((j1.sub j2).sub j3) j4,
        intervalIntegral.integral_sub (j1.sub j2) j3,
        intervalIntegral.integral_sub j1 j2,
        intervalIntegral.integral_smul, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_smul, intervalIntegral.integral_const]
    have hrhs : ∫ t in a..c, k t • (m t - mI) =
        (∫ t in a..c, k t • m t) - (∫ t in a..c, k t) • mI := by
      simp_rw [smul_sub]
      have ikmI : IntervalIntegrable (fun t => k t • mI) volume a c :=
        Continuous.intervalIntegrable (by fun_prop) a c
      rw [intervalIntegral.integral_sub hkm_int ikmI, intervalIntegral.integral_smul_const]
    rw [hrhs, smul_sub, show (2 * (c - a)) • ((∫ t in a..c, k t) • mI) =
        (2 : ℝ) • ((∫ t in a..c, k t) • ∫ s in a..c, m s) by
      simp only [mI, smul_smul]; congr 1; field_simp [hbpos.ne']]
    rw [two_smul, two_mul, add_smul]
    abel
  let G : ℝ → ℝ := fun x => ∫ u in a..x, |kDeriv u|
  have hG_deriv : ∀ x, HasDerivAt G (|kDeriv x|) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (continuous_kDeriv.abs.intervalIntegrable a x)
      (continuous_kDeriv.abs.stronglyMeasurableAtFilter _ _) continuous_kDeriv.abs.continuousAt
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]; exact fun x => (hG_deriv x).continuousAt
  have hlip_k : ∀ s t, a ≤ t → t ≤ s → s ≤ c → |k s - k t| ≤ G s - G t := by
    intro s t hat hts hsc
    have hftc : k s - k t = ∫ u in t..s, kDeriv u := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_k u)
        (continuous_kDeriv.intervalIntegrable t s)]
    have hG_sub : G s - G t = ∫ u in t..s, |kDeriv u| := by
      unfold G
      have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (continuous_kDeriv.abs.intervalIntegrable a t)
        (continuous_kDeriv.abs.intervalIntegrable t s)
      linarith
    rw [hftc, hG_sub]
    exact intervalIntegral.abs_integral_le_integral_abs hts
  have htot_G : ∀ s, (∫ t in a..s, (s - t) * (G s - G t)) + ∫ t in s..c, (t - s) * (G t - G s) =
      ∫ t in a..c, (s - t) * (G s - G t) := by
    intro s
    have heq : ∀ t, (t - s) * (G t - G s) = (s - t) * (G s - G t) := fun t => by ring
    simp_rw [heq]
    exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (Continuous.intervalIntegrable (by fun_prop) a s)
      (Continuous.intervalIntegrable (by fun_prop) s c)
  have hcF : Continuous (fun s => ∫ t in a..c, (s - t) * (G s - G t)) := by
    have h2 : Continuous (fun p : ℝ × ℝ => (p.1 - p.2) * (G p.1 - G p.2)) := by fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 a c
  have hfull_G : ∫ s in a..c, ∫ t in a..c, (s - t) * (G s - G t) =
      2 * ∫ u in a..c, ((u - a) * (c - u) * (c - a) / 2) * |kDeriv u| := by
    have hexp : ∀ s, ∫ t in a..c, (s - t) * (G s - G t) =
        (c - a) * (s * G s) - s * (∫ t in a..c, G t) -
        (∫ t in a..c, t) * G s + ∫ t in a..c, t * G t := by
      intro s
      have h : ∀ t, (s - t) * (G s - G t) = ((s * G s - s * G t) - t * G s) + t * G t := fun t => by ring
      simp_rw [h]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a c)
            (Continuous.intervalIntegrable (by fun_prop) a c),
          intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a c)
            (Continuous.intervalIntegrable (by fun_prop) a c),
          intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a c)
            (Continuous.intervalIntegrable (by fun_prop) a c),
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_mul_const]
    simp_rw [hexp]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a c)
          (Continuous.intervalIntegrable (by fun_prop) a c),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a c)
          (Continuous.intervalIntegrable (by fun_prop) a c),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a c)
          (Continuous.intervalIntegrable (by fun_prop) a c),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hint_t : ∫ t in a..c, t = (c ^ 2 - a ^ 2) / 2 := by
      have hd : ∀ t ∈ uIcc a c, HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := fun t _ =>
        ((hasDerivAt_pow 2 t).div_const 2).congr_fn_deriv (fun _ => rfl) (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) a c)]
      ring
    rw [hint_t]
    have hIBP1 : ∫ t in a..c, G t = c * G c - ∫ u in a..c, u * |kDeriv u| := by
      have hd : ∀ u ∈ uIcc a c, HasDerivAt (fun x => x * G x) (G u + u * |kDeriv u|) u := fun u _ =>
        ((hasDerivAt_id u).mul (hG_deriv u)).congr_fn_deriv (fun _ => rfl) (by simp only [id_eq]; ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) a c)
      rw [intervalIntegral.integral_add (hG_cont.intervalIntegrable a c)
        (Continuous.intervalIntegrable (by fun_prop) a c)] at hftc
      simp only [G, intervalIntegral.integral_same, mul_zero, sub_zero] at hftc
      linarith
    have hIBP2 : ∫ t in a..c, t * G t = (c ^ 2 / 2) * G c - ∫ u in a..c, (u ^ 2 / 2) * |kDeriv u| := by
      have hd : ∀ u ∈ uIcc a c, HasDerivAt (fun x => (x ^ 2 / 2) * G x)
          (u * G u + (u ^ 2 / 2) * |kDeriv u|) u := fun u _ =>
        (((hasDerivAt_pow 2 u).div_const 2).mul (hG_deriv u)).congr_fn_deriv
          (fun _ => rfl) (by norm_num)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) a c)
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a c)
        (Continuous.intervalIntegrable (by fun_prop) a c)] at hftc
      simp only [G, intervalIntegral.integral_same, mul_zero, sub_zero] at hftc
      linarith
    rw [hIBP1, hIBP2]
    have hGc : G c = ∫ u in a..c, |kDeriv u| := rfl
    have hcombine : (c - a) * (c ^ 2 / 2 * G c - ∫ u in a..c, u ^ 2 / 2 * |kDeriv u|) -
        (c ^ 2 - a ^ 2) / 2 * (c * G c - ∫ u in a..c, u * |kDeriv u|) -
        (c ^ 2 - a ^ 2) / 2 * (c * G c - ∫ u in a..c, u * |kDeriv u|) +
        (c - a) * (c ^ 2 / 2 * G c - ∫ u in a..c, u ^ 2 / 2 * |kDeriv u|) =
        ∫ u in a..c, ((c - a) * (u - a) * (c - u)) * |kDeriv u| := by
      have hex : ∀ u, ((c - a) * (u - a) * (c - u)) * |kDeriv u| =
          ((-(c - a) * a * c) * |kDeriv u| + (c ^ 2 - a ^ 2) * (u * |kDeriv u|)) -
          (2 * (c - a)) * (u ^ 2 / 2 * |kDeriv u|) := fun u => by ring
      simp_rw [hex]
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a c)
            (Continuous.intervalIntegrable (by fun_prop) a c),
          intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a c)
            (Continuous.intervalIntegrable (by fun_prop) a c),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, ← hGc]
      ring
    rw [hcombine, ← intervalIntegral.integral_const_mul]
    congr 1; ext u; ring
  have hnorm_double : ‖∫ s in a..c, ∫ t in a..c, (k s - k t) • (m s - m t)‖ ≤
      D * ∫ s in a..c, ∫ t in a..c, (s - t) * (G s - G t) := by
    have h1 : ‖∫ s in a..c, ∫ t in a..c, (k s - k t) • (m s - m t)‖ ≤
        ∫ s in a..c, ‖∫ t in a..c, (k s - k t) • (m s - m t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hac
    have h2 : ∀ s ∈ Icc a c,
        ‖∫ t in a..c, (k s - k t) • (m s - m t)‖ ≤
          D * ∫ t in a..c, (s - t) * (G s - G t) := by
      intro s hs
      rw [← htot_G s]
      have hsplit_t : ∫ t in a..c, (k s - k t) • (m s - m t) =
          (∫ t in a..s, (k s - k t) • (m s - m t)) + ∫ t in s..c, (k s - k t) • (m s - m t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (((continuous_const.sub continuous_k).continuousOn.smul
            (continuousOn_const.sub hm_cont)).mono (Icc_subset_Icc le_rfl hs.2)
            |>.intervalIntegrable_of_Icc hs.1)
          (((continuous_const.sub continuous_k).continuousOn.smul
            (continuousOn_const.sub hm_cont)).mono (Icc_subset_Icc hs.1 le_rfl)
            |>.intervalIntegrable_of_Icc hs.2)).symm
      rw [hsplit_t]
      have hleft : ‖∫ t in a..s, (k s - k t) • (m s - m t)‖ ≤
          D * ∫ t in a..s, (s - t) * (G s - G t) := by
        calc ‖∫ t in a..s, (k s - k t) • (m s - m t)‖
            ≤ ∫ t in a..s, ‖(k s - k t) • (m s - m t)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.1
          _ ≤ ∫ t in a..s, D * ((s - t) * (G s - G t)) := by
              refine intervalIntegral.integral_mono_on hs.1
                ((((continuous_const.sub continuous_k).continuousOn.smul
                  (continuousOn_const.sub hm_cont)).norm).mono (Icc_subset_Icc le_rfl hs.2)
                  |>.intervalIntegrable_of_Icc hs.1)
                (Continuous.intervalIntegrable (by fun_prop) a s) fun t ht => ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hml := hm_lip s hs t ⟨ht.1, ht.2.trans hs.2⟩
              rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hml
              have hkl := hlip_k s t ht.1 ht.2 hs.2
              calc |k s - k t| * ‖m s - m t‖
                  ≤ (G s - G t) * (D * (s - t)) :=
                    mul_le_mul hkl hml (norm_nonneg _) (le_trans (abs_nonneg _) hkl)
                _ = D * ((s - t) * (G s - G t)) := by ring
          _ = D * ∫ t in a..s, (s - t) * (G s - G t) := intervalIntegral.integral_const_mul _ _
      have hright : ‖∫ t in s..c, (k s - k t) • (m s - m t)‖ ≤
          D * ∫ t in s..c, (t - s) * (G t - G s) := by
        calc ‖∫ t in s..c, (k s - k t) • (m s - m t)‖
            ≤ ∫ t in s..c, ‖(k s - k t) • (m s - m t)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.2
          _ ≤ ∫ t in s..c, D * ((t - s) * (G t - G s)) := by
              refine intervalIntegral.integral_mono_on hs.2
                ((((continuous_const.sub continuous_k).continuousOn.smul
                  (continuousOn_const.sub hm_cont)).norm).mono (Icc_subset_Icc hs.1 le_rfl)
                  |>.intervalIntegrable_of_Icc hs.2)
                (Continuous.intervalIntegrable (by fun_prop) s c) fun t ht => ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hml := hm_lip s hs t ⟨hs.1.trans ht.1, ht.2⟩
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hml
              have hkl : |k s - k t| ≤ G t - G s := by
                rw [abs_sub_comm]; exact hlip_k t s hs.1 ht.1 ht.2
              calc |k s - k t| * ‖m s - m t‖
                  ≤ (G t - G s) * (D * (t - s)) :=
                    mul_le_mul hkl hml (norm_nonneg _) (le_trans (abs_nonneg _) hkl)
                _ = D * ((t - s) * (G t - G s)) := by ring
          _ = D * ∫ t in s..c, (t - s) * (G t - G s) := intervalIntegral.integral_const_mul _ _
      calc ‖(∫ t in a..s, (k s - k t) • (m s - m t)) + ∫ t in s..c, (k s - k t) • (m s - m t)‖
          ≤ ‖∫ t in a..s, (k s - k t) • (m s - m t)‖ +
            ‖∫ t in s..c, (k s - k t) • (m s - m t)‖ := norm_add_le _ _
        _ ≤ D * ((∫ t in a..s, (s - t) * (G s - G t)) + ∫ t in s..c, (t - s) * (G t - G s)) := by
            linarith
    have hcont_norm : IntervalIntegrable (fun s => ‖∫ t in a..c, (k s - k t) • (m s - m t)‖) volume a c := by
      have hcont_fn : ContinuousOn (fun s => ∫ t in a..c, (k s - k t) • (m s - m t)) (Icc a c) := by
        simp_rw [hinner_m]
        exact (((continuous_k.continuousOn.smul hm_cont).const_smul (c - a)).sub
          (continuous_k.continuousOn.smul continuousOn_const)).sub
          (hm_cont.const_smul _) |>.add continuousOn_const
      exact hcont_fn.norm.intervalIntegrable_of_Icc hac
    have hcont_DF : IntervalIntegrable (fun s => D * ∫ t in a..c, (s - t) * (G s - G t)) volume a c :=
      Continuous.intervalIntegrable (by fun_prop) a c
    have hmono := intervalIntegral.integral_mono_on hac hcont_norm hcont_DF h2
    rw [intervalIntegral.integral_const_mul] at hmono
    exact h1.trans hmono
  have hamgm : ∫ u in a..c, ((u - a) * (c - u) * (c - a) / 2) * |kDeriv u| ≤
      ((c - a) ^ 3 / 8) * ∫ u in a..c, |kDeriv u| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hac
      (Continuous.intervalIntegrable (by fun_prop) a c)
      (Continuous.intervalIntegrable (by fun_prop) a c) fun u hu => ?_
    have hw : (u - a) * (c - u) ≤ (c - a) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((u - a) - (c - u))]
    have hw2 : (u - a) * (c - u) * (c - a) / 2 ≤ (c - a) ^ 3 / 8 := by
      have := mul_le_mul_of_nonneg_right hw hbpos.le
      nlinarith
    exact mul_le_mul_of_nonneg_right hw2 (abs_nonneg _)
  rw [hsymm, hfull_G, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * (c - a))] at hnorm_double
  have hcomb : 2 * (c - a) * ‖∫ t in a..c, k t • (m t - mI)‖ ≤
      D * (2 * (((c - a) ^ 3 / 8) * ∫ u in a..c, |kDeriv u|)) := by
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hamgm (by norm_num : (0 : ℝ) ≤ 2)) hD
    exact hnorm_double.trans hstep
  have hcancel : 2 * (c - a) * ((D * (c - a) ^ 2 / 8) * ∫ u in a..c, |kDeriv u|) =
      D * (2 * (((c - a) ^ 3 / 8) * ∫ u in a..c, |kDeriv u|)) := by ring
  rw [← hcancel] at hcomb
  exact le_of_mul_le_mul_left hcomb (by positivity : 0 < 2 * (c - a))

end Sp07
