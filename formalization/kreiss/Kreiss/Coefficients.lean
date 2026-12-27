import Kreiss.Loss

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
open scoped ComplexConjugate

def mode (k : ℕ) (g : ℂ → ℂ) (w : ℂ) := w⁻¹^k * g w
def coeff (g : ℂ → ℂ) (k : ℕ) := Avg (mode k g)

theorem coeff_eq_cauchy (g : ℂ → ℂ) (k : ℕ) :
    coeff g k = cauchyPowerSeries g 0 1 k (fun _ => 1) := by
  rw [coeff, Avg, circleAverage_eq_circleIntegral one_ne_zero, cauchyPowerSeries_apply]
  simp only [mode, sub_zero, one_div, smul_eq_mul, mul_left_comm]

theorem norm_mode (k : ℕ) (g : ℂ → ℂ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖mode k g w‖ = ‖g w‖ := by simp [mode, norm_pow, hw]

theorem mode_deriv {g : ℂ → ℂ} (k : ℕ) (θ : ℝ)
    (hg : DifferentiableAt ℂ g (circleMap 0 1 θ)) :
    let w := circleMap 0 1 θ
    HasDerivAt (mode k g ∘ circleMap 0 1)
      (I * (mode k (shifted g 1) w - (k+1/2:ℂ) * mode k g w)) θ := by
  let w := circleMap 0 1 θ
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (by simp [w])
  have ha := ((hasDerivAt_circleMap 0 1 θ).fun_inv hw).fun_pow k
  have hb := hg.hasDerivAt.comp θ (hasDerivAt_circleMap 0 1 θ)
  refine (ha.fun_mul hb).congr_deriv ?_
  simp only [Function.comp_apply, mode, shifted, D, Nat.cast_one]
  change (k:ℂ) * w⁻¹^(k-1) * (-(w*I)/w^2) * g w +
    w⁻¹^k * (deriv g w * (w*I)) = I * (w⁻¹^k * (w*deriv g w + 1/2*g w) - (k+1/2)* (w⁻¹^k*g w))
  cases k with
  | zero => simp; ring
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ w⁻¹ k]
    push_cast
    generalize w⁻¹^k = t
    field_simp
    ring

theorem ode_72 {g : ℂ → ℂ} (k : ℕ) (θ : ℝ) (hg : DifferentiableAt ℂ g (circleMap 0 1 θ)) :
    let w := circleMap 0 1 θ
    HasDerivAt (fun t => (mode k g (circleMap 0 1 t)).im)
      ((mode k (shifted g 1) w).re - (k+1/2:ℝ)*(mode k g w).re) θ := by
  refine (imCLM.hasFDerivAt.comp_hasDerivAt θ (mode_deriv k θ hg)).congr_deriv ?_
  simp [mul_re]

abbrev T := sphere (0:ℂ) 1

theorem mode_cont {g : ℂ → ℂ} (k : ℕ) (hg : ContinuousOn g T) : ContinuousOn (mode k g) T := by
  have hi : ContinuousOn (fun w : ℂ => w⁻¹) T :=
    continuousOn_id.inv₀ (fun w hw => norm_ne_zero_iff.mp (by
      change ‖w‖ ≠ 0
      rw [mem_sphere_zero_iff_norm.mp hw]
      norm_num))
  exact (hi.pow k).mul hg

theorem Regular.rat_cont {Q : ℂ[X]} (hq : Regular Q) (P : ℂ[X]) : ContinuousOn (rat P Q) T :=
  fun _ hw => (hq.rat_da P (mem_sphere_zero_iff_norm.mp hw)).continuousAt.continuousWithinAt

theorem Regular.shift_cont {Q : ℂ[X]} (hq : Regular Q) (P : ℂ[X]) (d : ℕ) :
    ContinuousOn (shifted (rat P Q) d) T := by
  intro w hw
  have he := hq w (mem_sphere_zero_iff_norm.mp hw).le
  have hd : AnalyticAt ℂ (rat P Q) w :=
    (P.differentiable.analyticAt w).div (Q.differentiable.analyticAt w) he
  exact ((continuousAt_id.mul hd.deriv.continuousAt).add
    (continuousAt_const.mul hd.continuousAt)).continuousWithinAt

theorem coeff_shift {Q : ℂ[X]} (hq : Regular Q) (P : ℂ[X]) (k : ℕ) :
    coeff (shifted (rat P Q) 1) k = (k+1/2:ℂ) * coeff (rat P Q) k := by
  let g := rat P Q
  let Z := mode k (shifted g 1)
  let z := mode k g
  let ν := (k+1/2:ℂ)
  have hi : CI Z := (mode_cont k (hq.shift_cont P 1)).circleIntegrable zero_le_one
  have hj : CI z := (mode_cont k (hq.rat_cont P)).circleIntegrable zero_le_one
  have hc : CI (fun w => I • (Z w - ν • z w)) :=
    (hi.sub (hj.const_smul (a := ν))).const_smul (a := I)
  have he : Avg (fun w => I • (Z w - ν • z w)) = 0 := by
    rw [Avg, circleAverage_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := z ∘ circleMap 0 1) (f' := fun θ => I • (Z (circleMap 0 1 θ) - ν • z (circleMap 0 1 θ))) (fun θ _ => mode_deriv k θ (hq.rat_da P (by simp))) hc]
    simp [circleMap_zero, exp_two_pi_mul_I]
  have hj' : CI (fun w => ν • z w) := hj.const_smul (a := ν)
  rw [Avg, circleAverage_fun_smul, circleAverage_fun_sub hi hj',
    circleAverage_fun_smul, smul_eq_mul, mul_eq_zero] at he
  exact sub_eq_zero.mp (he.resolve_left I_ne_zero)

theorem coeff_bound {P Q : ℂ[X]} {n : ℕ} (hn : 0 < n) (hp : P.natDegree ≤ n-1)
    (hd : Q.natDegree ≤ n) (hq : Regular Q)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → ‖rat P Q z‖ ≤ 1) (k : ℕ) :
    2 * ((k:ℝ)+1/2) * ‖coeff (rat P Q) k‖ ≤ n + ((inside P).card:ℝ) := by
  have h := proposition_8 hn (Nat.sub_le n 1) hp hd hq hg
  rw [show n-(n-1) = 1 by omega] at h
  have he : ‖coeff (shifted (rat P Q) 1) k‖ ≤ Avg (fun w => ‖shifted (rat P Q) 1 w‖) := by
    refine norm_circleAverage_le_circleAverage_norm.trans_eq ?_
    apply circleAverage_congr_sphere
    exact fun w hw => norm_mode k _ (by simpa using mem_sphere_zero_iff_norm.mp hw)
  rw [coeff_shift hq, norm_mul, show (k+1/2:ℂ) = (((k:ℝ)+1/2:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)] at he
  linarith
end Kreiss
