import Kreiss.IntegratedLoss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Kreiss
open Real Set
open scoped ComplexConjugate

theorem cot_deriv {x : ℝ} (hx : sin x ≠ 0) : HasDerivAt cot (-1/sin x^2) x := by
  rw [show cot = fun t => cos t / sin t from funext cot_eq_cos_div_sin]
  refine ((hasDerivAt_cos x).fun_div (hasDerivAt_sin x) hx).congr_deriv ?_
  congr 1
  linarith [sin_sq_add_cos_sq x]

theorem cot_bound {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/2) : 1/x - 2/π ≤ cot x := by
  let f := fun t => cot t - 1/t
  have hd (t : ℝ) (ht : t ∈ Icc x (π/2)) :
      HasDerivAt f (-1/sin t^2 - (0*t-1*1)/t^2) t := by
    have ht0 := hx.trans_le ht.1
    have hs := sin_pos_of_pos_of_lt_pi ht0 (by linarith [ht.2,pi_pos])
    exact (cot_deriv hs.ne').fun_sub ((hasDerivAt_const t (1:ℝ)).fun_div (hasDerivAt_id' t) ht0.ne')
  have hf : StrictAntiOn f (Icc x (π/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have ht0 := hx.trans ht.1
    have hs := sin_pos_of_pos_of_lt_pi ht0 (by linarith [ht.2,pi_pos])
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    field_simp
    nlinarith [sin_lt ht0]
  have h := hf.antitoneOn (left_mem_Icc.mpr hx') (right_mem_Icc.mpr hx') hx'
  unfold f at h
  rw [cot_eq_cos_div_sin (π/2),cos_pi_div_two,zero_div,show 1/(π/2)=2/π by ring] at h
  linarith

theorem arctan_bound {t : ℝ} (ht : 0 < t) : 2*t/(π+2*t) ≤ 2/π*arctan t := by
  have ha := arctan_pos.mpr ht
  have h := cot_bound ha (arctan_lt_pi_div_two t).le
  rw [cot_eq_cos_div_sin, ← inv_div (sin (arctan t)) (cos (arctan t)), ← tan_eq_sin_div_cos,tan_arctan] at h
  field_simp at h ⊢
  linarith

def kernel (r t : ℝ) := (1-r^2)/(1+r^2-2*r*cos t)
def tailAngle (r t : ℝ) := 2*arctan ((1-r)/(1+r) * cot (t/2))

theorem kernel_denom {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    0 < 1+r^2-2*r*cos t := by
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one t) hr, sq_pos_of_pos (sub_pos.mpr hr')]

theorem kernel_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    0 < kernel r t := div_pos (by nlinarith) (kernel_denom hr hr' t)

theorem kernel_anti {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : AntitoneOn (kernel r) (Icc 0 π) := by
  intro t ht u hu htu
  apply div_le_div_of_nonneg_left (by nlinarith) (kernel_denom hr hr' t)
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi ht.1 hu.2 htu) hr]

def slopeK (r t : ℝ) := -(1-r^2)*(2*r*sin t)/(1+r^2-2*r*cos t)^2

theorem kernel_deriv {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    HasDerivAt (kernel r) (slopeK r t) t := by
  refine ((hasDerivAt_const t (1-r^2)).fun_div
    (((hasDerivAt_cos t).const_mul (2*r)).const_sub (1+r^2))
    (kernel_denom hr hr' t).ne').congr_deriv ?_
  unfold slopeK
  ring

theorem tail_deriv {r t : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (ht : 0 < t) (ht' : t ≤ π) :
    HasDerivAt (tailAngle r) (-kernel r t) t := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith) (by linarith [pi_pos])
  have hd := (cot_deriv hs.ne').comp t ((hasDerivAt_id' t).div_const 2)
  have he := (hasDerivAt_arctan _).comp t (hd.const_mul ((1-r)/(1+r)))
  refine (he.const_mul 2).congr_deriv ?_
  simp only [Function.comp_apply,cot_eq_cos_div_sin,kernel]
  have hk := kernel_denom hr hr' t
  have hc : cos t = 2*cos (t/2)^2-1 := by rw [← cos_two_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have heq : 1+r^2-2*r*cos t =
      (1+r)^2 * sin (t/2)^2 + (1-r)^2 * cos (t/2)^2 := by
    rw [hc]
    linear_combination -(1+r)^2 * sin_sq_add_cos_sq (t/2)
  rw [heq]
  field_simp
  ring

theorem tail_pi (r : ℝ) : tailAngle r π = 0 := by
  simp [tailAngle,cot_eq_cos_div_sin]

theorem kernel_eq (p : ℂ) (t : ℝ) :
    poissonKernel 0 p (circleMap 0 1 (p.arg + t)) = kernel ‖p‖ t := by
  let z := circleMap 0 1 (p.arg+t)
  have hz : ‖z‖ = 1 := by simp [z]
  have he : z * conj p = (‖p‖:ℂ) * Complex.exp (t * Complex.I) := by
    have hp : conj p = ‖p‖ * Complex.exp (-(p.arg:ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p]
      rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
      ring_nf
    rw [hp,show z = Complex.exp (((p.arg+t:ℝ):ℂ)*Complex.I) by simp [z,circleMap_zero],
      mul_left_comm,← Complex.exp_add, Complex.ofReal_add]
    ring_nf
  change poissonKernel 0 p z = _
  rw [poissonKernel_def,sub_zero,sub_zero,hz,Complex.sq_norm (z-p),Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hz,he,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,kernel]
  ring
end Kreiss
