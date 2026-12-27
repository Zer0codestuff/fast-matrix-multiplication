import Kreiss.ArcKernel

noncomputable section
namespace Kreiss
open Real Set

def ψ (r x t : ℝ) := min (kernel r t) (kernel r x)

/-- Integration by parts on the two smooth pieces of the truncated kernel.
    The extra constant in the outer primitive accounts for its variation. -/
theorem truncated_half {r x ν : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hx : 0 < x) (hx' : x < π) {Y Y' F : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt Y (Y' t) t) (hy : ∀ t, -1 ≤ Y t) (hf : Continuous F)
    (hle : ∀ t ∈ Icc 0 π, ψ r x t * (ν + Y' t) ≤ F t) :
    ν * (x * kernel r x + tailAngle r x) - kernel r x +
      kernel r π * Y π - kernel r x * Y 0 ≤ ∫ t in (0:ℝ)..π, F t := by
  let h := kernel r x
  have ha : h * (ν*x+Y x) - h * (ν*0+Y 0) ≤ ∫ t in (0:ℝ)..x,F t := by
    let g := fun t => h * (ν*t+Y t)
    have hg (t : ℝ) : HasDerivAt g (h * (ν + Y' t)) t := by
      simpa using ((((hasDerivAt_id' t).const_mul ν).fun_add (hd t)).const_mul h)
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := g)
      (g' := fun t => h*(ν+Y' t)) hx.le
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).hasDerivWithinAt) hf.integrableOn_Icc
    intro t ht
    have ht' : t ∈ Icc 0 π := ⟨ht.1.le,ht.2.le.trans hx'.le⟩
    have he := hle t ht'
    rw [ψ,min_eq_right (kernel_anti hr hr' ht' ⟨hx.le,hx'.le⟩ ht.2.le)] at he
    exact he
  let g := fun t => -ν * tailAngle r t + kernel r t * (Y t + 1)
  let g' := fun t => -ν * (-kernel r t) + (slopeK r t * (Y t + 1) + kernel r t * Y' t)
  have hg (t : ℝ) (ht : t ∈ Icc x π) : HasDerivAt g (g' t) t :=
    ((tail_deriv hr hr' (hx.trans_le ht.1) ht.2).const_mul (-ν)).fun_add
      ((kernel_deriv hr hr' t).fun_mul ((hd t).add_const 1))
  have hb : g π - g x ≤ ∫ t in x..π,F t := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := g') hx'.le
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (Ioo_subset_Icc_self ht)).hasDerivWithinAt) hf.integrableOn_Icc
    intro t ht
    have ht' : t ∈ Icc 0 π := ⟨hx.le.trans ht.1.le,ht.2.le⟩
    have he := hle t ht'
    rw [ψ,min_eq_left (kernel_anti hr hr' ⟨hx.le,hx'.le⟩ ht' ht.1.le)] at he
    have hs : slopeK r t ≤ 0 := by
      have hh := sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)) (sq_nonneg _)
    unfold g'
    linarith [mul_nonpos_of_nonpos_of_nonneg hs (show 0 ≤ Y t + 1 by linarith [hy t])]
  unfold g at hb
  rw [tail_pi] at hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x π)]
  unfold h at ha
  linarith [kernel_pos hr hr' π]

theorem avg_halves {F : ℂ → ℝ} (hc : ContinuousOn F T) (a : ℝ) :
    2*π * Avg F = (∫ t in (0:ℝ)..π, F (circleMap 0 1 (a+t))) +
      ∫ t in (0:ℝ)..π,F (circleMap 0 1 (a-t)) := by
  let f := fun t => F (circleMap 0 1 t)
  have hf : Continuous f := hc.comp_continuous (continuous_circleMap _ _)
    (fun _ => circleMap_mem_sphere _ zero_le_one _)
  rw [Avg,circleAverage_eq_integral_add (a-π),smul_eq_mul,mul_inv_cancel_left₀ two_pi_pos.ne']
  change (∫ t in (0:ℝ)..2*π,f (t+(a-π))) = (∫ t in (0:ℝ)..π,f (a+t)) +
    ∫ t in (0:ℝ)..π,f (a-t)
  rw [intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left,zero_add,add_zero,sub_zero,
    show 2*π+(a-π) = a+π by ring,add_comm (∫ t in a..a+π,f t)]
  exact (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

theorem truncated_circle {p : ℂ} (hp : ‖p‖ < 1) {x ν : ℝ} (hx : 0 < x) (hx' : x < π)
    {Y Y' F : ℂ → ℝ} (hd : ∀ t, HasDerivAt (fun s => Y (circleMap 0 1 s))
      (Y' (circleMap 0 1 t)) t) (hy : ∀ w : ℂ, ‖w‖ = 1 → |Y w| ≤ 1) (hf : ContinuousOn F T)
    (hle : ∀ w : ℂ, ‖w‖ = 1 →
      min (poissonKernel 0 p w) (kernel ‖p‖ x) * (ν + Y' w) ≤ F w) :
    2 * (ν * (x * kernel ‖p‖ x + tailAngle ‖p‖ x) - kernel ‖p‖ x) ≤ 2*π*Avg F := by
  let a := p.arg
  let w := fun t => circleMap 0 1 (a+t)
  have hw (t : ℝ) : ‖w t‖ = 1 := by simp [w]
  have hc : Continuous (fun t => F (w t)) :=
    hf.comp_continuous (by unfold w; fun_prop) (fun t => mem_sphere_zero_iff_norm.mpr (hw t))
  have h (t : ℝ) : ψ ‖p‖ x t * (ν+Y' (w t)) ≤ F (w t) := by
    have h := hle _ (hw t)
    rw [show poissonKernel 0 p (w t) = _ from kernel_eq p t] at h
    exact h
  have hpos := truncated_half (norm_nonneg p) hp hx hx' (ν := ν) (Y := fun t => Y (w t))
    (Y' := fun t => Y' (w t))
    (fun t => by simpa [Function.comp_def,w] using (hd (a+t)).scomp t ((hasDerivAt_id' t).const_add a))
    (fun t => (abs_le.mp (hy _ (hw t))).1) hc (fun t _ => h t)
  have hneg := truncated_half (norm_nonneg p) hp hx hx' (ν := ν) (Y := fun t => -Y (w (-t)))
    (Y' := fun t => Y' (w (-t)))
    (fun t => by
      simpa [Function.comp_def,w,sub_eq_add_neg] using
        ((hd (a-t)).scomp t ((hasDerivAt_id' t).const_sub a)).fun_neg)
    (fun t => neg_le_neg (abs_le.mp (hy _ (hw (-t)))).2)
    (hc.comp continuous_neg) (fun t _ => by
      have he := h (-t)
      rw [show ψ ‖p‖ x (-t) = ψ ‖p‖ x t by simp [ψ,kernel]] at he
      exact he)
  have he : w (-π) = w π := by
    unfold w
    rw [← periodic_circleMap 0 1 (a + -π),show a + -π + 2*π = a+π by ring]
  simp only [Function.comp_apply,neg_zero,he] at hneg
  rw [avg_halves hf a]
  simp only [w,sub_eq_add_neg] at *
  linarith only [hpos,hneg]
end Kreiss
