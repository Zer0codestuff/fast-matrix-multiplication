import AllScaleGradientOscillation
import MeanOscillation

open Filter Set MeasureTheory Measure Metric Finset
open scoped Pointwise Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem closedBall_smul_unit (r : ℝ) (hr : 0<r) :
    r • (closedBall (0:V) 1)=closedBall (0:V) r := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne',mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←div_eq_inv_mul,div_le_iff₀ hr,one_mul]
  simp [mem_closedBall,dist_zero_right]

theorem setIntegral_translate_closedBall (g : V→ℝ) (x₀ : V) (r : ℝ) :
    (∫ x in closedBall (0:V) r,g (x+x₀))=∫ x in closedBall x₀ r,g x := by
  rw [←integral_indicator measurableSet_closedBall,←integral_indicator measurableSet_closedBall]
  have he : (closedBall (0:V) r).indicator (fun x=>g (x+x₀))=
      fun x=>(closedBall x₀ r).indicator g (x+x₀) := by
    funext x
    have hh : x∈closedBall (0:V) r ↔ x+x₀∈closedBall x₀ r := by
      rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm,sub_zero,add_sub_cancel_right]
    by_cases hx : x∈closedBall (0:V) r
    · rw [indicator_of_mem hx,indicator_of_mem (hh.mp hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (fun hy=>hx (hh.mpr hy))]
  rw [he,integral_add_right_eq_self]

theorem setIntegral_dilate_closedBall (g : V→ℝ) (x₀ : V) (r : ℝ) (hr : 0<r) :
    (∫ x in closedBall (0:V) 1,g (r • x+x₀))=
      (r^(Module.finrank ℝ V))⁻¹*(∫ x in closedBall x₀ r,g x) := by
  have hh := Measure.setIntegral_comp_smul_of_pos (μ:=volume) (fun x : V=>g (x+x₀)) (closedBall 0 1) hr
  rw [closedBall_smul_unit r hr,setIntegral_translate_closedBall g x₀ r] at hh
  exact hh

theorem normalizedDilation_gradientSquare_error (u : V→ℝ) (p : V→L[ℝ] ℝ)
    (x₀ : V) (r : ℝ) (hr : 0<r) (x : V)
    (hu : DifferentiableAt ℝ u (r • x+x₀)) :
    gradientSquare (normalizedDilation u x₀ r-(p:V→ℝ)) x=
      gradientSquare (u-(p:V→ℝ)) (r • x+x₀) := by
  have hd := normalizedDilation_fderiv u x₀ r hr x hu
  have hdiff : DifferentiableAt ℝ (normalizedDilation u x₀ r) x := by
    have hL : HasFDerivAt (fun z : V=>r • z+x₀) (r • ContinuousLinearMap.id ℝ V) x :=
      ((r • ContinuousLinearMap.id ℝ V).hasFDerivAt).add_const x₀
    have hh := ((hu.comp x hL.differentiableAt).sub_const (u x₀)).const_smul r⁻¹
    convert hh using 1
    funext y
    simp [normalizedDilation,Function.comp_def,div_eq_inv_mul,mul_comm]
  have he : fderiv ℝ (normalizedDilation u x₀ r-(p:V→ℝ)) x=
      fderiv ℝ (u-(p:V→ℝ)) (r • x+x₀) := by
    rw [fderiv_sub hdiff p.differentiableAt,fderiv_sub hu p.differentiableAt,hd,p.fderiv,p.fderiv]
  unfold gradientSquare
  rw [he]

/-- Exact physical normalized-ball gradient energy change of variables
    for the actual derivative of a normalized semilinear dilation. -/
theorem physical_gradient_error (u : V→ℝ) (p : V→L[ℝ] ℝ) (x₀ : V) (r : ℝ) (hr : 0<r)
    (hu : ∀ x∈closedBall x₀ r,DifferentiableAt ℝ u x) :
    (∫ x in closedBall (0:V) 1,gradientSquare (normalizedDilation u x₀ r-(p:V→ℝ)) x)=
      (r^(Module.finrank ℝ V))⁻¹*(∫ x in closedBall x₀ r,gradientSquare (u-(p:V→ℝ)) x) := by
  have he : Set.EqOn (gradientSquare (normalizedDilation u x₀ r-(p:V→ℝ)))
      (fun x=>gradientSquare (u-(p:V→ℝ)) (r • x+x₀)) (closedBall 0 1) := by
    intro x hx
    apply normalizedDilation_gradientSquare_error u p x₀ r hr x
    apply hu
    have hh : ‖x‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hx
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left hh hr.le
  calc
    _ = ∫ x in closedBall (0:V) 1,gradientSquare (u-(p:V→ℝ)) (r • x+x₀) :=
      setIntegral_congr_fun measurableSet_closedBall he
    _ = _ := setIntegral_dilate_closedBall _ x₀ r hr

end Brezis
