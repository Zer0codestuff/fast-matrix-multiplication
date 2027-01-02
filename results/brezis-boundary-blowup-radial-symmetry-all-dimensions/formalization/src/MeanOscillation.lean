import MollifierGradientBound
import Contraction

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def measureMean (ν : Measure X) (F : X→E) : E :=
  (ν.real univ)⁻¹ • (∫ x,F x ∂ν)

theorem measureMean_centered_integral (ν : Measure X) [IsFiniteMeasure ν]
    (F : X→E) (hν : 0<ν.real univ) (hF : Integrable F ν) :
    (∫ x,F x-measureMean ν F ∂ν)=0 := by
  rw [integral_sub hF (integrable_const _),integral_const]
  unfold measureMean
  rw [smul_smul,mul_inv_cancel₀ hν.ne',one_smul,sub_self]

theorem measureMean_minimizes_square (ν : Measure X) [IsFiniteMeasure ν]
    (F : X→E) (hν : 0<ν.real univ) (hF : Integrable F ν) (a : E)
    (hI : Integrable (fun x=>‖F x-measureMean ν F‖^2) ν)
    (hA : Integrable (fun x=>‖F x-a‖^2) ν) :
    (∫ x,‖F x-measureMean ν F‖^2 ∂ν)≤∫ x,‖F x-a‖^2 ∂ν := by
  let m := measureMean ν F
  let g := fun x=>F x-m
  let c := m-a
  have hc : Integrable g ν := hF.sub (integrable_const _)
  have hz : (∫ x,g x ∂ν)=0 := measureMean_centered_integral ν F hν hF
  have he : ∀ x,‖F x-a‖^2=‖g x‖^2+2*⟪c,g x⟫_ℝ+‖c‖^2 := by
    intro x
    rw [show F x-a=g x+c by simp [g,c]]
    rw [add_comm, norm_add_sq_real]
    ring
  simp_rw [he]
  have hi : Integrable (fun x=>2*⟪c,g x⟫_ℝ) ν := (hc.const_inner c).const_mul _
  have hg : Integrable (fun x=>‖g x‖^2) ν := hI
  have hsum : Integrable (fun x=>‖g x‖^2+2*⟪c,g x⟫_ℝ) ν := hg.add hi
  rw [integral_add hsum (integrable_const _),integral_add hg hi,
    integral_const_mul,integral_inner hc c,hz,inner_zero_right,mul_zero,add_zero,integral_const]
  change (∫ x,‖g x‖^2 ∂ν)≤(∫ x,‖g x‖^2 ∂ν)+ν.real univ*‖c‖^2
  exact le_add_of_nonneg_right (by positivity)

theorem mean_variance_integrable (ν : Measure X) [IsFiniteMeasure ν]
    (F : X→E) (hF : AEStronglyMeasurable F ν) (hFs : Integrable (fun x=>‖F x‖^2) ν) (a : E) :
    Integrable (fun x=>‖F x-a‖^2) ν := by
  have hf := (memLp_two_iff_integrable_sq_norm hF).2 hFs
  exact (memLp_two_iff_integrable_sq_norm (hF.sub aestronglyMeasurable_const)).1
    (hf.sub (memLp_const a))

theorem measureMean_norm_sq_le (ν : Measure X) [IsFiniteMeasure ν]
    (F : X→E) (hν : 0<ν.real univ) (hF : Integrable F ν)
    (hFs : Integrable (fun x=>‖F x‖^2) ν) :
    ‖measureMean ν F‖^2 ≤ (ν.real univ)⁻¹*(∫ x,‖F x‖^2 ∂ν) := by
  let h := fun x=>‖F x‖
  have hI : Integrable (fun _ : X=>(1:ℝ)^2) ν := integrable_const _
  have hh := real_integral_cauchy_sq ν h (fun _=>1) hF.norm.aestronglyMeasurable
    aestronglyMeasurable_const hFs hI
  simp only [mul_one,one_pow,integral_const,smul_eq_mul] at hh
  have hn := norm_integral_le_integral_norm (μ:=ν) F
  have hnon : 0≤(∫ x,‖F x‖ ∂ν) := integral_nonneg (fun _=>norm_nonneg _)
  have hs := (sq_le_sq₀ (norm_nonneg _) hnon).mpr hn
  unfold measureMean
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg hν.le,mul_pow]
  apply (mul_le_mul_of_nonneg_left (hs.trans hh) (sq_nonneg _)).trans_eq
  field_simp [hν.ne']
  rfl

/-- The true normalized mean-square contraction once the div/curl repair
    supplies its integrated error and interior gradient estimate.
    This uses the optimal centered mean, not an arbitrary center. -/
theorem mean_oscillation_repair (ν : Measure X) [IsFiniteMeasure ν]
    (G H : X→E) (b : E) (hν : 0<ν.real univ)
    (hG : Integrable G ν) (hGs : Integrable (fun x=>‖G x‖^2) ν)
    (hH : Integrable H ν) (hHs : Integrable (fun x=>‖H x‖^2) ν)
    (e ε τ : ℝ) (he : 0≤e) (hε : 0≤ε) (hτ : 0≤τ)
    (hrepair : (∫ x,‖G x-H x‖^2 ∂ν)≤ε*ν.real univ*e^2)
    (hosc : ∀ x,‖H x-b‖≤τ*e)
    (hsmall : 2*ε+2*τ^2≤1/4) :
    (ν.real univ)⁻¹*(∫ x,‖G x-measureMean ν G‖^2 ∂ν)≤(e/2)^2 := by
  have hI := mean_variance_integrable ν G hG.aestronglyMeasurable hGs (measureMean ν G)
  have hA := mean_variance_integrable ν G hG.aestronglyMeasurable hGs b
  have hM := measureMean_minimizes_square ν G hν hG b hI hA
  have hD : Integrable (fun x=>‖G x-H x‖^2) ν := by
    have hg := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).2 hGs
    have hh := (memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).2 hHs
    exact (memLp_two_iff_integrable_sq_norm (hG.sub hH).aestronglyMeasurable).1 (hg.sub hh)
  have hp : ∀ x,‖G x-b‖^2≤2*‖G x-H x‖^2+2*(τ*e)^2 := by
    intro x
    have h := norm_add_le (G x-H x) (H x-b)
    have h' : ‖G x-b‖≤‖G x-H x‖+τ*e := by
      rw [show (G x-H x)+(H x-b)=G x-b by abel] at h
      exact h.trans (add_le_add_right (hosc x) _)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h'
    nlinarith [sq_nonneg (‖G x-H x‖-τ*e)]
  have hi : (∫ x,‖G x-b‖^2 ∂ν)≤2*(∫ x,‖G x-H x‖^2 ∂ν)+2*(τ*e)^2*ν.real univ := by
    have hh := integral_mono hA ((hD.const_mul 2).add (integrable_const (2*(τ*e)^2))) hp
    change (∫ x,‖G x-b‖^2 ∂ν)≤∫ x,2*‖G x-H x‖^2+2*(τ*e)^2 ∂ν at hh
    rw [integral_add (hD.const_mul 2) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul,mul_comm (ν.real univ)] at hh
    exact hh
  have hfinal : (∫ x,‖G x-measureMean ν G‖^2 ∂ν)≤ν.real univ*(e/2)^2 := by
    apply hM.trans (hi.trans _)
    calc
      _ ≤ 2*(ε*ν.real univ*e^2)+2*(τ*e)^2*ν.real univ := by linarith
      _ = (2*ε+2*τ^2)*(ν.real univ*e^2) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hsmall (by positivity : 0≤ν.real univ*e^2)
        convert h using 1 <;> ring
  calc
    _ ≤ (ν.real univ)⁻¹*(ν.real univ*(e/2)^2) :=
      mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hν.le)
    _ = _ := by field_simp [hν.ne']

end Brezis
