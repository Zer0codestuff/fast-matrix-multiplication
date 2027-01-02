import VectorOscillation
import MeanOscillation

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral

theorem coordBoxSet_vector_integral (I : Box ι) (G : CoordSpace ι→CoordSpace ι) :
    (∫ x in I,G (WithLp.toLp 2 x))=∫ x in coordBoxSet I,G x := by
  let e := MeasurableEquiv.toLp 2 (ι→ℝ)
  have he := setIntegral_map_equiv (μ:=volume) e G (coordBoxSet I)
  have hm : Measure.map (⇑e) volume=volume := (PiLp.volume_preserving_toLp ι).map_eq
  rw [hm] at he
  have hpre : e ⁻¹' coordBoxSet I=(I : Set (ι→ℝ)) := by ext x; simp [coordBoxSet,e]
  rw [hpre] at he
  exact he.symm

theorem coordBoxSet_mass (I : Box ι) :
    volume.real (coordBoxSet I)=Dyadic.mass I := by
  have hh := coordBoxSet_integral I (fun _=>1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hh
  exact hh.symm

theorem coordBoxSet_finite (I : Box ι) : volume (coordBoxSet I)<⊤ := by
  let e := MeasurableEquiv.toLp 2 (ι→ℝ)
  have h := PiLp.volume_preserving_toLp ι
  have hm := h.measure_preimage (s:=coordBoxSet I) (coordBoxSet_measurable I).nullMeasurableSet
  change volume (e ⁻¹' coordBoxSet I)=volume (coordBoxSet I) at hm
  have hpre : e ⁻¹' coordBoxSet I=(I : Set (ι→ℝ)) := by ext x; simp [coordBoxSet,e]
  rw [hpre] at hm
  rw [←hm]
  exact I.measure_coe_lt_top volume

noncomputable def physicalCubeMean (I : Box ι) (G : CoordSpace ι→CoordSpace ι) : CoordSpace ι :=
  measureMean (volume.restrict (coordBoxSet I)) G

theorem physicalCubeMean_eq (I : Box ι) (G : CoordSpace ι→CoordSpace ι) :
    physicalCubeMean I G=Dyadic.boxMean I (fun x=>G (WithLp.toLp 2 x)) := by
  unfold physicalCubeMean measureMean Dyadic.boxMean
  rw [Measure.real_def,Measure.restrict_apply_univ,coordBoxSet_vector_integral]
  have h := coordBoxSet_mass I
  change (volume (coordBoxSet I)).toReal=Dyadic.mass I at h
  rw [h]

theorem coordBoxSet_vector_integrableOn (I : Box ι) (G : CoordSpace ι→CoordSpace ι) (hG : Continuous G) :
    IntegrableOn G (coordBoxSet I) volume := by
  apply IntegrableOn.mono_set _ (coordBoxSet_subset_closedBox I)
  apply hG.continuousOn.integrableOn_compact
  have he : (MeasurableEquiv.toLp 2 (ι→ℝ)).symm ⁻¹' Box.Icc I =
      (WithLp.toLp 2) '' Box.Icc I := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  rw [he]
  exact I.isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : ι=>ℝ))

theorem physicalCubeMean_sub_const (I : Box ι) (G : CoordSpace ι→CoordSpace ι)
    (hG : Continuous G) (a : CoordSpace ι) :
    physicalCubeMean I (fun x=>G x-a)=physicalCubeMean I G-a := by
  let Q := coordBoxSet I
  let ν := volume.restrict Q
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (coordBoxSet_finite I).ne
  have hν : 0<ν.real univ := by rw [Measure.real_def,Measure.restrict_apply_univ,←Measure.real_def,coordBoxSet_mass]; exact Dyadic.mass_pos I
  have hGI : Integrable G ν := coordBoxSet_vector_integrableOn I G hG
  unfold physicalCubeMean measureMean
  change (ν.real univ)⁻¹ • (∫ x,G x-a ∂ν)=(ν.real univ)⁻¹ • (∫ x,G x ∂ν)-a
  rw [integral_sub hGI (integrable_const a),integral_const,smul_sub,smul_smul,inv_mul_cancel₀ hν.ne',one_smul]

theorem physicalCubeMean_variance_shift (I : Box ι) (G : CoordSpace ι→CoordSpace ι)
    (hG : Continuous G) (a : CoordSpace ι) :
    (∫ x in I,‖G (WithLp.toLp 2 x)-a-
      Dyadic.boxMean I (fun y=>G (WithLp.toLp 2 y)-a)‖^2)=
      ∫ x in I,‖G (WithLp.toLp 2 x)-Dyadic.boxMean I (fun y=>G (WithLp.toLp 2 y))‖^2 := by
  have he := physicalCubeMean_sub_const I G hG a
  rw [physicalCubeMean_eq,physicalCubeMean_eq] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  abel

theorem physicalCubeMean_average_bound (I : Box ι) (B : CoordSpace ι→CoordSpace ι)
    (hB : Continuous B) (t : ℝ) (ht : 0≤t)
    (hE : (∫ x in coordBoxSet I,‖B x‖^2)≤t^2*Dyadic.mass I) :
    (∫ x in coordBoxSet I,‖B x‖)≤t*Dyadic.mass I := by
  let Q := coordBoxSet I
  let ν := volume.restrict Q
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (coordBoxSet_finite I).ne
  have hm : ν.real univ=Dyadic.mass I := by rw [Measure.real_def,Measure.restrict_apply_univ,←Measure.real_def,coordBoxSet_mass]
  have hBi : Integrable (fun x=>‖B x‖^2) ν := coordBoxSet_integrableOn I _ (hB.norm.pow 2)
  have hh := real_integral_cauchy_sq ν (fun x=>‖B x‖) (fun _=>1)
    hB.norm.aestronglyMeasurable aestronglyMeasurable_const hBi (integrable_const _)
  rw [show (fun x : CoordSpace ι=>‖B x‖*1)=(fun x=>‖B x‖) by simp,
    show (fun _ : CoordSpace ι=>(1:ℝ)^2)=(fun _=>1) by simp,integral_const,smul_eq_mul,mul_one,hm] at hh
  have hM := (Dyadic.mass_pos I).le
  change (∫ x in Q,‖B x‖)^2≤(∫ x in Q,‖B x‖^2)*Dyadic.mass I at hh
  have h := hh.trans (mul_le_mul_of_nonneg_right hE hM)
  exact (sq_le_sq₀ (integral_nonneg (fun x=>norm_nonneg _)) (mul_nonneg ht hM)).mp (by nlinarith)

theorem physical_variance_repair (J : Box ι) (G H : CoordSpace ι→CoordSpace ι)
    (hG : Continuous G) (hH : Continuous H) (a : CoordSpace ι) (e ε τ : ℝ)
    (he : 0≤e) (hε : 0≤ε) (hτ : 0≤τ)
    (hrepair : (∫ x in coordBoxSet J,‖G x-H x‖^2)≤ε*Dyadic.mass J*e^2)
    (hosc : ∀ x∈coordBoxSet J,‖H x-a‖≤τ*e)
    (hsmall : 2*ε+2*τ^2≤1/4) :
    (∫ x in coordBoxSet J,‖G x-physicalCubeMean J G‖^2)≤Dyadic.mass J*(e/2)^2 := by
  classical
  let Q := coordBoxSet J
  let ν := volume.restrict Q
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (coordBoxSet_finite J).ne
  have hm : ν.real univ=Dyadic.mass J := by rw [Measure.real_def,Measure.restrict_apply_univ,←Measure.real_def,coordBoxSet_mass]
  have hp : 0<ν.real univ := by rw [hm]; exact Dyadic.mass_pos J
  have hGi : Integrable G ν := coordBoxSet_vector_integrableOn J G hG
  have hGs : Integrable (fun x=>‖G x‖^2) ν := coordBoxSet_integrableOn J _ (hG.norm.pow 2)
  have hHi : Integrable H ν := coordBoxSet_vector_integrableOn J H hH
  have hHs : Integrable (fun x=>‖H x‖^2) ν := coordBoxSet_integrableOn J _ (hH.norm.pow 2)
  -- Restrict the pointwise oscillation to the actual cube by extending
  -- H constantly by a outside it. All integrals remain exactly the same.
  let H₀ := fun x=>if x∈Q then H x else a
  have hHa : H₀=ᵐ[ν] H := by
    filter_upwards [ae_restrict_mem (coordBoxSet_measurable J)] with x hx
    simp [H₀,hx]
  have hH₀ : Integrable H₀ ν := hHi.congr hHa.symm
  have hH₀s : Integrable (fun x=>‖H₀ x‖^2) ν :=
    hHs.congr (hHa.symm.fun_comp (fun y=>‖y‖^2))
  have hr : (∫ x,‖G x-H₀ x‖^2 ∂ν)≤ε*ν.real univ*e^2 := by
    rw [hm,←integral_congr_ae (g:=fun x=>‖G x-H₀ x‖^2)
      (by filter_upwards [hHa] with x hx; rw [hx] : (fun x=>‖G x-H x‖^2)=ᵐ[ν] (fun x=>‖G x-H₀ x‖^2))]
    exact hrepair
  have ho : ∀ x,‖H₀ x-a‖≤τ*e := by
    intro x
    by_cases hx : x∈Q
    · simpa [H₀,hx] using hosc x hx
    · simp [H₀,hx,mul_nonneg hτ he]
  have hh := mean_oscillation_repair ν G H₀ a hp hGi hGs hH₀ hH₀s e ε τ he hε hτ hr ho hsmall
  have h := mul_le_mul_of_nonneg_left hh hp.le
  rw [←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,hm] at h
  exact h

end Brezis

