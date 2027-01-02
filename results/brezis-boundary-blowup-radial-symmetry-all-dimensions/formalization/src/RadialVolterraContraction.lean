import RadialVolterraTail
import VolterraKernel
import RadialEnergy

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators Interval
namespace Brezis.RadialEnergy

/-- Two-weight contraction for the actual coupled radial inverse equations.
    The nested positive integral is bounded without assuming a bounded
    inverse-energy difference in advance. -/
theorem inverse_radial_volterra_bound (F w ρ a b c : ℝ→ℝ) (T Cb Cc M : ℝ)
    (hCb : 0≤Cb) (hCc : 0≤Cc) (hM : 0≤M)
    (hF : Continuous F) (hFm : MonotoneOn F (Ici T)) (hFp : ∀ t≥T,0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (hbc : ContinuousOn b (Ici T)) (hcc : ContinuousOn c (Ici T))
    (hpos : ∀ t≥T,0≤a t ∧ 0≤b t ∧ 0≤c t ∧
      b t≤Cb*Real.sqrt (F t) ∧ c t≤Cc*(koDensity F t)^3)
    (hw : ∀ t≥T,HasDerivAt w (-a t*w t+b t*ρ t) t)
    (hρ : ∀ t≥T,HasDerivAt ρ (-(c t*w t)) t)
    (hlim : Tendsto ρ atTop (𝓝 0)) (hwb : ∀ t≥T,|w t|≤M*F t)
    (hsmall : Cb*Cc*(koTail F T)^2<1) :
    ∃ B≥0,∀ t≥T,|w t|≤B ∧ |ρ t|≤Cc*B*koCubicTail F t := by
  let J := koTail F T
  have hJ : 0≤J := koTail_nonneg F T
  let q := Cb*Cc*J^2
  have hq : 0≤q := by dsimp [q]; positivity
  have hq1 : q<1 := hsmall
  have hwc : ContinuousOn w (Ici T) := fun t ht=>(hw t ht).continuousAt.continuousWithinAt
  have hρc : ContinuousOn ρ (Ici T) := fun t ht=>(hρ t ht).continuousAt.continuousWithinAt
  obtain ⟨hi,he⟩ := inverse_radius_tail_identity F w ρ c T Cc M hCc hM hFp hI hcc hwc
    (fun t ht=>⟨(hpos t ht).2.2.1,(hpos t ht).2.2.2.2⟩) hwb hρ hlim
  have hρabs := inverse_radius_tail_abs w ρ c T hi (fun t ht=>(hpos t ht).2.2.1) he
  have hcabs : IntegrableOn (fun t=>c t*|w t|) (Ici T) volume := by
    apply hi.norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    change ‖c t*w t‖=c t*|w t|
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hpos t ht).2.2.1]
  let K := fun t=>∫ s in T..t,b s*|ρ s|
  let C := Real.sqrt ((w T)^2+1)
  have hC : 0≤C := Real.sqrt_nonneg _
  have hK0 : ∀ t≥T,|w t|≤C+K t := by
    intro t ht
    exact damped_abs_integral w ρ a b T t ht
      (hbc.mono Icc_subset_Ici_self) (hρc.mono Icc_subset_Ici_self)
      (fun s hs=>⟨(hpos s hs.1).1,(hpos s hs.1).2.1⟩) (fun s hs=>hw s hs.1)
  have hK : ∀ A D : ℝ,0≤A→0≤D→(∀ t∈Ici T,|w t|≤A+D*F t)→
      ∀ t∈Ici T,K t≤q*A+q*D*F t := by
    intro A D hA hD hAD t ht
    have hFt := hFp t ht
    let C' := Cb*Cc*(A+D*F t)
    have hC' : 0≤C' := by dsimp [C']; positivity
    have hinner : ∀ s∈Icc T t,b s*|ρ s|≤C'*J*koDensity F s := by
      intro s hs
      have hbs := (hpos s hs.1).2.1
      have hFs := hFp s hs.1
      have hcoef : ∀ z∈Ici s,b s*(c z*|w z|)≤C'*koDensity F s*koDensity F z := by
        intro z hz
        have hzT : T≤z := hs.1.trans hz
        have hFz := hFp z hzT
        have hh := volterra_pointwise_two_weight (Real.sqrt (F s)) (Real.sqrt (F z))
          (Real.sqrt (F t)) (b s) (c z) A D Cb Cc
          (Real.sqrt_pos.mpr hFs) (Real.sqrt_pos.mpr hFz) (Real.sqrt_pos.mpr hFt)
          (Real.sqrt_le_sqrt (hFm hs.1 hzT hz)) (Real.sqrt_le_sqrt (hFm hs.1 ht hs.2))
          hbs (hpos z hzT).2.2.1 hA hD hCb hCc (hpos s hs.1).2.2.2.1
          (by have h := (hpos z hzT).2.2.2.2; simpa [koDensity,inv_pow,div_eq_mul_inv] using h)
        rw [Real.sq_sqrt hFz.le,Real.sq_sqrt hFt.le] at hh
        calc
          _ ≤ b s*c z*(A+D*F z) := by
            rw [←mul_assoc]
            exact mul_le_mul_of_nonneg_left (hAD z hzT) (mul_nonneg hbs (hpos z hzT).2.2.1)
          _ ≤ Cb*Cc*(A+D*F t)*(1/(Real.sqrt (F s)*Real.sqrt (F z))) := hh
          _ = C'*koDensity F s*koDensity F z := by
            dsimp [C',koDensity]
            rw [one_div,mul_inv]
            ring
      have hi' := (hcabs.mono_set (Ici_subset_Ici.mpr hs.1)).const_mul (b s)
      have hd' := (hI.mono_set (Ici_subset_Ici.mpr hs.1)).const_mul (C'*koDensity F s)
      have hIneq := setIntegral_mono_on hi' hd' measurableSet_Ici hcoef
      rw [integral_const_mul,integral_const_mul] at hIneq
      have htail := setIntegral_mono_set hI (ae_of_all _ (koDensity_nonneg F))
        (Filter.Eventually.of_forall (Ici_subset_Ici.mpr hs.1))
      calc
        _ ≤ b s*(∫ z in Ici s,c z*|w z|) := mul_le_mul_of_nonneg_left (hρabs s hs.1) hbs
        _ ≤ C'*koDensity F s*(∫ z in Ici s,koDensity F z) := hIneq
        _ ≤ C'*koDensity F s*J := mul_le_mul_of_nonneg_left htail (mul_nonneg hC' (koDensity_nonneg F s))
        _ = _ := by ring
    have hiK : IntegrableOn (fun s=>b s*|ρ s|) (Icc T t) volume :=
      ((hbc.mul hρc.abs).mono Icc_subset_Ici_self).integrableOn_Icc
    have hI' := hI.mono_set (show Icc T t⊆Ici T from Icc_subset_Ici_self)
    have hInt := setIntegral_mono_on hiK (hI'.const_mul (C'*J)) measurableSet_Icc hinner
    rw [integral_const_mul] at hInt
    have htail := koDensity_integral_le_tail F T T t le_rfl hI
    calc
      K t = ∫ s in Icc T t,b s*|ρ s| := by
        dsimp [K]
        rw [intervalIntegral.integral_of_le ht,←integral_Icc_eq_integral_Ioc]
      _ ≤ C'*J*(∫ s in Icc T t,koDensity F s) := hInt
      _ ≤ C'*J*J := mul_le_mul_of_nonneg_left htail (mul_nonneg hC' hJ)
      _ = q*A+q*D*F t := by dsimp [C',q]; ring
  let B := C/(1-q)
  have hB : 0≤B := div_nonneg hC (sub_nonneg.mpr hq1.le)
  have hW : ∀ t≥T,|w t|≤B := two_weight_contraction (Ici T) F (fun t=>|w t|) K q C M
    hq hq1 hC hM hwb hK0 hK
  have hI3 := koCubic_integrable F T hFm hFp hF hI
  refine ⟨B,hB,fun t ht=>⟨hW t ht,?_⟩⟩
  have hiB := (hI3.mono_set (Ici_subset_Ici.mpr ht)).const_mul (Cc*B)
  have hh := setIntegral_mono_on (hcabs.mono_set (Ici_subset_Ici.mpr ht)) hiB measurableSet_Ici
    (fun s hs=>by
      have hst := ht.trans hs
      calc
        c s*|w s| ≤ (Cc*(koDensity F s)^3)*B :=
          mul_le_mul (hpos s hst).2.2.2.2 (hW s hst) (abs_nonneg _)
            (mul_nonneg hCc (pow_nonneg (koDensity_nonneg F s) _))
        _ = _ := by ring)
  rw [integral_const_mul] at hh
  exact (hρabs t ht).trans hh

end Brezis.RadialEnergy
