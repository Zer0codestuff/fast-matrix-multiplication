import RadialDampedIntegral

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

theorem koDensity_cubic_times_primitive (F : ℝ→ℝ) (s : ℝ) (hs : 0<F s) :
    (koDensity F s)^3*F s=koDensity F s := by
  unfold koDensity
  have hh := Real.sqrt_pos.mpr hs
  field_simp [hh.ne']
  nlinarith [Real.sq_sqrt hs.le]

/-- Integrate the actual inverse-radius difference derivative to its true
    zero terminal limit; all integrability follows from the KO tail. -/
theorem inverse_radius_tail_identity (F w ρ c : ℝ→ℝ) (T C M : ℝ)
    (hC : 0≤C) (hM : 0≤M)
    (hF : ∀ t≥T,0<F t) (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (hc : ContinuousOn c (Ici T)) (hw : ContinuousOn w (Ici T))
    (hcb : ∀ t≥T,0≤c t ∧ c t≤C*(koDensity F t)^3)
    (hwb : ∀ t≥T,|w t|≤M*F t)
    (hρ : ∀ t≥T,HasDerivAt ρ (-(c t*w t)) t)
    (hlim : Tendsto ρ atTop (𝓝 0)) :
    IntegrableOn (fun t=>c t*w t) (Ici T) volume ∧
      ∀ s≥T,ρ s=∫ t in Ici s,c t*w t := by
  have hci : IntegrableOn (fun t=>c t*w t) (Ici T) volume := by
    apply (hI.const_mul (C*M)).mono ((hc.mul hw).aestronglyMeasurable measurableSet_Ici)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    change ‖c t*w t‖≤‖C*M*koDensity F t‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hcb t ht).1,
      Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hC hM) (koDensity_nonneg F t))]
    calc
      _ ≤ C*(koDensity F t)^3*(M*F t) := mul_le_mul (hcb t ht).2 (hwb t ht)
        (abs_nonneg _) (mul_nonneg hC (pow_nonneg (koDensity_nonneg F t) _))
      _ = C*M*((koDensity F t)^3*F t) := by ring
      _ = _ := by rw [koDensity_cubic_times_primitive F t (hF t ht)]
  refine ⟨hci,?_⟩
  intro s hs
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht=>hρ t (hs.trans ht))
    ((hci.neg).mono_set (show Ioi s⊆Ici T from fun t ht=>hs.trans ht.le)) hlim
  change (∫ t in Ioi s,-(c t*w t))=0-ρ s at hh
  rw [integral_neg,zero_sub,neg_inj] at hh
  rw [integral_Ici_eq_integral_Ioi]
  exact hh.symm

theorem inverse_radius_tail_abs (w ρ c : ℝ→ℝ) (T : ℝ)
    (hi : IntegrableOn (fun t=>c t*w t) (Ici T) volume)
    (hc : ∀ t≥T,0≤c t) (he : ∀ s≥T,ρ s=∫ t in Ici s,c t*w t) :
    ∀ s≥T,|ρ s|≤∫ t in Ici s,c t*|w t| := by
  intro s hs
  rw [he s hs]
  have hh := norm_integral_le_integral_norm (μ:=volume.restrict (Ici s)) (fun t=>c t*w t)
  simp only [Real.norm_eq_abs] at hh
  have heq : (∫ t in Ici s,|c t*w t|)=∫ t in Ici s,c t*|w t| := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change |c t*w t|=c t*|w t|
    rw [abs_mul,abs_of_nonneg (hc t (hs.trans ht))]
  rwa [heq] at hh

end Brezis.RadialEnergy
