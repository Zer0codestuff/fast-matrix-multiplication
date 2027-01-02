import ScalarRadialVelocityBound

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators Interval
namespace Brezis.RadialEnergy

/-- Literal bounded convergence for scalar continuous functions on a
    finite interval; uniform pointwise bounds suffice. -/
theorem bounded_interval_limit (f : ℕ→ℝ→ℝ) (g : ℝ→ℝ) (a b C : ℝ)
    (hab : a≤b) (hC : 0≤C)
    (hf : ∀ j,ContinuousOn (f j) (Icc a b))
    (hbound : ∀ j x,x∈Icc a b→|f j x|≤C)
    (hlim : ∀ x∈Icc a b,Tendsto (fun j=>f j x) atTop (𝓝 (g x))) :
    Tendsto (fun j=>∫ x in a..b,f j x) atTop (𝓝 (∫ x in a..b,g x)) := by
  have hsub : uIoc a b⊆Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>C)
  · exact Filter.Eventually.of_forall (fun j=>((hf j).mono hsub).aestronglyMeasurable measurableSet_uIoc)
  · exact Filter.Eventually.of_forall (fun j=>ae_of_all _ (fun x hx=>by rw [Real.norm_eq_abs]; exact hbound j x (hsub hx)))
  · exact intervalIntegrable_const
  · exact ae_of_all _ (fun x hx=>hlim x (hsub hx))

theorem scalar_radial_flux_integral (v R : ℝ→ℝ) (m : ℕ) (a b : ℝ)
    (ha : 0<a) (hab : a≤b)
    (hR : ContinuousOn R (Icc a b))
    (h : ∀ t∈Icc a b,HasDerivAt v (R t-(m:ℝ)/t*v t) t) :
    ∀ x∈Icc a b,v x=(a^m*v a+∫ t in a..x,t^m*R t)/x^m := by
  intro x hx
  let P := fun t=>t^m*v t
  let W := fun t=>t^m*R t
  have hP : ∀ t∈Icc a x,HasDerivAt P (W t) t := fun t ht=>
    scalar_radial_flux_jet v R m t (ha.trans_le ht.1) (h t ⟨ht.1,ht.2.trans hx.2⟩)
  have hc : ContinuousOn W (Icc a x) :=
    (continuousOn_id.pow m).mul (hR.mono (Icc_subset_Icc le_rfl hx.2))
  have hi : IntervalIntegrable W volume a x := hc.intervalIntegrable_of_Icc hx.1
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>hP t (by rwa [uIcc_of_le hx.1] at ht)) hi
  change (∫ t in a..x,t^m*R t)=x^m*v x-a^m*v a at hh
  rw [hh]
  field_simp [pow_ne_zero _ (ha.trans_le hx.1).ne']
  ring

theorem scalar_deriv_integral (y v : ℝ→ℝ) (a b : ℝ)
    (hab : a≤b)
    (h : ∀ t∈Icc a b,HasDerivAt y (v t) t)
    (hc : ContinuousOn v (Icc a b)) :
    ∀ x∈Icc a b,y x=y a+∫ t in a..x,v t := by
  intro x hx
  have hvi : IntervalIntegrable v volume a x := (hc.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>h t (by rw [uIcc_of_le hx.1] at ht; exact ⟨ht.1,ht.2.trans hx.2⟩)) hvi
  linarith

end Brezis.RadialEnergy

