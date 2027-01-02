import RadialIntegralLimit
import Mathlib.Topology.Order.MonotoneConvergence

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators NNReal
namespace Brezis.RadialEnergy

/-- Fixed-interval limiting lemma for true radial solution jets with
    bounded velocities and convergent sources. A single initial velocity
    subsequence and two literal bounded-convergence passages construct
    the classical limiting radial solution. -/
theorem radial_fixed_interval_limit (y v g : ℕ→ℝ→ℝ) (Y G : ℝ→ℝ)
    (m : ℕ) (a b B₀ B₁ D C : ℝ) (ha : 0<a) (hab : a<b)
    (hD : 0≤D) (hC : 0≤C)
    (hG : Continuous G)
    (hy : ∀ j,y j a=B₀ ∧ y j b=B₁)
    (hjet : ∀ j t,t∈Icc a b→HasDerivAt (y j) (v j t) t ∧
      HasDerivAt (v j) (g j t-(m:ℝ)/t*v j t) t)
    (hgc : ∀ j,ContinuousOn (g j) (Icc a b))
    (hgb : ∀ j t,t∈Icc a b→|g j t|≤D)
    (hvb : ∀ j t,t∈Icc a b→|v j t|≤C)
    (hyl : ∀ t∈Icc a b,Tendsto (fun j=>y j t) atTop (𝓝 (Y t)))
    (hgl : ∀ t∈Icc a b,Tendsto (fun j=>g j t) atTop (𝓝 (G t))) :
    ∃ U V : ℝ→ℝ,U a=B₀ ∧ U b=B₁ ∧
      (∀ t∈Icc a b,U t=Y t) ∧
      (∀ t∈Icc a b,HasDerivAt U (V t) t ∧
        HasDerivAt V (G t-(m:ℝ)/t*V t) t) := by
  let S := Icc a b
  have hb : 0<b := ha.trans hab
  have haS : a∈S := ⟨le_rfl,hab.le⟩
  have hbS : b∈S := ⟨hab.le,le_rfl⟩
  have hYa : Y a=B₀ := tendsto_nhds_unique (hyl a haS)
    (tendsto_const_nhds.congr (fun j=>(hy j).1.symm))
  have hYb : Y b=B₁ := tendsto_nhds_unique (hyl b hbS)
    (tendsto_const_nhds.congr (fun j=>(hy j).2.symm))
  have hcompact : ∀ j,v j a∈Icc (-C) C := fun j=>abs_le.mp (hvb j a haS)
  obtain ⟨q,hq,φ,hφ,hφq⟩ := isCompact_Icc.tendsto_subseq hcompact
  have hφlim : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let V := fun t=>(a^m*q+∫ s in a..t,s^m*G s)/t^m
  have hVlim : ∀ t∈S,Tendsto (fun j=>v (φ j) t) atTop (𝓝 (V t)) := by
    intro t ht
    let W := fun j s=>s^m*g (φ j) s
    have hWc : ∀ j,ContinuousOn (W j) (Icc a t) :=
      fun j=>(continuousOn_id.pow m).mul ((hgc (φ j)).mono (Icc_subset_Icc le_rfl ht.2))
    have hWb : ∀ j s,s∈Icc a t→|W j s|≤b^m*D := by
      intro j s hs
      unfold W
      rw [abs_mul,abs_of_nonneg (pow_nonneg (ha.le.trans hs.1) _)]
      exact mul_le_mul (pow_le_pow_left₀ (ha.le.trans hs.1) (hs.2.trans ht.2) _)
        (hgb (φ j) s ⟨hs.1,hs.2.trans ht.2⟩) (abs_nonneg _) (pow_nonneg hb.le _)
    have hWl : ∀ s∈Icc a t,Tendsto (fun j=>W j s) atTop (𝓝 (s^m*G s)) := by
      intro s hs
      exact tendsto_const_nhds.mul ((hgl s ⟨hs.1,hs.2.trans ht.2⟩).comp hφlim)
    have hI := bounded_interval_limit W (fun s=>s^m*G s) a t (b^m*D) ht.1 (by positivity) hWc hWb hWl
    have hlim : Tendsto (fun j=>(a^m*v (φ j) a+∫ s in a..t,W j s)/t^m) atTop (𝓝 (V t)) :=
      ((tendsto_const_nhds.mul hφq).add hI).div_const _
    refine hlim.congr ?_
    intro j
    exact (scalar_radial_flux_integral (v (φ j)) (g (φ j)) m a b ha hab.le
      (hgc (φ j)) (fun s hs=>(hjet (φ j) s hs).2) t ht).symm
  have hVb : ∀ t∈S,|V t|≤C := by
    intro t ht
    exact le_of_tendsto ((continuous_abs.tendsto _).comp (hVlim t ht))
      (Filter.Eventually.of_forall (fun j=>hvb (φ j) t ht))
  have hVderiv : ∀ t>0,HasDerivAt V (G t-(m:ℝ)/t*V t) t := by
    intro t ht
    let P := fun t=>a^m*q+∫ s in a..t,s^m*G s
    have hc : Continuous (fun s=>s^m*G s) := (continuous_id.pow m).mul hG
    have hp : HasDerivAt P (t^m*G t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
    have hpow := (hasDerivAt_id t).fun_pow m
    have hh := hp.div hpow (pow_ne_zero _ ht.ne')
    change HasDerivAt V _ t at hh
    convert hh using 1
    cases m with
    | zero => simp [V,P]
    | succ m =>
      simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ,id_eq,mul_one]
      unfold V P
      field_simp [ht.ne',pow_ne_zero _ ht.ne'] <;> ring
  have hVc : ContinuousOn V (Ioi 0) := fun t ht=>(hVderiv t ht).continuousAt.continuousWithinAt
  let U := fun t=>B₀+∫ s in a..t,V s
  have hUderiv : ∀ t∈S,HasDerivAt U (V t) t := by
    intro t ht
    have htpos : 0<t := ha.trans_le ht.1
    have hsub : Icc a t⊆Ioi 0 := fun x hx=>ha.trans_le hx.1
    have hVi : IntervalIntegrable V volume a t :=
      (hVc.mono hsub).intervalIntegrable_of_Icc ht.1
    have hVct : ContinuousAt V t := (hVderiv t htpos).continuousAt
    have hVmeas : StronglyMeasurableAtFilter V (𝓝 t) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hVc t htpos
    exact (intervalIntegral.integral_hasDerivAt_right hVi hVmeas hVct).const_add _
  have hUY : ∀ t∈S,U t=Y t := by
    intro t ht
    have hVcj : ∀ j,ContinuousOn (v (φ j)) (Icc a t) :=
      fun j s hs=>(hjet (φ j) s ⟨hs.1,hs.2.trans ht.2⟩).2.continuousAt.continuousWithinAt
    have hI := bounded_interval_limit (fun j=>v (φ j)) V a t C ht.1 hC hVcj
      (fun j x hx=>hvb (φ j) x ⟨hx.1,hx.2.trans ht.2⟩)
      (fun x hx=>hVlim x ⟨hx.1,hx.2.trans ht.2⟩)
    have hh : Tendsto (fun j=>B₀+∫ s in a..t,v (φ j) s) atTop (𝓝 (U t)) := tendsto_const_nhds.add hI
    have hEq : ∀ j,y (φ j) t=B₀+∫ s in a..t,v (φ j) s := by
      intro j
      have hh := scalar_deriv_integral (y (φ j)) (v (φ j)) a b hab.le
        (fun s hs=>(hjet (φ j) s hs).1)
        (fun s hs=>(hjet (φ j) s hs).2.continuousAt.continuousWithinAt) t ht
      rwa [(hy (φ j)).1] at hh
    exact tendsto_nhds_unique (hh.congr (fun j=>(hEq j).symm)) ((hyl t ht).comp hφlim)
  exact ⟨U,V,(hUY a haS).trans hYa,(hUY b hbS).trans hYb,hUY,fun t ht=>
    ⟨hUderiv t ht,hVderiv t (ha.trans_le ht.1)⟩⟩

end Brezis.RadialEnergy

