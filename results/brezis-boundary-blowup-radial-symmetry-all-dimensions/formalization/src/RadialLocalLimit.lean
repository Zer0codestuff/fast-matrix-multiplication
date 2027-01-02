import RadialPairSubsequence

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators Interval
namespace Brezis.RadialEnergy

/-- Actual limiting radial equation on every compact subinterval of an
    open collar, including both derivatives. The proof uses local pair
    compactness and two genuine dominated-convergence passages. -/
theorem radial_local_limit (f : ℝ→ℝ) (m : ℕ) (a d : ℝ)
    (ha : 0<a) (had : a<d) (hfc : Continuous f) (y v : ℕ→ℝ→ℝ)
    (hjet : ∀ l r,a < l → r < d → ∀ᶠ j in atTop,∀ t∈Icc l r,
      HasDerivAt (y j) (v j t) t ∧ HasDerivAt (v j) (f (y j t)-(m:ℝ)/t*v j t) t)
    (hbound : ∀ l r,a < l → r < d → ∃ C≥0,∀ᶠ j in atTop,∀ t∈Icc l r,|y j t|≤C) :
    ∃ (φ : ℕ→ℕ) (Y V : ℝ→ℝ),StrictMono φ ∧
      (∀ t∈Ioo a d,Tendsto (fun j=>y (φ j) t) atTop (𝓝 (Y t)) ∧
        Tendsto (fun j=>v (φ j) t) atTop (𝓝 (V t))) ∧
      (∀ t∈Ioo a d,HasDerivAt Y (V t) t ∧
        HasDerivAt V (f (Y t)-(m:ℝ)/t*V t) t) := by
  let p := fun j t=>(y j t,v j t)
  have hp := radial_pair_local_bounds f m a d ha y v hfc hjet hbound
  obtain ⟨φ,P,hφ,hP,hPc⟩ := local_pair_subsequence p a d had hp
  let Y : ℝ→ℝ := fun t=>(P t).1
  let V : ℝ→ℝ := fun t=>(P t).2
  have hY : ∀ t∈Ioo a d,Tendsto (fun j=>y (φ j) t) atTop (𝓝 (Y t)) :=
    fun t ht=>(continuous_fst.tendsto _).comp (hP t ht)
  have hV : ∀ t∈Ioo a d,Tendsto (fun j=>v (φ j) t) atTop (𝓝 (V t)) :=
    fun t ht=>(continuous_snd.tendsto _).comp (hP t ht)
  have hYc : ContinuousOn Y (Ioo a d) := hPc.fst
  have hVc : ContinuousOn V (Ioo a d) := hPc.snd
  refine ⟨φ,Y,V,hφ,fun t ht=>⟨hY t ht,hV t ht⟩,?_⟩
  intro t ht
  let l := (a+t)/2
  let r := (t+d)/2
  have hl : a<l := by dsimp [l]; linarith [ht.1]
  have hr : r<d := by dsimp [r]; linarith [ht.2]
  have hlt : l<t := by dsimp [l]; linarith [ht.1]
  have htr : t<r := by dsimp [r]; linarith [ht.2]
  have hl0 := ha.trans hl
  have hsub : Icc l r⊆Ioo a d := fun s hs=>⟨hl.trans_le hs.1,hs.2.trans_lt hr⟩
  obtain ⟨C,hC,K,hK,hlocal⟩ := hp l r hl (hlt.trans htr) hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually
    (hlocal.and (hjet l r hl hr)))
  let ψ := fun j=>φ (j+N)
  have hψ : Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have htail : ∀ j, (∀ s∈Icc l r,‖p (ψ j) s‖≤C) ∧
    (∀ s∈Icc l r,HasDerivAt (y (ψ j)) (v (ψ j) s) s ∧
      HasDerivAt (v (ψ j)) (f (y (ψ j) s)-(m:ℝ)/s*v (ψ j) s) s) :=
    fun j=>⟨(hN (j+N) (by omega)).1.1,(hN (j+N) (by omega)).2⟩
  have hyb : ∀ j s,s∈Icc l r→|y (ψ j) s|≤C := by
    intro j s hs
    have hh := (htail j).1 s hs
    change ‖(y (ψ j) s,v (ψ j) s)‖≤C at hh
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hh
    exact hh.1
  have hvb : ∀ j s,s∈Icc l r→|v (ψ j) s|≤C := by
    intro j s hs
    have hh := (htail j).1 s hs
    change ‖(y (ψ j) s,v (ψ j) s)‖≤C at hh
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hh
    exact hh.2
  have hyc : ∀ j,ContinuousOn (y (ψ j)) (Icc l r) := fun j s hs=>
    ((htail j).2 s hs).1.continuousAt.continuousWithinAt
  have hvc : ∀ j,ContinuousOn (v (ψ j)) (Icc l r) := fun j s hs=>
    ((htail j).2 s hs).2.continuousAt.continuousWithinAt
  let G := fun s=>f (Y s)-(m:ℝ)/s*V s
  let g := fun j s=>f (y (ψ j) s)-(m:ℝ)/s*v (ψ j) s
  have hcoef : ContinuousOn (fun s : ℝ=>(m:ℝ)/s) (Icc l r) :=
    continuousOn_const.div continuousOn_id (fun s hs=>(hl0.trans_le hs.1).ne')
  have hgc : ∀ j,ContinuousOn (g j) (Icc l r) :=
    fun j=>(hfc.comp_continuousOn (hyc j)).sub (hcoef.mul (hvc j))
  have hGc : ContinuousOn G (Icc l r) :=
    (hfc.comp_continuousOn (hYc.mono hsub)).sub (hcoef.mul (hVc.mono hsub))
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image
    (hfc.abs.continuousOn : ContinuousOn (fun s=>|f s|) (Icc (-C) C))
  let D' := max D 0+(m:ℝ)/l*C
  have hD' : 0≤D' := by dsimp [D']; positivity
  have hgb : ∀ j s,s∈Icc l r→|g j s|≤D' := by
    intro j s hs
    have hs0 := hl0.trans_le hs.1
    have hh := abs_sub (f (y (ψ j) s)) ((m:ℝ)/s*v (ψ j) s)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(m:ℝ)/s)] at hh
    exact hh.trans (add_le_add
      ((hD (mem_image_of_mem _ (abs_le.mp (hyb j s hs)))).trans (le_max_left _ _))
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hl0 hs.1) (hvb j s hs)
        (abs_nonneg _) (by positivity)))
  have hyL : ∀ s∈Icc l r,Tendsto (fun j=>y (ψ j) s) atTop (𝓝 (Y s)) := by
    intro s hs
    exact (hY s (hsub hs)).comp (tendsto_add_atTop_nat N)
  have hvL : ∀ s∈Icc l r,Tendsto (fun j=>v (ψ j) s) atTop (𝓝 (V s)) := by
    intro s hs
    exact (hV s (hsub hs)).comp (tendsto_add_atTop_nat N)
  have hgL : ∀ s∈Icc l r,Tendsto (fun j=>g j s) atTop (𝓝 (G s)) := by
    intro s hs
    exact ((hfc.tendsto _).comp (hyL s hs)).sub (tendsto_const_nhds.mul (hvL s hs))
  have hEq : ∀ s∈Icc l r,Y s=Y l+∫ x in l..s,V x := by
    intro s hs
    have hh := bounded_interval_limit (fun j=>v (ψ j)) V l s C hs.1 hC
      (fun j=>(hvc j).mono (Icc_subset_Icc le_rfl hs.2))
      (fun j x hx=>hvb j x ⟨hx.1,hx.2.trans hs.2⟩)
      (fun x hx=>hvL x ⟨hx.1,hx.2.trans hs.2⟩)
    have hlim := (hyL l ⟨le_rfl,(hlt.trans htr).le⟩).add hh
    have he := hlim.congr (fun j=> (scalar_deriv_integral (y (ψ j)) (v (ψ j)) l r
      (hlt.trans htr).le (fun x hx=>((htail j).2 x hx).1) (hvc j) s hs).symm)
    exact tendsto_nhds_unique (hyL s hs) he
  have hEqV : ∀ s∈Icc l r,V s=V l+∫ x in l..s,G x := by
    intro s hs
    have hh := bounded_interval_limit g G l s D' hs.1 hD'
      (fun j=>(hgc j).mono (Icc_subset_Icc le_rfl hs.2))
      (fun j x hx=>hgb j x ⟨hx.1,hx.2.trans hs.2⟩)
      (fun x hx=>hgL x ⟨hx.1,hx.2.trans hs.2⟩)
    have hlim := (hvL l ⟨le_rfl,(hlt.trans htr).le⟩).add hh
    have he := hlim.congr (fun j=> (scalar_deriv_integral (v (ψ j)) (g j) l r
      (hlt.trans htr).le (fun x hx=>((htail j).2 x hx).2) (hgc j) s hs).symm)
    exact tendsto_nhds_unique (hvL s hs) he
  have htI : t∈Icc l r := ⟨hlt.le,htr.le⟩
  have htN : Icc l r∈𝓝 t := Icc_mem_nhds hlt htr
  have hvint := ((hVc.mono (show Icc l t⊆Ioo a d from fun x hx=>hsub ⟨hx.1,hx.2.trans htr.le⟩)).intervalIntegrable_of_Icc (μ:=volume) hlt.le)
  have hgint := ((hGc.mono (Icc_subset_Icc le_rfl htr.le)).intervalIntegrable_of_Icc (μ:=volume) hlt.le)
  have hvct : ContinuousAt V t := (hVc t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hgct : ContinuousAt G t := (hGc t htI).continuousAt htN
  have hvmeas := (hVc.mono hsub).aestronglyMeasurable (μ:=volume) measurableSet_Icc
  have hgmeas := hGc.aestronglyMeasurable (μ:=volume) measurableSet_Icc
  -- Strong measurability at t follows from continuous restrictions on a neighborhood.
  have hvsm : StronglyMeasurableAtFilter V (𝓝 t) volume :=
     AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hvmeas htN
  have hgsm : StronglyMeasurableAtFilter G (𝓝 t) volume :=
     AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hgmeas htN
  exact ⟨((intervalIntegral.integral_hasDerivAt_right hvint hvsm hvct).const_add (Y l)).congr_of_eventuallyEq
      (mem_of_superset htN hEq),
    ((intervalIntegral.integral_hasDerivAt_right hgint hgsm hgct).const_add (V l)).congr_of_eventuallyEq
      (mem_of_superset htN hEqV)⟩

end Brezis.RadialEnergy
