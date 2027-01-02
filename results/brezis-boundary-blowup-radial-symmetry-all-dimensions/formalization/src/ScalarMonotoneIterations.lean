import ScalarViscosityCompare

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

def scalarIntervalClamp (a b t : ℝ) : ℝ := max a (min b t)

theorem scalarIntervalClamp_eq (a b t : ℝ) (ht : t∈Icc a b) :
    scalarIntervalClamp a b t=t := by
  unfold scalarIntervalClamp
  rw [min_eq_right ht.2,max_eq_right ht.1]

theorem scalarIntervalClamp_mem (a b : ℝ) (hab : a≤b) (t : ℝ) :
    scalarIntervalClamp a b t∈Icc a b := by
  unfold scalarIntervalClamp
  exact ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem scalarIntervalClamp_continuous (a b : ℝ) : Continuous (scalarIntervalClamp a b) := by
  unfold scalarIntervalClamp
  fun_prop

theorem scalar_extension_continuous (a b : ℝ) (hab : a≤b) (z : ℝ→ℝ)
    (hz : ContinuousOn z (Icc a b)) : Continuous (fun t=>z (scalarIntervalClamp a b t)) :=
  hz.comp_continuous (scalarIntervalClamp_continuous a b) (scalarIntervalClamp_mem a b hab)

def scalarLinearRHS (f : ℝ→ℝ) (K a b : ℝ) (z : ℝ→ℝ) : ℝ→ℝ :=
  fun t=> f (z (scalarIntervalClamp a b t))-K*z (scalarIntervalClamp a b t)

theorem scalarLinearRHS_continuous (f : ℝ→ℝ) (K a b : ℝ) (hab : a≤b) (z : ℝ→ℝ)
    (hf : Continuous f) (hz : ContinuousOn z (Icc a b)) :
    Continuous (scalarLinearRHS f K a b z) := by
  let Z := fun t=>z (scalarIntervalClamp a b t)
  have hc := scalar_extension_continuous a b hab z hz
  exact (hf.comp hc).sub (continuous_const.mul hc)

theorem scalarLinearRHS_eq (f : ℝ→ℝ) (K a b : ℝ) (z : ℝ→ℝ) (t : ℝ) (ht : t∈Icc a b) :
    scalarLinearRHS f K a b z t=f (z t)-K*z t := by
  unfold scalarLinearRHS
  rw [scalarIntervalClamp_eq a b t ht]

/-- The actual monotone Dirichlet iteration for a bounded sub/super pair.
    This constructs the infinite sequence of raw linear solutions, not
    merely a priori comparison of a hypothetical nonlinear solution. -/
theorem scalar_monotone_dirichlet_iterates (A f ℓ U : ℝ→ℝ) (K a b L H B₀ B₁ : ℝ)
    (hab : a<b) (hK : 0<K) (hA : Continuous A) (hf : Continuous f)
    (hℓ : scalarSubsolution A f ℓ a b) (hU : scalarSupersolution A f U a b)
    (hbounds : ∀ t∈Icc a b,L≤ℓ t ∧ ℓ t≤U t ∧ U t≤H)
    (ha : ℓ a≤B₀ ∧ B₀≤U a) (hb : ℓ b≤B₁ ∧ B₁≤U b)
    (hanti : AntitoneOn (fun y=>f y-K*y) (Icc L H)) :
    ∃ (y v : ℕ→ℝ→ℝ),y 0=ℓ ∧
      (∀ j,ContinuousOn (y j) (Icc a b)) ∧
      (∀ j,∀ t∈Icc a b,ℓ t≤y j t ∧ y j t≤U t ∧ y j t≤y (j+1) t) ∧
      (∀ j,y (j+1) a=B₀ ∧ y (j+1) b=B₁ ∧
        ∀ t∈Icc a b,HasDerivAt (y (j+1)) (v j t) t ∧
          HasDerivAt (v j) (K*y (j+1) t-A t*v j t+f (y j t)-K*y j t) t) ∧
      (∀ W : ℝ→ℝ,scalarSupersolution A f W a b→
        (∀ t∈Icc a b,ℓ t≤W t ∧ W t≤U t)→
        B₀≤W a→B₁≤W b→∀ j t,t∈Icc a b→y j t≤W t) := by
  classical
  let S := Icc a b
  let X := {z : ℝ→ℝ // ContinuousOn z S}
  have hex : ∀ z : X,∃ (w v : ℝ→ℝ),w a=B₀ ∧ w b=B₁ ∧
      ∀ t∈S,HasDerivAt w (v t) t ∧
        HasDerivAt v (K*w t-A t*v t+scalarLinearRHS f K a b z.1 t) t :=
    fun z=>scalar_linear_dirichlet A (scalarLinearRHS f K a b z.1) K a b B₀ B₁ hab hK hA
      (scalarLinearRHS_continuous f K a b hab.le z.1 hf z.2)
  choose w v hw using hex
  let next : X→X := fun z=>⟨w z,fun t ht=>((hw z).2.2 t ht).1.continuousAt.continuousWithinAt⟩
  let z₀ : X := ⟨ℓ,hℓ.1⟩
  let Z : ℕ→X := fun j=>next^[j] z₀
  let y := fun j=>(Z j).1
  let V := fun j=>v (Z j)
  have hy0 : y 0=ℓ := rfl
  have hnext : ∀ j,y (j+1)=w (Z j) := by
    intro j
    simp [y,Z,Function.iterate_succ_apply',next]
  have hC : ∀ j,ContinuousOn (y j) S := fun j=>(Z j).2
  have hlinear : ∀ j,y (j+1) a=B₀ ∧ y (j+1) b=B₁ ∧
      ∀ t∈S,HasDerivAt (y (j+1)) (V j t) t ∧
        HasDerivAt (V j) (K*y (j+1) t-A t*V j t+scalarLinearRHS f K a b (y j) t) t := by
    intro j
    rw [hnext]
    exact hw (Z j)
  have hbet : ∀ j t,t∈S→ℓ t≤y j t ∧ y j t≤U t := by
    intro j
    induction j with
    | zero =>
      intro t ht
      rw [hy0]
      exact ⟨le_rfl,(hbounds t ht).2.1⟩
    | succ j ih =>
      have hRHS := scalarLinearRHS_continuous f K a b hab.le (y j) hf (hC j)
      have hlow : ∀ t∈Ioo a b,scalarLinearRHS f K a b (y j) t≤f (ℓ t)-K*ℓ t := by
        intro t ht
        have ht' := Ioo_subset_Icc_self ht
        rw [scalarLinearRHS_eq f K a b (y j) t ht']
        have hB := hbounds t ht'
        have h := ih t ht'
        exact hanti ⟨hB.1,hB.2.1.trans hB.2.2⟩ ⟨hB.1.trans h.1,h.2.trans hB.2.2⟩ h.1
      have hhi : ∀ t∈Ioo a b,f (U t)-K*U t≤scalarLinearRHS f K a b (y j) t := by
        intro t ht
        have ht' := Ioo_subset_Icc_self ht
        rw [scalarLinearRHS_eq f K a b (y j) t ht']
        have hB := hbounds t ht'
        have h := ih t ht'
        exact hanti ⟨hB.1.trans h.1,h.2.trans hB.2.2⟩ ⟨hB.1.trans hB.2.1,hB.2.2⟩ h.2
      have hlin := hlinear j
      refine fun t ht=>⟨subsolution_linear_compare A f ℓ _ _ _ K a b hab hK hA hRHS hℓ hlin.2.2
        (by rw [hlin.1]; exact ha.1) (by rw [hlin.2.1]; exact hb.1) hlow t ht,
        supersolution_linear_compare A f U _ _ _ K a b hab hK hA hRHS hU hlin.2.2
        (by rw [hlin.1]; exact ha.2) (by rw [hlin.2.1]; exact hb.2) hhi t ht⟩
  have hmon : ∀ j t,t∈S→y j t≤y (j+1) t := by
    intro j
    induction j with
    | zero =>
      intro t ht
      rw [hy0]
      exact (hbet 1 t ht).1
    | succ j ih =>
      have hR : ∀ t∈Ioo a b,scalarLinearRHS f K a b (y (j+1)) t≤scalarLinearRHS f K a b (y j) t := by
        intro t ht
        have ht' := Ioo_subset_Icc_self ht
        simp_rw [scalarLinearRHS_eq f K a b _ t ht']
        have hB := hbounds t ht'
        have h₀ := hbet j t ht'
        have h₁ := hbet (j+1) t ht'
        exact hanti ⟨hB.1.trans h₀.1,h₀.2.trans hB.2.2⟩
          ⟨hB.1.trans h₁.1,h₁.2.trans hB.2.2⟩ (ih t ht')
      exact scalar_linear_compare A (y (j+1)) (V j) (y (j+1+1)) (V (j+1)) _ _ K a b hab hK
        (by rw [(hlinear j).1,(hlinear (j+1)).1])
        (by rw [(hlinear j).2.1,(hlinear (j+1)).2.1])
        (hlinear j).2.2 (hlinear (j+1)).2.2 hR
  refine ⟨y,V,hy0,hC,fun j t ht=>⟨(hbet j t ht).1,(hbet j t ht).2,hmon j t ht⟩,?_,?_⟩
  · intro j
    refine ⟨(hlinear j).1,(hlinear j).2.1,?_⟩
    intro t ht
    have hh := (hlinear j).2.2 t ht
    rw [scalarLinearRHS_eq f K a b _ t ht] at hh
    refine ⟨hh.1,?_⟩
    convert hh.2 using 1
    ring
  · intro W hW hBW haW hbW j
    induction j with
    | zero =>
      intro t ht
      rw [hy0]
      exact (hBW t ht).1
    | succ j ih =>
      have hhi : ∀ t∈Ioo a b,f (W t)-K*W t≤scalarLinearRHS f K a b (y j) t := by
        intro t ht
        have ht' := Ioo_subset_Icc_self ht
        rw [scalarLinearRHS_eq f K a b _ t ht']
        have hB := hbounds t ht'
        have h := hbet j t ht'
        have hWb := hBW t ht'
        exact hanti ⟨hB.1.trans h.1,h.2.trans hB.2.2⟩
          ⟨hB.1.trans hWb.1,hWb.2.trans hB.2.2⟩ (ih t ht')
      have hlin := hlinear j
      have hgc := scalarLinearRHS_continuous f K a b hab.le (y j) hf (hC j)
      exact supersolution_linear_compare A f W _ _ _ K a b hab hK hA hgc hW hlin.2.2
        (by rw [hlin.1]; exact haW) (by rw [hlin.2.1]; exact hbW) hhi

end Brezis.RadialEnergy

