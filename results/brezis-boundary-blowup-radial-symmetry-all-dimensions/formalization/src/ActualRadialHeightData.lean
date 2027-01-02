import RadialInverseComparison

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

/-- All the actual radial height comparison data needed for the final
    good-annulus construction. The fields state proved conclusions,
    not additional hypotheses on the original solution. -/
structure RadialHeightData (F : ℝ→ℝ) (y v R p : ℝ→ℝ) (a S : ℝ) : Prop where
  increasing : StrictMonoOn y (Ioo a 1)
  positive : ∀ t∈Ioo a 1,0<v t
  derivative : ∀ t∈Ioo a 1,HasDerivAt y (v t) t
  large : Tendsto y (𝓝[<] (1:ℝ)) atTop
  inverse : ∀ s≥S,R s∈Ioo a 1 ∧ y (R s)=s ∧ p s=v (R s) ∧
    HasDerivAt R ((p s)⁻¹) s
  radiusLimit : Tendsto R atTop (𝓝 (1:ℝ))
  speedBounds : ∀ s≥S,Real.sqrt (F s)≤p s ∧ p s≤2*Real.sqrt (F s)
  speedRatio : Tendsto (fun s=>p s/Real.sqrt (2*F s)) atTop (𝓝 1)

/-- Full original radial squeeze plus rigorous quantitative inverse-radius
    comparison and asymptotically exact speeds. -/
theorem actual_radial_height_data (n : ℕ) (hn : 2≤n) (F f : ℝ→ℝ) (u : E n→ℝ)
    (hf : ContDiff ℝ 1 f) (hKO : KellerOsserman f F) (hu : LargeSolution f u) :
    ∃ (a S C : ℝ) (Y V Z W R₁ R₂ p₁ p₂ : ℝ→ℝ),0<a ∧ a<1 ∧ 0≤C ∧
      RadialHeightData F Y V R₁ p₁ a S ∧ RadialHeightData F Z W R₂ p₂ a S ∧
      (∀ s≥S,0<F s ∧ |R₁ s-R₂ s|≤C*RadialEnergy.koCubicTail F s) ∧
      (∀ x : E n,‖x‖∈Ioo a 1→Y ‖x‖≤u x∧u x≤Z ‖x‖) := by
  obtain ⟨a,ha,ha1,Y,V,Z,W,hjet,hsqueeze,hYlim,hZlim⟩ := actual_radial_collar n hn F f u hf hKO hu
  obtain ⟨hF,T,hpos,hI⟩ := hKO
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t=>(hF t).continuousAt
  have hFm : MonotoneOn F (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T) hFc.continuousOn
    · intro t ht
      exact (hF t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF t).deriv]
      exact (hpos t (interior_subset ht)).1
  have hFp : ∀ t≥T,0<F t := fun t ht=>(hpos t ht).2
  have hI' := RadialEnergy.koDensity_integrable_Ici F T hI
  let m := n-1
  obtain ⟨b₁,S₁,R₁,p₁,g₁,hb₁,hb₁d,hS₁,h₁,hR₁m,hYm,hVpos,hR₁lim⟩ :=
    RadialEnergy.radial_height_profile F f Y V m T a 1 ha ha1 hF (fun t ht=>(hpos t ht).1)
      (fun t ht=>⟨(hjet t ht).1,(hjet t ht).2.1⟩) hYlim
  obtain ⟨b₂,S₂,R₂,p₂,g₂,hb₂,hb₂d,hS₂,h₂,hR₂m,hZm,hWpos,hR₂lim⟩ :=
    RadialEnergy.radial_height_profile F f Z W m T a 1 ha ha1 hF (fun t ht=>(hpos t ht).1)
      (fun t ht=>⟨(hjet t ht).2.2.1,(hjet t ht).2.2.2⟩) hZlim
  let b := min b₁ b₂
  let S := max S₁ S₂
  have hb : 0<b := lt_min (ha.trans hb₁) (ha.trans hb₂)
  have hTS : T≤S := hS₁.le.trans (le_max_left _ _)
  have h1 : ∀ s≥S,b<R₁ s ∧ 0<p₁ s ∧ g₁ s=F s-(p₁ s)^2/2 ∧
    HasDerivAt R₁ ((p₁ s)⁻¹) s ∧ HasDerivAt g₁ ((m:ℝ)/R₁ s*p₁ s) s := by
    intro s hs
    have hh := h₁ s ((le_max_left S₁ S₂).trans hs)
    exact ⟨(min_le_left _ _).trans_lt hh.1.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  have h2 : ∀ s≥S,b<R₂ s ∧ 0<p₂ s ∧ g₂ s=F s-(p₂ s)^2/2 ∧
    HasDerivAt R₂ ((p₂ s)⁻¹) s ∧ HasDerivAt g₂ ((m:ℝ)/R₂ s*p₂ s) s := by
    intro s hs
    have hh := h₂ s ((le_max_right S₁ S₂).trans hs)
    exact ⟨(min_le_right _ _).trans_lt hh.1.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  obtain ⟨C,hC,A,hAS,hcomp⟩ := RadialEnergy.inverse_radial_profiles_compare F R₁ R₂ p₁ p₂ g₁ g₂ m
    T S b 1 hb hTS hFc hFm hFp hI' h1 h2 hR₁lim hR₂lim
  have hg1 := RadialEnergy.inverse_height_deficit_small F R₁ p₁ g₁ m T S b hb hTS hFc hFm hFp hI'
    (fun s hs=>⟨(h1 s hs).1,(h1 s hs).2.1,(h1 s hs).2.2.1,(h1 s hs).2.2.2.2⟩)
  have hg2 := RadialEnergy.inverse_height_deficit_small F R₂ p₂ g₂ m T S b hb hTS hFc hFm hFp hI'
    (fun s hs=>⟨(h2 s hs).1,(h2 s hs).2.1,(h2 s hs).2.2.1,(h2 s hs).2.2.2.2⟩)
  have hp1lim := RadialEnergy.inverse_speed_ratio F p₁ g₁ S
    (fun s hs=>⟨hFp s (hTS.trans hs),(h1 s hs).2.1,(h1 s hs).2.2.1⟩) hg1
  have hp2lim := RadialEnergy.inverse_speed_ratio F p₂ g₂ S
    (fun s hs=>⟨hFp s (hTS.trans hs),(h2 s hs).2.1,(h2 s hs).2.2.1⟩) hg2
  let b' := max b₁ b₂
  have hb'a : a<b' := hb₁.trans_le (le_max_left _ _)
  have hb' : b'<1 := max_lt hb₁d hb₂d
  have hb'0 : 0<b' := ha.trans hb'a
  obtain ⟨A',hA'⟩ := eventually_atTop.mp ((eventually_ge_atTop A).and
    ((hR₁lim.eventually_const_lt hb').and ((hR₂lim.eventually_const_lt hb').and
      ((hg1 (1/2) (by norm_num)).and (hg2 (1/2) (by norm_num))))))
  have hAS' : A≤A' := (hA' A' le_rfl).1
  have hS' := hAS.trans hAS'
  have hb'1 : Ioo b' 1⊆Ioo b₁ 1 := fun t ht=>⟨(le_max_left _ _).trans_lt ht.1,ht.2⟩
  have hb'2 : Ioo b' 1⊆Ioo b₂ 1 := fun t ht=>⟨(le_max_right _ _).trans_lt ht.1,ht.2⟩
  have hb'a' : Ioo b' 1⊆Ioo a 1 := fun t ht=>⟨hb'a.trans ht.1,ht.2⟩
  refine ⟨b',A',C,Y,V,Z,W,R₁,R₂,p₁,p₂,hb'0,hb',hC,?_,?_,?_,
    fun x hx=>hsqueeze x (hb'a' hx)⟩
  · refine ⟨hYm.mono hb'1,fun t ht=>hVpos t (hb'1 ht),
      fun t ht=>(hjet t (hb'a' ht)).1,hYlim,?_,hR₁lim,?_,hp1lim⟩
    · intro s hs
      have hh := h₁ s ((le_max_left S₁ S₂).trans (hS'.trans hs))
      exact ⟨⟨(hA' s hs).2.1,hh.1.2⟩,hh.2.1,hh.2.2.1,hh.2.2.2.2.2.1⟩
    · intro s hs
      have hh := h1 s (hS'.trans hs)
      exact RadialEnergy.speed_comparable_from_deficit (F s) (p₁ s) (g₁ s)
        (hFp s (hTS.trans (hS'.trans hs))) hh.2.1 hh.2.2.1 (by linarith [(hA' s hs).2.2.2.1])
  · refine ⟨hZm.mono hb'2,fun t ht=>hWpos t (hb'2 ht),
      fun t ht=>(hjet t (hb'a' ht)).2.2.1,hZlim,?_,hR₂lim,?_,hp2lim⟩
    · intro s hs
      have hh := h₂ s ((le_max_right S₁ S₂).trans (hS'.trans hs))
      exact ⟨⟨(hA' s hs).2.2.1,hh.1.2⟩,hh.2.1,hh.2.2.1,hh.2.2.2.2.2.1⟩
    · intro s hs
      have hh := h2 s (hS'.trans hs)
      exact RadialEnergy.speed_comparable_from_deficit (F s) (p₂ s) (g₂ s)
        (hFp s (hTS.trans (hS'.trans hs))) hh.2.1 hh.2.2.1 (by linarith [(hA' s hs).2.2.2.2])
  · intro s hs
    exact ⟨hFp s (hTS.trans (hS'.trans hs)),hcomp s (hAS'.trans hs)⟩

end Brezis
