import RadialLowerBlowup

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- The actual radial large-solution squeeze on a positive open collar,
    from arbitrary minimum and maximum viscosity envelopes. -/
theorem radial_collar_squeeze (F f L U : ℝ→ℝ) (m : ℕ) (T a d : ℝ)
    (ha : 0<a) (had : a<d) (hfc : ContDiff ℝ 1 f)
    (hF : ∀ t,HasDerivAt F (f t) t) (hfn : ∀ t,0≤f t) (hf0 : f T=0)
    (hpos : ∀ t≥T+1,0<F t) (hI : IntegrableOn (koDensity F) (Ici (T+1)) volume)
    (hLU : ∀ t∈Ico a d,T≤L t ∧ L t≤U t)
    (hLcts : ContinuousOn L (Ico a d)) (hUcts : ContinuousOn U (Ico a d))
    (hL : ∀ b∈Ioo a d,scalarSupersolution (radialCoefficient m a) f L a b)
    (hU : ∀ b∈Ioo a d,scalarSubsolution (radialCoefficient m a) f U a b)
    (hLlim : Tendsto L (𝓝[<] d) atTop) :
    ∃ (Y V Z W : ℝ→ℝ),
      (∀ t∈Ioo a d,T≤Y t ∧ Y t≤L t ∧ U t≤Z t ∧
        HasDerivAt Y (V t) t ∧ HasDerivAt V (f (Y t)-(m:ℝ)/t*V t) t ∧
        HasDerivAt Z (W t) t ∧ HasDerivAt W (f (Z t)-(m:ℝ)/t*W t) t) ∧
      Tendsto Y (𝓝[<] d) atTop ∧ Tendsto Z (𝓝[<] d) atTop := by
  let B : ℕ→ℝ := fun j=>d-(d-a)/((j:ℝ)+2)
  have hB : ∀ j,B j∈Ioo a d := by
    intro j
    have hden : 0<(j:ℝ)+2 := by positivity
    have hdiff : 0<d-a := sub_pos.mpr had
    have hlt : (d-a)/((j:ℝ)+2)<d-a := by
      apply (div_lt_iff₀ hden).mpr
      nlinarith
    exact ⟨by dsimp [B]; linarith,sub_lt_self _ (div_pos hdiff hden)⟩
  have hBlim : Tendsto B atTop (𝓝 d) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun j : ℕ=>1/((j:ℝ)+2)) atTop (𝓝 0) := by
      convert h using 1
      funext j
      push_cast
      congr 1
      push_cast; ring
    have hh := (show Tendsto (fun _ : ℕ=>d) atTop (𝓝 d) from tendsto_const_nhds).sub (h'.const_mul (d-a))
    simpa only [B,div_eq_mul_inv,one_mul,mul_zero,sub_zero] using hh
  have hBL : Tendsto (fun j=>L (B j)) atTop atTop :=
    hLlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hBlim
      (Filter.Eventually.of_forall fun j=>(hB j).2))
  have hs : ∀ j,∃ (H : ℝ) (y v z w : ℝ→ℝ),y a=T ∧ y (B j)=L (B j) ∧ z a=U a ∧ z (B j)=H ∧
      (∀ t∈Icc a (B j),T≤y t ∧ y t≤L t ∧
        HasDerivAt y (v t) t ∧ HasDerivAt v (f (y t)-(m:ℝ)/t*v t) t) ∧
      (∀ t∈Icc a (B j),U t≤z t ∧ z t≤H ∧
        HasDerivAt z (w t) t ∧ HasDerivAt w (f (z t)-(m:ℝ)/t*w t) t) ∧
      (∀ W : ℝ→ℝ,scalarSupersolution (radialCoefficient m a) f W a (B j)→
        (∀ t∈Icc a (B j),U t≤W t ∧ W t≤H)→
        z a≤W a→z (B j)≤W (B j)→∀ t∈Icc a (B j),z t≤W t) :=
    fun j=>radial_collar_finite_solutions f L U m T a (B j) ha (hB j).1 hfc hfn hf0
      (hL _ (hB j)) (hU _ (hB j)) (fun t ht=>hLU t ⟨ht.1,ht.2.trans_lt (hB j).2⟩)
  choose H y v z w hh using hs
  have hyjets : ∀ l r,a < l → r < d → ∀ᶠ j in atTop,∀ t∈Icc l r,
      HasDerivAt (y j) (v j t) t ∧ HasDerivAt (v j) (f (y j t)-(m:ℝ)/t*v j t) t := by
    intro l r hl hr
    filter_upwards [hBlim.eventually_const_lt hr] with j hj
    intro t ht
    exact ((hh j).2.2.2.2.1 t ⟨hl.le.trans ht.1,ht.2.trans hj.le⟩).2.2
  have hzjets : ∀ l r,a < l → r < d → ∀ᶠ j in atTop,∀ t∈Icc l r,
      HasDerivAt (z j) (w j t) t ∧ HasDerivAt (w j) (f (z j t)-(m:ℝ)/t*w j t) t := by
    intro l r hl hr
    filter_upwards [hBlim.eventually_const_lt hr] with j hj
    intro t ht
    exact ((hh j).2.2.2.2.2.1 t ⟨hl.le.trans ht.1,ht.2.trans hj.le⟩).2.2
  have hyb : ∀ l r,a < l → r < d → ∃ C≥0,∀ᶠ j in atTop,∀ t∈Icc l r,|y j t|≤C := by
    intro l r hl hr
    obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image
      (hLcts.mono (show Icc l r⊆Ico a d from fun t ht=>⟨hl.le.trans ht.1,ht.2.trans_lt hr⟩))
    let C := max |D| |T|
    refine ⟨C,(abs_nonneg D).trans (le_max_left _ _),?_⟩
    filter_upwards [hBlim.eventually_const_lt hr] with j hj
    intro t ht
    have hs := (hh j).2.2.2.2.1 t ⟨hl.le.trans ht.1,ht.2.trans hj.le⟩
    rw [abs_le]
    constructor
    · have hTC : |T|≤C := le_max_right _ _
      linarith [hs.1,neg_abs_le T]
    · exact hs.2.1.trans ((hD (mem_image_of_mem _ ht)).trans ((le_abs_self D).trans (le_max_left _ _)))
  have hzm : ∀ j t,t∈Icc a (B j)→U t≤z j t ∧ z j t≤H j ∧ H j≤H j ∧
      HasDerivAt (z j) (w j t) t ∧ HasDerivAt (w j) (f (z j t)-(m:ℝ)/t*w j t) t := by
    intro j t ht
    have hs := (hh j).2.2.2.2.2.1 t ht
    exact ⟨hs.1,hs.2.1,le_rfl,hs.2.2⟩
  have hzb := radial_minimal_compact_bound F f U m (T+1) a d ha had hfc.continuous hF
    ((radial_primitive_monotonic F f hF hfn).monotoneOn _) hpos (fun t _=>hfn t) hI
    (hUcts.mono Ioo_subset_Ico_self) B H (fun j _=>H j) z w hBlim hzm
    (fun j=> (hh j).2.2.2.2.2.2)
  obtain ⟨φ,Y,V,hφ,hY,hYjet⟩ := radial_local_limit f m a d ha had hfc.continuous y v hyjets hyb
  obtain ⟨ψ,Z,W,hψ,hZ,hZjet⟩ := radial_local_limit f m a d ha had hfc.continuous z w hzjets hzb
  have hYB : ∀ t∈Ioo a d,T≤Y t ∧ Y t≤L t := by
    intro t ht
    have h := hφ.tendsto_atTop.eventually (hBlim.eventually_const_lt ht.2)
    constructor
    · apply ge_of_tendsto (hY t ht).1
      filter_upwards [h] with j hj
      exact ((hh (φ j)).2.2.2.2.1 t ⟨ht.1.le,hj.le⟩).1
    · apply le_of_tendsto (hY t ht).1
      filter_upwards [h] with j hj
      exact ((hh (φ j)).2.2.2.2.1 t ⟨ht.1.le,hj.le⟩).2.1
  have hZB : ∀ t∈Ioo a d,U t≤Z t := by
    intro t ht
    apply ge_of_tendsto (hZ t ht).1
    filter_upwards [hψ.tendsto_atTop.eventually (hBlim.eventually_const_lt ht.2)] with j hj
    exact ((hh (ψ j)).2.2.2.2.2.1 t ⟨ht.1.le,hj.le⟩).1
  refine ⟨Y,V,Z,W,fun t ht=>⟨(hYB t ht).1,(hYB t ht).2,hZB t ht,
    (hYjet t ht).1,(hYjet t ht).2,(hZjet t ht).1,(hZjet t ht).2⟩,?_,?_⟩
  · let c := (a+d)/2
    have hac : a<c := by dsimp [c]; linarith
    have hcd : c<d := by dsimp [c]; linarith
    let l := (a+c)/2
    let r := (c+d)/2
    have hl : a<l := by dsimp [l]; linarith
    have hr : r<d := by dsimp [r]; linarith
    have hlt : l<c := by dsimp [l]; linarith
    have htr : c<r := by dsimp [r]; linarith
    obtain ⟨C,hC,K,hK,hlocal⟩ := radial_pair_local_bounds f m a d ha y v hfc.continuous hyjets hyb
      l r hl (hlt.trans htr) hr
    have hCb : ∃ C≥0,∀ᶠ j in atTop,|y (φ j) c|≤C ∧ |v (φ j) c|≤C := by
      refine ⟨C,hC,?_⟩
      filter_upwards [hφ.tendsto_atTop.eventually hlocal] with j hj
      have hh := hj.1 c ⟨hlt.le,htr.le⟩
      rwa [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hh
    apply radial_lower_limit_blowup F f m a c d ha hac hcd hF hfn (B∘φ) (y∘φ) (v∘φ) Y
      (hBlim.comp hφ.tendsto_atTop) (fun j=>(hB (φ j)).2.le) ?_ ?_ hCb
      (fun t ht=>(hY t ht).1)
    · apply (hBL.comp hφ.tendsto_atTop).congr
      exact fun j=>((hh (φ j)).2.1).symm
    · intro j t ht
      exact ((hh (φ j)).2.2.2.2.1 t ht).2.2
  · apply Filter.tendsto_atTop.mpr
    intro M
    filter_upwards [Filter.tendsto_atTop.mp hLlim M,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds had),self_mem_nhdsWithin] with t ht htA htD
    exact ht.trans ((hLU t ⟨(Set.mem_Ioi.mp htA).le,htD⟩).2.trans (hZB t ⟨htA,htD⟩))

end Brezis.RadialEnergy
