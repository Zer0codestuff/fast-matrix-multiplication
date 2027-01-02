import LinearGrowthODEFlow

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators NNReal
namespace Brezis.RadialEnergy

def linearRadialField (A g : ℝ→ℝ) (K : ℝ) (t : ℝ) (x : ℝ×ℝ) : ℝ×ℝ :=
  (x.2,K*x.1-A t*x.2+g t)

theorem linearRadialField_lipschitz (A g : ℝ→ℝ) (K t B : ℝ)
    (hB : 0≤B) (ht : |A t|≤B) :
    LipschitzWith (Real.toNNReal (1+|K|+B)) (linearRadialField A g K t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have hC : 0≤1+|K|+B := by positivity
  rw [Real.coe_toNNReal _ hC]
  change ‖(x.2-y.2,K*x.1-A t*x.2+g t-(K*y.1-A t*y.2+g t))‖≤(1+|K|+B)*‖x-y‖
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  have h1 : |x.1-y.1|≤‖x-y‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : |x.2-y.2|≤‖x-y‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  change max |x.2-y.2| |K*x.1-A t*x.2+g t-(K*y.1-A t*y.2+g t)|≤_
  apply max_le
  · have hh := mul_le_mul_of_nonneg_right (show (1:ℝ)≤1+|K|+B by linarith [abs_nonneg K]) (norm_nonneg (x-y))
    linarith
  · rw [show K*x.1-A t*x.2+g t-(K*y.1-A t*y.2+g t)=K*(x.1-y.1)-A t*(x.2-y.2) by ring]
    have h := abs_sub (K*(x.1-y.1)) (A t*(x.2-y.2))
    rw [abs_mul,abs_mul] at h
    have hh := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)
    have hh' := mul_le_mul ht h2 (abs_nonneg _) hB
    nlinarith [norm_nonneg (x-y)]

theorem linearRadialField_growth (A g : ℝ→ℝ) (K t B L : ℝ)
    (hB : 0≤B) (hL : 0≤L) (ht : |A t|≤B) (hg : |g t|≤L)
    (x : ℝ×ℝ) :
    ‖linearRadialField A g K t x‖≤(1+|K|+B)*‖x‖+L := by
  have hh := (linearRadialField_lipschitz A g K t B hB ht).dist_le_mul x 0
  rw [dist_eq_norm,dist_zero_right,Real.coe_toNNReal _ (by positivity)] at hh
  have h := norm_add_le (linearRadialField A g K t x-linearRadialField A g K t 0) (linearRadialField A g K t 0)
  rw [sub_add_cancel] at h
  have hz : ‖linearRadialField A g K t 0‖=|g t| := by
    unfold linearRadialField
    simp [Prod.norm_def,Real.norm_eq_abs,abs_nonneg]
  linarith

theorem scalar_linear_ivp (A g : ℝ→ℝ) (K a b y₀ v₀ : ℝ) (hab : a≤b)
    (hA : Continuous A) (hg : Continuous g) :
    ∃ y v : ℝ→ℝ,y a=y₀ ∧ v a=v₀ ∧
      (∀ t∈Icc a b,HasDerivAt y (v t) t ∧ HasDerivAt v (K*y t-A t*v t+g t) t) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (hA.abs.continuousOn : ContinuousOn (fun t=>|A t|) (Icc (a-1) (b+1)))
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image
    (hg.abs.continuousOn : ContinuousOn (fun t=>|g t|) (Icc (a-1) (b+1)))
  let B₀ := max B 0
  let L₀ := max L 0
  have hB₀ : 0≤B₀ := le_max_right _ _
  have hL₀ : 0≤L₀ := le_max_right _ _
  have hAb : ∀ t∈Icc (a-1) (b+1),|A t|≤B₀ := fun t ht=>(hB (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hgb : ∀ t∈Icc (a-1) (b+1),|g t|≤L₀ := fun t ht=>(hL (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  let r : ℝ≥0 := Real.toNNReal (‖(y₀,v₀)‖+1)
  let K₀ := Real.toNNReal (1+|K|+B₀)
  let C₀ := Real.toNNReal L₀
  have hK₀ : ∀ t∈Icc (a-1) (b+1),LipschitzWith K₀ (linearRadialField A g K t) :=
    fun t ht=>linearRadialField_lipschitz A g K t B₀ hB₀ (hAb t ht)
  have hC₀ : ∀ t∈Icc (a-1) (b+1),∀ x,‖linearRadialField A g K t x‖≤(K₀:ℝ)*‖x‖+C₀ := by
    intro t ht x
    simp only [K₀,C₀,Real.coe_toNNReal _ hL₀,Real.coe_toNNReal _ (by positivity : 0≤1+|K|+B₀)]
    exact linearRadialField_growth A g K t B₀ L₀ hB₀ hL₀ (hAb t ht) (hgb t ht) x
  have hct : ∀ x,ContinuousOn (fun t=>linearRadialField A g K t x) (Icc (a-1) (b+1)) := by
    intro x
    apply Continuous.continuousOn
    unfold linearRadialField
    fun_prop
  obtain ⟨α,hα,_⟩ := linearGrowth_pair_ode_flow (linearRadialField A g K) a b hab r K₀ C₀ hK₀ hC₀ hct
  have hx : (y₀,v₀)∈closedBall (0:ℝ×ℝ) r := by
    rw [mem_closedBall,dist_zero_right]
    change ‖(y₀,v₀)‖≤(r:ℝ)
    simp only [r,Real.coe_toNNReal _ (by positivity : 0≤‖(y₀,v₀)‖+1)]
    linarith
  let Y := α (y₀,v₀)
  let y := fun t=>(Y t).1
  let v := fun t=>(Y t).2
  have h0 := (hα _ hx).1
  refine ⟨y,v,congrArg Prod.fst h0,congrArg Prod.snd h0,?_⟩
  intro t ht
  have hh := (hα _ hx).2 t ht
  exact ⟨hh.fst,hh.snd⟩

theorem linear_ode_deriv_second (y v A g : ℝ→ℝ) (K a b t : ℝ)
    (ht : t∈Ioo a b)
    (h : ∀ x∈Icc a b,HasDerivAt y (v x) x ∧ HasDerivAt v (K*y x-A x*v x+g x) x) :
    HasDerivAt (deriv y) (K*y t-A t*deriv y t+g t) t := by
  have he : deriv y=ᶠ[𝓝 t] v := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    exact (h x hx).1.deriv
  rw [he.eq_of_nhds]
  exact ((h t (Ioo_subset_Icc_self ht)).2).congr_of_eventuallyEq he

theorem scalar_linear_hom_positive_at_end (A : ℝ→ℝ) (K a b : ℝ)
    (hK : 0<K) (hab : a<b)
    (y v : ℝ→ℝ) (hy0 : y a=0) (hv0 : v a=1)
    (h : ∀ t∈Icc a b,HasDerivAt y (v t) t ∧ HasDerivAt v (K*y t-A t*v t) t) :
    0<y b := by
  by_contra hn
  have hda : HasDerivAt y 1 a := by rw [←hv0]; exact (h a ⟨le_rfl,hab.le⟩).1
  have hpos : ∀ᶠ x in 𝓝[>] a,y x>0 := by
    have hh := hda.tendsto_slope.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [hh.filter_mono (nhdsWithin_mono a (fun x hx=>ne_of_gt hx)),self_mem_nhdsWithin] with x hx hxa
    have hxd : 0<x-a := sub_pos.mpr hxa
    rw [slope_def_field,div_eq_mul_inv,mul_comm] at hx
    rw [hy0,sub_zero] at hx
    exact pos_of_mul_pos_right hx (inv_nonneg.mpr hxd.le)
  obtain ⟨x,hxab,hx⟩ : ∃ x∈Ioo a b,0<y x := by
    have hh : ∀ᶠ x in 𝓝[>] a,x<b := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hab)
    obtain ⟨x,hx,hxb,hxa⟩ := (hpos.and (hh.and self_mem_nhdsWithin)).exists
    exact ⟨x,⟨hxa,hxb⟩,hx⟩
  have hc : ContinuousOn y (Icc a b) := fun t ht=>(h t ht).1.continuousAt.continuousWithinAt
  obtain ⟨t,ht,htmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hyt : 0<y t := hx.trans_le (htmax (Ioo_subset_Icc_self hxab))
  have hti : t∈Ioo a b := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · intro he; rw [←he,hy0] at hyt; linarith
    · intro he; rw [he] at hyt; exact hn hyt
  have hlocal : IsLocalMax y t := htmax.isLocalMax (Icc_mem_nhds hti.1 hti.2)
  have hdy : deriv y t=0 := hlocal.deriv_eq_zero
  have hv : v t=0 := (h t ht).1.deriv.symm.trans hdy
  have hdd : HasDerivAt (deriv y) (K*y t) t := by
    have he : deriv y=ᶠ[𝓝 t] v := by
      filter_upwards [Icc_mem_nhds hti.1 hti.2] with z hz
      exact (h z hz).1.deriv
    have hh := (h t ht).2.congr_of_eventuallyEq he
    simpa [hv] using hh
  have h2 : deriv (deriv y) t≤0 := by
    by_contra! hpos
    have hlo := isLocalMin_of_deriv_deriv_pos hpos hlocal.deriv_eq_zero (h t ht).1.continuousAt
    have heq : y=ᶠ[𝓝 t] fun _=>y t := by
      filter_upwards [hlocal,hlo] with z hhi hlow
      exact le_antisymm hhi hlow
    have hh := heq.deriv.deriv_eq
    simp at hh
    linarith
  rw [hdd.deriv] at h2
  exact (not_le_of_gt (mul_pos hK hyt)) h2

end Brezis.RadialEnergy

