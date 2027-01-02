import RadialEventualIncrease

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Genuine inverse height parametrization of an increasing large radial
    profile. The inverse derivative is the reciprocal of actual velocity. -/
theorem radial_height_inverse (y v : ℝ→ℝ) (a b d : ℝ)
    (hab : a<b) (hbd : b<d)
    (hm : StrictMonoOn y (Ioo a d))
    (hj : ∀ t∈Ioo a d,HasDerivAt y (v t) t ∧ 0<v t)
    (hlim : Tendsto y (𝓝[<] d) atTop) :
    ∃ R : ℝ→ℝ, (∀ s>y b,R s∈Ioo b d ∧ y (R s)=s) ∧
      (∀ s>y b,HasDerivAt R ((v (R s))⁻¹) s) ∧
      StrictMonoOn R (Ioi (y b)) ∧ Tendsto R atTop (𝓝 d) := by
  have hs : ∀ s>y b,∃ t∈Ioo b d,y t=s := by
    intro s hh
    have hp : ∀ᶠ t in 𝓝[<] d,b<t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbd)
    have hd : ∀ᶠ t in 𝓝[<] d,t<d := self_mem_nhdsWithin
    obtain ⟨t,ht⟩ := ((Filter.tendsto_atTop.mp hlim (s+1)).and (hp.and hd)).exists
    have hsub : Icc b t⊆Ioo a d := fun x hx=>⟨hab.trans_le hx.1,hx.2.trans_lt ht.2.2⟩
    obtain ⟨q,hq,hqy⟩ := intermediate_value_Icc ht.2.1.le
      (fun x hx=>(hj x (hsub hx)).1.continuousAt.continuousWithinAt) ⟨hh.le,by linarith [ht.1]⟩
    exact ⟨q,⟨lt_of_le_of_ne hq.1 (by intro h; rw [h] at hh; linarith),
      hq.2.trans_lt ht.2.2⟩,hqy⟩
  classical
  let R : ℝ→ℝ := fun s=>if h : s>y b then Classical.choose (hs s h) else b
  have hR : ∀ s>y b,R s∈Ioo b d ∧ y (R s)=s := by
    intro s hh
    simp only [R,dif_pos hh]
    exact Classical.choose_spec (hs s hh)
  have hRs : ∀ s>y b,R s∈Ioo a d := fun s hh=>⟨hab.trans (hR s hh).1.1,(hR s hh).1.2⟩
  have hRm : StrictMonoOn R (Ioi (y b)) := by
    intro s hs t ht hst
    apply (hm.lt_iff_lt (hRs s hs) (hRs t ht)).mp
    rw [(hR s hs).2,(hR t ht).2]
    exact hst
  have horder : ∀ x∈Ioo a d,∀ s>y b,(y x<s ↔ x<R s) ∧ (s<y x ↔ R s<x) := by
    intro x hx s hh
    constructor
    · simpa only [(hR s hh).2] using hm.lt_iff_lt hx (hRs s hh)
    · simpa only [(hR s hh).2] using hm.lt_iff_lt (hRs s hh) hx
  have hRc : ∀ s>y b,ContinuousAt R s := by
    intro s hs
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    let l := max ((a+R s)/2) (R s-ε/2)
    let r := min ((R s+d)/2) (R s+ε/2)
    have hls : l<R s := max_lt (by linarith [(hRs s hs).1]) (by linarith)
    have hsr : R s<r := lt_min (by linarith [(hRs s hs).2]) (by linarith)
    have hl : l∈Ioo a d := ⟨lt_of_lt_of_le (by linarith [(hRs s hs).1]) (le_max_left _ _),
      hls.trans (hRs s hs).2⟩
    have hr : r∈Ioo a d := ⟨(hRs s hs).1.trans hsr,
      lt_of_le_of_lt (min_le_left _ _) (by linarith [(hRs s hs).2])⟩
    have hyl : y l<s := (horder l hl s hs).1.mpr hls
    have hyr : s<y r := (horder r hr s hs).2.mpr hsr
    filter_upwards [Ioi_mem_nhds hs,Ioo_mem_nhds hyl hyr] with t ht ht'
    have hlt : l<R t := (horder l hl t ht).1.mp ht'.1
    have htr : R t<r := (horder r hr t ht).2.mp ht'.2
    rw [Real.dist_eq,abs_lt]
    constructor
    · linarith [le_max_right ((a+R s)/2) (R s-ε/2)]
    · linarith [min_le_right ((R s+d)/2) (R s+ε/2)]
  refine ⟨R,hR,?_,hRm,?_⟩
  · intro s hs
    exact (hj (R s) (hRs s hs)).1.of_local_left_inverse (hRc s hs)
      (ne_of_gt (hj (R s) (hRs s hs)).2)
      (mem_of_superset (Ioi_mem_nhds hs) fun t ht=>(hR t ht).2)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    let q := max b (d-ε/2)
    have hqd : q<d := max_lt hbd (by linarith)
    have hqa : a<q := hab.trans_le (le_max_left _ _)
    filter_upwards [eventually_gt_atTop (max (y q) (y b))] with s hs
    have hs' : y b<s := (le_max_right _ _).trans_lt hs
    have hqR := (horder q ⟨hqa,hqd⟩ s hs').1.mp ((le_max_left _ _).trans_lt hs)
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (hRs s hs').2)]
    linarith [le_max_right b (d-ε/2)]

end Brezis.RadialEnergy
