import ActualRadialCollar

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- An eventually true assertion at the finite boundary holds on a
    literal open radial collar. -/
theorem eventual_left_collar (P : ℝ→Prop) (a d : ℝ) (had : a<d)
    (h : ∀ᶠ t in 𝓝[<] d,P t) :
    ∃ b∈Ioo a d,∀ t∈Ioo b d,P t := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let b := max ((a+d)/2) (d-ε/2)
  have hab : a<b := lt_of_lt_of_le (by linarith : a<(a+d)/2) (le_max_left _ _)
  have hbd : b<d := max_lt (by linarith) (by linarith)
  refine ⟨b,⟨hab,hbd⟩,?_⟩
  intro t ht
  have htε : t∈ball d ε := by
    rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    have hh := (le_max_right ((a+d)/2) (d-ε/2)).trans_lt ht.1
    linarith
  exact hball htε ht.2

/-- Both genuine blow-up and eventual nonnegative reaction force a
    positive radial velocity throughout a sufficiently late collar. -/
theorem radial_eventual_increase (F f y v : ℝ→ℝ) (m : ℕ) (T a d : ℝ)
    (ha : 0<a) (had : a<d) (hF : ∀ t,HasDerivAt F (f t) t)
    (hf : ∀ t≥T,0≤f t)
    (hj : ∀ t∈Ioo a d,HasDerivAt y (v t) t ∧
        HasDerivAt v (f (y t)-(m:ℝ)/t*v t) t)
    (hlim : Tendsto y (𝓝[<] d) atTop) :
    ∃ b∈Ioo a d,(∀ t∈Ioo b d,T≤y t ∧ 0<v t) ∧ StrictMonoOn y (Ioo b d) := by
  obtain ⟨c,hc,hcy⟩ := eventual_left_collar (fun t=>T≤y t) a d had
    (Filter.tendsto_atTop.mp hlim T)
  have hsub : Ioo c d⊆Ioo a d := fun t ht=>⟨hc.1.trans ht.1,ht.2⟩
  obtain ⟨hEm,hPm⟩ := radial_energy_flux_monotonic F f y v m (Ioo c d)
    (convex_Ioo c d) (fun t ht=>ha.trans (hc.1.trans ht.1))
    hF (fun t ht=>hf _ (hcy t ht)) (fun t ht=>hj t (hsub ht))
  let p := (c+d)/2
  have hcp : c<p := by dsimp [p]; linarith [hc.2]
  have hpd : p<d := by dsimp [p]; linarith [hc.2]
  have hpnear : ∀ᶠ q in 𝓝[<] d,p<q := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpd)
  have hdnear : ∀ᶠ q in 𝓝[<] d,q<d := self_mem_nhdsWithin
  obtain ⟨q,hq⟩ := ((Filter.tendsto_atTop.mp hlim (y p+1)).and (hpnear.and hdnear)).exists
  have hpq : p<q := hq.2.1
  have hqd : q<d := hq.2.2
  have hsub' : Icc p q⊆Ioo a d := fun t ht=>⟨(hc.1.trans hcp).trans_le ht.1,ht.2.trans_lt hqd⟩
  obtain ⟨s,hs,hsV⟩ := exists_deriv_eq_slope y hpq
    (fun t ht=>(hj t (hsub' ht)).1.continuousAt.continuousWithinAt)
    (fun t ht=>(hj t (hsub' (Ioo_subset_Icc_self ht))).1.differentiableAt.differentiableWithinAt)
  have hsI := hsub' (Ioo_subset_Icc_self hs)
  rw [(hj s hsI).1.deriv] at hsV
  have hvs : 0<v s := hsV ▸ div_pos (by linarith [hq.1]) (sub_pos.mpr hpq)
  have hsc : c<s := hcp.trans hs.1
  have hsd : s<d := hs.2.trans hqd
  have hV : ∀ t∈Ioo s d,0<v t := by
    intro t ht
    have hh := hPm ⟨hsc,hsd⟩ ⟨hsc.trans ht.1,ht.2⟩ ht.1.le
    have hprod := (mul_pos (pow_pos (ha.trans hsI.1) _) hvs).trans_le hh
    exact pos_of_mul_pos_right hprod (pow_nonneg (ha.le.trans (hsI.1.le.trans ht.1.le)) _)
  refine ⟨s,hsI,fun t ht=>⟨hcy t ⟨hsc.trans ht.1,ht.2⟩,hV t ht⟩,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo s d)
    (fun t ht=>(hj t ⟨hsI.1.trans ht.1,ht.2⟩).1.continuousAt.continuousWithinAt)
  intro t ht
  have ht' : t∈Ioo s d := interior_subset ht
  rw [(hj t ⟨hsI.1.trans ht'.1,ht'.2⟩).1.deriv]
  exact hV t ht'

end Brezis.RadialEnergy
