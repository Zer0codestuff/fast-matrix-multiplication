import RadialEnergyMonotonic

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- An arbitrarily large terminal Dirichlet value must cross a fixed
    height a definite time before the boundary. This does not assume
    monotonicity of the reaction. -/
theorem radial_terminal_crossing (F f y v : ℝ→ℝ) (m : ℕ) (c b K E D : ℝ)
    (hc : 0<c) (hcb : c<b) (hD : 0<D)
    (hF : ∀ t,HasDerivAt F (f t) t) (hf : ∀ t,0≤f t)
    (hjet : ∀ t∈Icc c b,HasDerivAt y (v t) t ∧
        HasDerivAt v (f (y t)-(m:ℝ)/t*v t) t)
    (hyc : y c<K) (hyb : K+1<y b) (hE : v c^2/2-F (y c)≤E)
    (hDE : 2*(E+F (K+1))≤D^2) :
    ∀ t∈Icc c b,b-1/D≤t→K≤y t := by
  have hycont : ContinuousOn y (Icc c b) := fun t ht=>(hjet t ht).1.continuousAt.continuousWithinAt
  have hFm := radial_primitive_monotonic F f hF hf
  obtain ⟨hEm,hPm⟩ := radial_energy_flux_monotonic F f y v m (Icc c b)
    (convex_Icc c b) (fun t ht=>hc.trans_le ht.1) hF (fun t _=>hf _) hjet
  obtain ⟨x,hx,hxK⟩ := intermediate_value_Icc hcb.le hycont ⟨hyc.le,by linarith⟩
  have hcx : c<x := lt_of_le_of_ne hx.1 (by intro h; rw [h] at hyc; linarith)
  have hxb : x<b := lt_of_le_of_ne hx.2 (by intro h; rw [h] at hxK; linarith)
  obtain ⟨s,hs,hsV⟩ := exists_deriv_eq_slope y hcx
    (hycont.mono (Icc_subset_Icc le_rfl hx.2)) (fun t ht=>
      (hjet t ⟨ht.1.le,ht.2.le.trans hx.2⟩).1.differentiableAt.differentiableWithinAt)
  have hsI : s∈Icc c b := ⟨hs.1.le,hs.2.le.trans hx.2⟩
  rw [(hjet s hsI).1.deriv,hxK] at hsV
  have hvs : 0<v s := hsV ▸ div_pos (sub_pos.mpr hyc) (sub_pos.mpr hcx)
  have hv : ∀ t∈Icc x b,0<v t := by
    intro t ht
    have hh := hPm hsI ⟨hx.1.trans ht.1,ht.2⟩ (hs.2.le.trans ht.1)
    have hpos : 0<s^m*v s := mul_pos (pow_pos (hc.trans hs.1) _) hvs
    have hprod := hpos.trans_le hh
    exact pos_of_mul_pos_right hprod (pow_nonneg (hc.le.trans (hx.1.trans ht.1)) _)
  have hym : StrictMonoOn y (Icc x b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x b)
      (hycont.mono (Icc_subset_Icc hx.1 le_rfl))
    intro t ht
    have ht' : t∈Icc x b := interior_subset ht
    rw [(hjet t ⟨hx.1.trans ht'.1,ht'.2⟩).1.deriv]
    exact hv t ht'
  obtain ⟨z,hz,hzK⟩ := intermediate_value_Icc hxb.le
    (hycont.mono (Icc_subset_Icc hx.1 le_rfl)) ⟨by linarith,hyb.le⟩
  have hxz : x<z := lt_of_le_of_ne hz.1 (by intro h; rw [h] at hxK; linarith)
  have hvD : ∀ t∈Icc x z,|v t|≤D := by
    intro t ht
    have htI : t∈Icc c b := ⟨hx.1.trans ht.1,ht.2.trans hz.2⟩
    have htI' : t∈Icc x b := ⟨ht.1,ht.2.trans hz.2⟩
    have he := (hEm ⟨le_rfl,hcb.le⟩ htI htI.1).trans hE
    have hFle : F (y t)≤F (K+1) := hFm (hzK ▸ hym.monotoneOn htI' hz ht.2)
    have hsq : (v t)^2≤D^2 := by linarith
    have hsq' : |v t|^2≤D^2 := by simpa only [sq_abs] using hsq
    exact (sq_le_sq₀ (abs_nonneg _) hD.le).mp hsq'
  have hdist := scalar_deriv_abs_bound y v x z D hD.le
    (fun t ht=>(hjet t ⟨hx.1.trans ht.1,ht.2.trans hz.2⟩).1) hvD
    z ⟨hxz.le,le_rfl⟩ x ⟨le_rfl,hxz.le⟩
  rw [hzK,hxK,show K+1-K=1 by ring,abs_one,abs_of_nonneg (sub_nonneg.mpr hxz.le)] at hdist
  have hgap : 1/D≤z-x := (div_le_iff₀ hD).mpr (by linarith)
  intro t ht hnear
  have hxt : x≤t := by linarith [hz.2]
  rw [←hxK]
  exact hym.monotoneOn ⟨le_rfl,hxb.le⟩ ⟨hxt,ht.2⟩ hxt

end Brezis.RadialEnergy
