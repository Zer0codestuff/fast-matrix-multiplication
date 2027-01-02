import RadialHarmonicClock

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Explicit radial supersolutions on arbitrarily small intervals with
    blow-up at both ends, irrespective of zeros or oscillation in f.
    The minimum is arbitrarily high. -/
theorem radial_local_blowup_supersolution (F f : ℝ→ℝ) (m : ℕ)
    (T A a c d : ℝ) (ha : 0<a) (hac : a<c) (hcd : c<d)
    (hfc : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hmono : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hf : ∀ t≥T,0≤f t) (hI : IntegrableOn (koDensity F) (Ici T) volume) :
    ∃ ℓ r : ℝ, a<ℓ ∧ ℓ<c ∧ c<r ∧ r<d ∧ ∃ W v : ℝ→ℝ, (∀ t,A≤W t) ∧
      (∀ t∈Ioo ℓ r, HasDerivAt W (v t) t ∧
        ∃ g,HasDerivAt v g t ∧ g+(m:ℝ)/t*v t≤f (W t)) ∧
      Tendsto W (𝓝[>] ℓ) atTop ∧ Tendsto W (𝓝[<] r) atTop := by
  obtain ⟨S,q,hSc,hSm,hS0,hSd,hqd⟩ := radial_harmonic_clock m a c ha
  have hSa : S a<0 := hS0 ▸ hSm hac
  have hSd' : 0<S d := hS0 ▸ hSm hcd
  let δ := min (-S a) (S d)
  have hδ : 0<δ := lt_min (by linarith) hSd'
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t=>(hF t).continuousAt
  obtain ⟨b,hb,hbF,hbI,hbJ⟩ := shiftedKO_high_center F T A δ hc hmono hpos hI hδ
  let J := ∫ t in Ici b,shiftedKODensity F (F b) t
  obtain ⟨hJ,P,v,hP0,hPb,hPjets,hPlim,hPminus⟩ := shiftedKO_symmetric_profile F f b hc hfc hF hbF hbI
  have hJ' : J<δ := hbJ
  have hJa : S a< -J := by have h := (lt_min_iff.mp hJ').1; linarith
  have hJd : J<S d := (lt_min_iff.mp hJ').2
  obtain ⟨ℓ,hℓ,hSℓ⟩ := intermediate_value_Icc hac.le hSc.continuousOn ⟨hJa.le,by rw [hS0]; linarith⟩
  obtain ⟨r,hr,hSr⟩ := intermediate_value_Icc hcd.le hSc.continuousOn ⟨by rw [hS0]; exact hJ.le,hJd.le⟩
  have haℓ : a<ℓ := lt_of_le_of_ne hℓ.1 (by intro h; rw [h,hSℓ] at hJa; exact (lt_irrefl _) hJa)
  have hℓc : ℓ<c := lt_of_le_of_ne hℓ.2 (by intro h; rw [h,hS0] at hSℓ; linarith)
  have hcr : c<r := lt_of_le_of_ne hr.1 (by intro h; rw [←h,hS0] at hSr; linarith)
  have hrd : r<d := lt_of_le_of_ne hr.2 (by intro h; rw [←h,hSr] at hJd; exact (lt_irrefl _) hJd)
  let W := P ∘ S
  let V := fun t=>v (S t)*q t
  refine ⟨ℓ,r,haℓ,hℓc,hcr,hrd,W,V,fun t=>(le_max_right T A).trans (hb.le.trans (hPb _)),?_,?_,?_⟩
  · intro t ht
    have hta : a<t := haℓ.trans ht.1
    have hsmin : -J<S t := hSℓ ▸ hSm ht.1
    have hsmax : S t<J := hSr ▸ hSm ht.2
    have hsabs : |S t|<J := abs_lt.mpr ⟨hsmin,hsmax⟩
    obtain ⟨hp,hv⟩ := hPjets (S t) hsabs
    obtain ⟨hq0,hq1,hqjet⟩ := hqd t hta
    refine ⟨hp.comp t (hSd t),_,(hv.comp t (hSd t)).mul hqjet,?_⟩
    change (f (P (S t))/2*q t)*q t+v (S t)*(-(m:ℝ)/t*q t)+(m:ℝ)/t*(v (S t)*q t)≤_
    change _≤f (P (S t))
    have hfp : 0≤f (P (S t)) := hf _ ((le_max_left T A).trans (hb.le.trans (hPb _)))
    have hh : q t*q t≤1 := by nlinarith
    calc
      _ = f (P (S t))/2*(q t*q t) := by ring
      _ ≤ f (P (S t))/2*1 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by linarith
  · have hT : Tendsto S (𝓝[>] ℓ) (𝓝[>] (-J)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hSℓ ▸ (hSc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hSℓ ▸ hSm (Set.mem_Ioi.mp ht)
    exact hPminus.comp hT
  · have hT : Tendsto S (𝓝[<] r) (𝓝[<] J) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hSr ▸ (hSc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hSr ▸ hSm (Set.mem_Iio.mp ht)
    exact hPlim.comp hT

end Brezis.RadialEnergy
