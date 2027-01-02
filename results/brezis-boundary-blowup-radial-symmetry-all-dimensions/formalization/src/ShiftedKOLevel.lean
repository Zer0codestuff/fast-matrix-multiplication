import ShiftedKOWindow
import KellerOssermanLevels

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

theorem last_primitive_level (F : ℝ→ℝ) (T z : ℝ)
    (hc : Continuous F) (hm : MonotoneOn F (Ici T))
    (hlim : Tendsto F atTop atTop) (hz : F T<z) :
    ∃ b>T,F b=z ∧ ∀ t>b,z<F t := by
  let S := Ici T ∩ F ⁻¹' {z}
  have hclosed : IsClosed S := isClosed_Ici.inter (isClosed_singleton.preimage hc)
  obtain ⟨r,hr,hFr⟩ := ko_intermediate_level F T z hc hlim hz.le
  have hn : S.Nonempty := ⟨r,hr,hFr⟩
  obtain ⟨a,ha⟩ := (Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hlim (z+1)))
  have hb : S⊆Icc T a := by
    intro x hx
    refine ⟨hx.1,?_⟩
    by_contra ht
    have hh := ha x (le_of_not_ge ht)
    have hxe : F x=z := hx.2
    linarith
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hb
  obtain ⟨b,hb,hmax⟩ := hcomp.exists_isGreatest hn
  have hbz : F b=z := hb.2
  have hbT : T<b := lt_of_le_of_ne hb.1 (by intro h; rw [h] at hz; linarith)
  refine ⟨b,hbT,hbz,?_⟩
  intro t ht
  have hg := hm hb.1 (hbT.le.trans ht.le) ht.le
  rw [hbz] at hg
  by_contra h
  have hEq : F t=z := le_antisymm (le_of_not_gt h) hg
  exact (not_le_of_gt ht) (hmax (show t∈S from ⟨hbT.le.trans ht.le,hEq⟩))

theorem shiftedKO_high_center (F : ℝ→ℝ) (T A δ : ℝ)
    (hc : Continuous F) (hm : MonotoneOn F (Ici T))
    (hpos : ∀ t≥T,0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume) (hδ : 0<δ) :
    ∃ b>max T A, (∀ t>b,F b<F t) ∧
      IntegrableOn (shiftedKODensity F (F b)) (Ici b) volume ∧
      (∫ t in Ici b,shiftedKODensity F (F b) t)<δ := by
  obtain ⟨S,hS,hsmall⟩ := ((eventually_ge_atTop (max T A)).and
    ((koTail_tendsto_zero F).eventually_lt_const (show 0<δ/8 by positivity))).exists
  have hTS := (le_max_left T A).trans hS
  have hposS : ∀ t≥S,0<F t := fun t ht=>hpos t (hTS.trans ht)
  let c := F S+1
  have hcpos : 0<c := by dsimp [c]; linarith [hpos S hTS]
  obtain ⟨z,hz,hi,hJ⟩ := shiftedKO_average_exists F S c δ hc hposS
    (hI.mono_set (Ici_subset_Ici.mpr hTS)) hcpos hδ (by linarith)
  have hz' : F S<z := by dsimp [c] at hz; linarith [hz.1]
  obtain ⟨b,hb,hbz,hstrict⟩ := last_primitive_level F S z hc
    (hm.mono (Ici_subset_Ici.mpr hTS)) (ko_primitive_tendsto F T hm hpos hI) hz'
  rw [←hbz] at hi hJ hstrict
  refine ⟨b,lt_of_le_of_lt hS hb,hstrict,hi.mono_set (Ici_subset_Ici.mpr hb.le),?_⟩
  exact lt_of_le_of_lt (setIntegral_mono_set hi
    (ae_of_all _ (fun t=>inverseSqrt_nonneg (F t-F b)))
    (Filter.Eventually.of_forall (Ici_subset_Ici.mpr hb.le))) hJ

end Brezis.RadialEnergy
