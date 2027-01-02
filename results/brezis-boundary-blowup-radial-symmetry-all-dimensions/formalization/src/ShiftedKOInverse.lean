import ShiftedKOIntegral
import Mathlib.Analysis.Calculus.Deriv.Inverse

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Actual inverse of a strictly increasing finite travel-time function.
    The inverse is extended by the minimum for nonpositive times. -/
theorem travel_time_inverse (H : ℝ→ℝ) (b J : ℝ)
    (hc : Continuous H) (h0 : H b=0) (hm : StrictMonoOn H (Ici b))
    (hlim : Tendsto H atTop (𝓝 J)) :
    0<J ∧ ∃ Y : ℝ→ℝ,
      (∀ t,b≤Y t) ∧ (∀ t≤0,Y t=b) ∧
      (∀ t∈Ico (0:ℝ) J,H (Y t)=t) ∧
      (∀ t<J,ContinuousAt Y t) ∧ Tendsto Y (𝓝[<] J) atTop := by
  have hb : ∀ x≥b,H x<J := by
    intro x hx
    have hh := hm hx (show x+1∈Ici b from by change b≤x+1; linarith) (show x<x+1 by linarith)
    have hle : H (x+1)≤J := ge_of_tendsto hlim
      ((eventually_ge_atTop (x+1)).mono fun y hy=>hm.monotoneOn
         (show x+1∈Ici b from by change b≤x+1; linarith) (show y∈Ici b from by change b≤y; linarith) hy)
    exact hh.trans_le hle
  have hJ : 0<J := h0 ▸ hb b le_rfl
  have hs : ∀ t∈Ico (0:ℝ) J,∃ x≥b,H x=t := by
    intro t ht
    obtain ⟨x,hx,hHx⟩ := ((eventually_ge_atTop b).and
      (hlim.eventually_const_lt ht.2)).exists
    obtain ⟨y,hy,hHy⟩ := intermediate_value_Icc hx hc.continuousOn ⟨by linarith [ht.1],hHx.le⟩
    exact ⟨y,hy.1,hHy⟩
  classical
  let Y : ℝ→ℝ := fun t=>if ht : t∈Ico (0:ℝ) J then Classical.choose (hs t ht) else b
  have hY : ∀ t,b≤Y t := by
    intro t
    dsimp [Y]
    split_ifs with h
    · exact (Classical.choose_spec (hs t h)).1
    · exact le_rfl
  have hYr : ∀ t∈Ico (0:ℝ) J,H (Y t)=t := by
    intro t ht
    simp only [Y,dif_pos ht]
    exact (Classical.choose_spec (hs t ht)).2
  have hYneg : ∀ t≤0,Y t=b := by
    intro t ht
    rcases lt_or_eq_of_le ht with ht|rfl
    · exact dif_neg (show t∉Ico (0:ℝ) J from fun h=>not_le_of_gt ht h.1)
    · apply (hm.injOn (hY 0) (show b∈Ici b from mem_Ici.mpr le_rfl))
      rw [hYr 0 ⟨le_rfl,hJ⟩,h0]
  have horder : ∀ x≥b,∀ t∈Ico (0:ℝ) J,(H x<t ↔ x<Y t) ∧ (t<H x ↔ Y t<x) := by
    intro x hx t ht
    have he := hYr t ht
    constructor
    · simpa only [he] using hm.lt_iff_lt hx (hY t)
    · simpa only [he] using hm.lt_iff_lt (hY t) hx
  refine ⟨hJ,Y,hY,hYneg,hYr,?_,?_⟩
  · intro t ht
    by_cases hn : t<0
    · have he : Y =ᶠ[𝓝 t] fun _=>b := by
        filter_upwards [Iio_mem_nhds hn] with x hx using hYneg x (Set.mem_Iio.mp hx).le
      exact continuousAt_const.congr he.symm
    · rw [ContinuousAt,Metric.tendsto_nhds]
      intro ε hε
      let U := Y t+ε
      have hU : b≤U := by dsimp [U]; linarith [hY t]
      have htr : t∈Ico (0:ℝ) J := ⟨le_of_not_gt hn,ht⟩
      have htU : t<H U := (horder U hU t htr).2.mpr (by dsimp [U]; linarith)
      have hh := (Iio_mem_nhds (show t<min J (H U) from lt_min ht htU))
      have hupper : ∀ᶠ x in 𝓝 t,Y x<U := by
        filter_upwards [hh] with x hx
        have hx' := Set.mem_Iio.mp hx
        by_cases hx0 : x≤0
        · rw [hYneg x hx0]
          dsimp [U]; linarith [hY t]
        · exact (horder U hU x ⟨le_of_not_ge hx0,(lt_min_iff.mp hx').1⟩).2.mp (lt_min_iff.mp hx').2
      by_cases hl : Y t-ε<b
      · filter_upwards [hupper] with x hx
        rw [Real.dist_eq,abs_lt]
        constructor <;> dsimp [U] at hx <;> linarith [hY x]
      · let L := Y t-ε/2
        have hL : b≤L := by dsimp [L]; linarith [le_of_not_gt hl]
        have hLt : H L<t := (horder L hL t htr).1.mpr (by dsimp [L]; linarith)
        have hHL : 0≤H L := h0 ▸ hm.monotoneOn (show b∈Ici b from mem_Ici.mpr le_rfl) hL hL
        filter_upwards [hupper,Ioi_mem_nhds hLt,Iio_mem_nhds ht] with x hx hxl hxt
        have hx0 : 0<x := lt_of_le_of_lt hHL (Set.mem_Ioi.mp hxl)
        have hLx := (horder L hL x ⟨hx0.le,Set.mem_Iio.mp hxt⟩).1.mp (Set.mem_Ioi.mp hxl)
        rw [Real.dist_eq,abs_lt]
        constructor <;> dsimp [L,U] at hLx hx <;> linarith
  · apply Filter.tendsto_atTop.mpr
    intro B
    let x := max B b
    have hx : b≤x := le_max_right _ _
    have hHJ := hb x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hHJ),self_mem_nhdsWithin] with t ht htJ
    have hxH : 0≤H x := h0 ▸ hm.monotoneOn (show b∈Ici b from mem_Ici.mpr le_rfl) hx hx
    have hT : t∈Ico (0:ℝ) J := ⟨(lt_of_le_of_lt hxH (Set.mem_Ioi.mp ht)).le,htJ⟩
    exact (le_max_left B b).trans ((horder x hx t hT).1.mp (Set.mem_Ioi.mp ht)).le

end Brezis.RadialEnergy
