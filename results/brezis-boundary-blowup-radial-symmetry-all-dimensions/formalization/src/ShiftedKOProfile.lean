import LocalRemovableDerivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Symmetric two-sided blow-up profile by actual inverse quadrature.
    The second derivative at the center is proved by removable derivatives,
    without assuming a nondegenerate minimum of the primitive. -/
theorem shiftedKO_symmetric_profile (F f : ℝ→ℝ) (b : ℝ)
    (hc : Continuous F) (hfc : Continuous f)
    (hF : ∀ t,HasDerivAt F (f t) t)
    (hpos : ∀ t>b,F b<F t)
    (hI : IntegrableOn (shiftedKODensity F (F b)) (Ici b) volume) :
    let J := ∫ t in Ici b,shiftedKODensity F (F b) t
    0<J ∧ ∃ P v : ℝ→ℝ,
      P 0=b ∧ (∀ t,b≤P t) ∧
      (∀ t, |t|<J → HasDerivAt P (v t) t ∧ HasDerivAt v (f (P t)/2) t) ∧
      Tendsto P (𝓝[<] J) atTop ∧ Tendsto P (𝓝[>] (-J)) atTop := by
  dsimp only
  let J := ∫ t in Ici b,shiftedKODensity F (F b) t
  obtain ⟨H,hHc,hHb,hHm,hHl,hHd⟩ := shiftedKO_accumulation F b hc hpos hI
  obtain ⟨hJ,Y,hYb,hYneg,hYr,hYc,hYlim⟩ := travel_time_inverse H b J hHc hHb hHm hHl
  have hY0 : Y 0=b := hYneg 0 le_rfl
  have hYpos : ∀ t∈Ioo (0:ℝ) J,b<Y t := by
    intro t ht
    have hh := hYr t ⟨ht.1.le,ht.2⟩
    exact lt_of_le_of_ne (hYb t) (by intro h; rw [←h,hHb] at hh; linarith [ht.1])
  have hYd : ∀ t∈Ioo (0:ℝ) J,HasDerivAt Y (Real.sqrt (F (Y t)-F b)) t := by
    intro t ht
    have h := (hHd (Y t) (hYpos t ht)).of_local_left_inverse (hYc t ht.2)
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (sub_pos.mpr (hpos _ (hYpos t ht)))))
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (fun u hu=>hYr u ⟨hu.1.le,hu.2⟩))
    simpa [shiftedKODensity] using h
  let P : ℝ→ℝ := fun t=>Y |t|
  let q : ℝ→ℝ := fun t=>Real.sqrt (F (P t)-F b)
  let v : ℝ→ℝ := fun t=>if 0≤t then q t else -q t
  have hP0 : P 0=b := by simpa [P] using hY0
  have hq0 : q 0=0 := by simp [q,hP0]
  have hv0 : v 0=0 := by simp [v,hq0]
  have hPc : ∀ t, |t|<J → ContinuousAt P t := by
    intro t ht
    exact (hYc |t| ht).comp continuous_abs.continuousAt
  have hqc : ContinuousAt q 0 := ((hc.continuousAt.comp (hPc 0 (by simpa using hJ))).sub continuousAt_const).sqrt
  have hvc : ContinuousAt v 0 := by
    rw [ContinuousAt,hv0,tendsto_zero_iff_norm_tendsto_zero]
    have h : Tendsto q (𝓝 0) (𝓝 0) := by have h := hqc.tendsto; rw [hq0] at h; exact h
    have he : (fun t=>‖v t‖)=q := by
      funext t
      dsimp [v]
      split_ifs <;> simp [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),q]
    rw [he]
    exact h
  have hPd : ∀ t,0 < |t| → |t| < J→HasDerivAt P (v t) t := by
    intro t ht htJ
    rcases lt_or_gt_of_ne (abs_pos.mp ht) with hn|hp
    · have h := (hYd |t| ⟨ht,htJ⟩).comp t (hasDerivAt_abs_neg hn)
      simpa only [P,v,q,if_neg (not_le_of_gt hn),mul_neg, mul_one,Function.comp_def] using h
    · have h := (hYd |t| ⟨ht,htJ⟩).comp t (hasDerivAt_abs_pos hp)
      simpa only [P,v,q,if_pos hp.le,mul_one,Function.comp_def] using h
  have hvd : ∀ t,0 < |t| → |t| < J→HasDerivAt v (f (P t)/2) t := by
    intro t ht htJ
    have hpos' : 0<F (P t)-F b := sub_pos.mpr (hpos _ (hYpos |t| ⟨ht,htJ⟩))
    have h := (((hF (P t)).comp t (hPd t ht htJ)).sub_const (F b)).sqrt hpos'.ne'
    have hq : q t≠0 := Real.sqrt_ne_zero'.mpr hpos'
    rcases lt_or_gt_of_ne (abs_pos.mp ht) with hn|hp
    · have he : (fun x=>-q x)=ᶠ[𝓝 t] v := by
        filter_upwards [Iio_mem_nhds hn] with x hx
        simp [v,if_neg (not_le_of_gt (Set.mem_Iio.mp hx))]
      have hn' := h.neg.congr_of_eventuallyEq he.symm
      have hvq : v t= -q t := if_neg (not_le_of_gt hn)
      have hh : -(f (P t)*v t/(2*q t))=f (P t)/2 := by rw [hvq]; field_simp [hq]
      rw [←hh]
      exact hn'
    · have he : q=ᶠ[𝓝 t] v := by
        filter_upwards [Ioi_mem_nhds hp] with x hx
        simp [v,if_pos (Set.mem_Ioi.mp hx).le]
      have hp' := h.congr_of_eventuallyEq he.symm
      have hvq : v t=q t := if_pos hp.le
      have hh : f (P t)*v t/(2*q t)=f (P t)/2 := by rw [hvq]; field_simp [hq]
      rw [←hh]
      exact hp'
  have hPall : ∀ t, |t|<J → HasDerivAt P (v t) t := by
    intro t ht
    by_cases h : t=0
    · subst t
      exact local_removable_derivative P v J hJ (hPc 0 ht) hvc hPd
    · exact hPd t (abs_pos.mpr h) ht
  have hvall : ∀ t, |t|<J → HasDerivAt v (f (P t)/2) t := by
    intro t ht
    by_cases h : t=0
    · subst t
      exact local_removable_derivative v (fun x=>f (P x)/2) J hJ hvc
        ((hfc.continuousAt.comp (hPc 0 ht)).div_const _) hvd
    · exact hvd t (abs_pos.mpr h) ht
  refine ⟨hJ,P,v,hP0,fun t=>hYb _,fun t ht=>⟨hPall t ht,hvall t ht⟩,?_,?_⟩
  · apply hYlim.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hJ)] with t ht
    simp [P,abs_of_pos (Set.mem_Ioi.mp ht)]
  · have hneg : Tendsto (fun t : ℝ=>-t) (𝓝[>] (-J)) (𝓝[<] J) := by
      exact tendsto_neg_nhdsGT_neg
    apply (hYlim.comp hneg).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (neg_neg_of_pos hJ))] with t ht
    simp [P,abs_of_neg (Set.mem_Iio.mp ht)]

end Brezis.RadialEnergy
