import RadialLocalLimit

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators Interval
namespace Brezis.RadialEnergy

/-- Modify only the irrelevant lower heights. The modified reaction is
    nonnegative everywhere, has a constant subsolution at T, and has
    exactly the same primitive (not merely asymptotically) above T+1. -/
theorem radial_reaction_cutoff (F f : ℝ→ℝ) (T : ℝ)
    (hf : ContDiff ℝ 1 f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hpos : ∀ t≥T,0≤f t ∧ 0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume) :
    ∃ G g : ℝ→ℝ,ContDiff ℝ 1 g ∧ (∀ t,HasDerivAt G (g t) t) ∧
      (∀ t,0≤g t) ∧ g T=0 ∧
      (∀ t≥T+1,G t=F t ∧ g t=f t) ∧
      IntegrableOn (koDensity G) (Ici (T+1)) volume := by
  let g := fun t=>targetSwitch T (T+1) t*f t
  have hT : T<T+1 := by linarith
  have hg : ContDiff ℝ 1 g := (targetSwitch_contDiff T (T+1)).mul hf
  have hgn : ∀ t,0≤g t := by
    intro t
    by_cases h : t≤T
    · simp [g,targetSwitch_zero T (T+1) t hT h]
    · exact mul_nonneg (targetSwitch_range _ _ _).1 (hpos t (le_of_not_ge h)).1
  have hgT : g T=0 := by simp [g,targetSwitch_zero T (T+1) T hT le_rfl]
  let G := fun t=>F (T+1)+∫ s in (T+1)..t,g s
  have hG : ∀ t,HasDerivAt G (g t) t := fun t=>
    (intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable (T+1) t)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuous.continuousAt).const_add _
  have he : ∀ t≥T+1,g t=f t := by
    intro t ht
    dsimp [g]
    rw [targetSwitch_one T (T+1) t hT ht,one_mul]
  have hGe : ∀ t≥T+1,G t=F t := by
    intro t ht
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs=>hF s) (hf.continuous.intervalIntegrable (T+1) t)
    have hIeq : (∫ s in (T+1)..t,g s)=∫ s in (T+1)..t,f s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      exact fun s hs=>he s hs.1
    dsimp [G]
    rw [hIeq,hh]
    ring
  refine ⟨G,g,hg,hG,hgn,hgT,fun t ht=>⟨hGe t ht,he t ht⟩,?_⟩
  apply (hI.mono_set (Ici_subset_Ici.mpr (by linarith : T≤T+1))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  simp only [koDensity,hGe t ht]

end Brezis.RadialEnergy
