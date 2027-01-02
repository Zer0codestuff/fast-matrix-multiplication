import ShiftedKOProfile
import RadialDirichletBetween

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Harmonic radial time with positive derivative bounded by one on the
    physical positive collar. It cancels the exact radial drift term. -/
theorem radial_harmonic_clock (m : ℕ) (a c : ℝ) (ha : 0<a) :
    ∃ S q : ℝ→ℝ, Continuous S ∧ StrictMono S ∧ S c=0 ∧
      (∀ t,HasDerivAt S (q t) t) ∧
      (∀ t>a,0<q t ∧ q t≤1 ∧ HasDerivAt q (-(m:ℝ)/t*q t) t) := by
  let q : ℝ→ℝ := fun t=>(a/max (a/2) t)^m
  have hden : ∀ t,0<max (a/2) t := fun t=>lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hqc : Continuous q := (continuous_const.div (continuous_const.max continuous_id)
    (fun t=>(hden t).ne')).pow _
  have hqp : ∀ t,0<q t := fun t=>pow_pos (div_pos ha (hden t)) _
  let S : ℝ→ℝ := fun t=>∫ x in c..t,q x
  have hSc : Continuous S := intervalIntegral.continuous_primitive
    (fun a b=>hqc.intervalIntegrable (μ:=volume) a b) c
  have hSm : StrictMono S := by
    intro x y hxy
    have hh := intervalIntegral.intervalIntegral_pos_of_pos (hqc.intervalIntegrable (μ:=volume) x y) hqp hxy
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hqc.intervalIntegrable (μ:=volume) c x) (hqc.intervalIntegrable (μ:=volume) x y)
    dsimp [S]
    linarith
  refine ⟨S,q,hSc,hSm,by simp [S],fun t=>intervalIntegral.integral_hasDerivAt_right
    (hqc.intervalIntegrable (μ:=volume) c t) hqc.aestronglyMeasurable.stronglyMeasurableAtFilter hqc.continuousAt,?_⟩
  intro t ht
  have ht0 : 0<t := ha.trans ht
  have hte : q t=(a/t)^m := by dsimp [q]; rw [max_eq_right (by linarith)]
  have he : (fun x=>(a/x)^m)=ᶠ[𝓝 t] q := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    dsimp [q]
    rw [max_eq_right (by have h := Set.mem_Ioi.mp hx; linarith)]
  refine ⟨hqp t,?_,?_⟩
  · rw [hte]
    exact pow_le_one₀ (div_nonneg ha.le ht0.le) ((div_le_one ht0).mpr ht.le)
  · have hd : HasDerivAt (fun x : ℝ=>a/x) (-(a/t^2)) t := by
      convert (hasDerivAt_const t a).div (hasDerivAt_id t) ht0.ne' using 1
      · rfl
      · simp [neg_div]
    have hp := hd.pow m
    have hp' := hp.congr_of_eventuallyEq he.symm
    rw [hte]
    convert hp' using 1
    cases m with
    | zero => simp
    | succ j =>
      push_cast
      simp only [Nat.succ_sub_one,pow_succ]
      field_simp [ht0.ne']

end Brezis.RadialEnergy
