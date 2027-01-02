import ShiftedKOLevel

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- The actual accumulated travel time, extended continuously by zero
    to the left of the minimum. -/
theorem shiftedKO_accumulation (F : ℝ→ℝ) (b : ℝ)
    (hc : Continuous F) (hpos : ∀ t>b,F b<F t)
    (hI : IntegrableOn (shiftedKODensity F (F b)) (Ici b) volume) :
    ∃ H : ℝ→ℝ, Continuous H ∧ H b=0 ∧ StrictMonoOn H (Ici b) ∧
      Tendsto H atTop (𝓝 (∫ t in Ici b,shiftedKODensity F (F b) t)) ∧
      (∀ t>b,HasDerivAt H (shiftedKODensity F (F b) t) t) := by
  let d := (Ici b).indicator (shiftedKODensity F (F b))
  have hdI : Integrable d volume := (integrable_indicator_iff measurableSet_Ici).mpr hI
  let H : ℝ→ℝ := fun t=>∫ x in b..t,d x
  have hHc : Continuous H := intervalIntegral.continuous_primitive
    (fun a c=>hdI.intervalIntegrable) b
  have hHb : H b=0 := by simp [H]
  have hmono : StrictMonoOn H (Ici b) := by
    intro x hx y hy hxy
    have h := intervalIntegral.intervalIntegral_pos_of_pos_on
      (hdI.intervalIntegrable (a:=x) (b:=y)) (fun t ht=>by
        have hbt : b<t := lt_of_le_of_lt hx ht.1
        dsimp [d]
        rw [indicator_of_mem (show t∈Ici b from hbt.le)]
        exact inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (hpos t hbt)))) hxy
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hdI.intervalIntegrable (a:=b) (b:=x)) (hdI.intervalIntegrable (a:=x) (b:=y))
    dsimp [H]
    linarith
  have hEq : ∀ t≥b,H t=(∫ x in Ici b,shiftedKODensity F (F b) x)-
       ∫ x in Ioi t,shiftedKODensity F (F b) x := by
    intro t ht
    have he := intervalIntegral.integral_Ioi_sub_Ioi
      (hI.mono_set Ioi_subset_Ici_self) ht
    rw [←integral_Ici_eq_integral_Ioi] at he
    rw [integral_Ici_eq_integral_Ioi] at he
    dsimp [H]
    rw [integral_Ici_eq_integral_Ioi,he]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro x hx
    dsimp [d]
    rw [indicator_of_mem (show x∈Ici b from hx.1)]
  have hlim : Tendsto H atTop (𝓝 (∫ t in Ici b,shiftedKODensity F (F b) t)) := by
    apply Tendsto.congr' (f₁:=fun t=>(∫ x in Ici b,shiftedKODensity F (F b) x) -
      ∫ x in Ioi t,shiftedKODensity F (F b) x)
    · filter_upwards [eventually_ge_atTop b] with t ht using (hEq t ht).symm
    · simpa using tendsto_const_nhds.sub (tendsto_integral_Ioi_zero tendsto_id
        (f:=shiftedKODensity F (F b)))
  refine ⟨H,hHc,hHb,hmono,hlim,?_⟩
  intro t ht
  have hlocal : ContinuousAt (shiftedKODensity F (F b)) t := by
    unfold shiftedKODensity
    exact ((hc.continuousAt.sub continuousAt_const).sqrt).inv₀
      (Real.sqrt_ne_zero'.mpr (sub_pos.mpr (hpos t ht)))
  have he : d =ᶠ[𝓝 t] shiftedKODensity F (F b) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact indicator_of_mem (show x∈Ici b from (mem_Ioi.mp hx).le) _
  have hdc : ContinuousAt d t := hlocal.congr he.symm
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hdI.intervalIntegrable (a:=b) (b:=t))
    (hdI.aestronglyMeasurable.stronglyMeasurableAtFilter) hdc
  have heq : d t=shiftedKODensity F (F b) t := indicator_of_mem ht.le _
  simpa only [H,heq] using hd

end Brezis.RadialEnergy
