import ShiftedKOAverage

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- A high level with finite arbitrarily small shifted KO integral,
    proved by exact positive-integral averaging, including possible plateaus. -/
theorem shiftedKO_average_exists (F : ℝ→ℝ) (T A δ : ℝ)
    (hc : Continuous F) (hpos : ∀ t≥T,0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (hA : 0<A) (hδ : 0<δ) (hsmall : 8*koTail F T<δ) :
    ∃ z∈Icc A (2*A), IntegrableOn (shiftedKODensity F z) (Ici T) volume ∧
      (∫ t in Ici T,shiftedKODensity F z t)<δ := by
  let j : ℝ→ℝ→ENNReal := fun z t => ENNReal.ofReal (shiftedKODensity F z t)
  have hj : Measurable (Function.uncurry j) := by
    dsimp [j,Function.uncurry,shiftedKODensity]
    fun_prop
  have hn : ∀ z t,0≤shiftedKODensity F z t := fun z t=>inverseSqrt_nonneg _
  have hbound : (∫⁻ z in Icc A (2*A),∫⁻ t in Ici T,j z t) <
      ENNReal.ofReal (δ*A) := by
    rw [lintegral_lintegral_swap hj.aemeasurable]
    calc
      _ ≤ ∫⁻ t in Ici T,ENNReal.ofReal (8*A*koDensity F t) := by
        apply setLIntegral_mono' measurableSet_Ici
        intro t ht
        exact inverseSqrt_average_bound (F t) A (hpos t ht) hA
      _ = ENNReal.ofReal (8*A*koTail F T) := by
        rw [←ofReal_integral_eq_lintegral_ofReal (hI.const_mul (8*A))
          (ae_of_all _ (fun t=>mul_nonneg (by positivity) (koDensity_nonneg F t))),
          integral_const_mul]
        rfl
      _ < _ := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<δ*A)).mpr
        nlinarith [mul_lt_mul_of_pos_right hsmall hA]
  have hsome : ∃ z∈Icc A (2*A),(∫⁻ t in Ici T,j z t)<ENNReal.ofReal δ := by
    by_contra! h
    have hh := setLIntegral_mono' (μ:=volume) measurableSet_Icc h
    rw [setLIntegral_const,Real.volume_Icc,show 2*A-A=A by ring,
      ←ENNReal.ofReal_mul hδ.le] at hh
    exact (not_le_of_gt hbound) hh
  obtain ⟨z,hz,hJ⟩ := hsome
  have hJfin : (∫⁻ t in Ici T,j z t)<⊤ := hJ.trans ENNReal.ofReal_lt_top
  have hM : Measurable (shiftedKODensity F z) := by
    unfold shiftedKODensity
    fun_prop
  have hi : IntegrableOn (shiftedKODensity F z) (Ici T) volume :=
     ⟨hM.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (hn z))).mpr hJfin⟩
  refine ⟨z,hz,hi,?_⟩
  rw [show (∫⁻ t in Ici T,j z t)=ENNReal.ofReal (∫ t in Ici T,shiftedKODensity F z t) from
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hn z))).symm] at hJ
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hJ

end Brezis.RadialEnergy
