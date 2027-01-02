import ScalarSupersolutionJets

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators ContDiff
namespace Brezis.RadialEnergy

/-- Patch the smaller of a finite supersolution and a two-ended local
    blowup supersolution. The patch is genuinely continuous at both seams. -/
theorem scalar_patch_blowup (f A y W : ℝ→ℝ) (a b ℓ r H : ℝ)
    (ha : a<ℓ) (hℓr : ℓ<r) (hb : r<b)
    (hy : scalarSupersolution A f y a b)
    (hyH : ∀ t∈Icc a b,y t≤H)
    (hWc : ∀ t∈Ioo ℓ r,ContinuousAt W t)
    (hWt : ∀ t∈Ioo ℓ r,∀ φ : ℝ→ℝ,ContDiffAt ℝ 2 φ t→
      IsLocalMin (W-φ) t→deriv (deriv φ) t+A t*deriv φ t≤f (W t))
    (hWℓ : Tendsto W (𝓝[>] ℓ) atTop) (hWr : Tendsto W (𝓝[<] r) atTop) :
    let Z : ℝ→ℝ := fun t=>if t∈Ioo ℓ r then min (y t) (W t) else y t
    scalarSupersolution A f Z a b ∧
      (∀ t,Z t≤y t) ∧ Z a=y a ∧ Z b=y b := by
  let Z : ℝ→ℝ := fun t=>if t∈Ioo ℓ r then min (y t) (W t) else y t
  change scalarSupersolution A f Z a b ∧ (∀ t,Z t≤y t) ∧ Z a=y a ∧ Z b=y b
  have hZy : ∀ t,Z t≤y t := by intro t; dsimp [Z]; split_ifs; exacts [min_le_left _ _,le_rfl]
  have hZa : Z a=y a := if_neg (fun h=>not_lt_of_ge ha.le h.1)
  have hZb : Z b=y b := if_neg (fun h=>not_lt_of_ge hb.le h.2)
  have hZe : ∀ t∉Ioo ℓ r,Z=ᶠ[𝓝 t] y := by
    intro t ht
    rcases le_or_gt t ℓ with h|h
    · rcases lt_or_eq_of_le h with h|he
      · filter_upwards [Iio_mem_nhds h] with x hx
        exact if_neg (fun hh=>not_lt_of_ge (Set.mem_Iio.mp hx).le hh.1)
      · subst t
        have hW := eventually_nhdsWithin_iff.mp (Filter.tendsto_atTop.mp hWℓ H)
        filter_upwards [hW] with x hx
        by_cases hx' : x∈Ioo ℓ r
        · change (if x∈Ioo ℓ r then min (y x) (W x) else y x)=y x
          rw [if_pos hx']
          exact min_eq_left ((hyH x ⟨ha.le.trans hx'.1.le,hx'.2.le.trans hb.le⟩).trans (hx hx'.1))
        · exact if_neg hx'
    · have htr : r≤t := le_of_not_gt (fun h'=>ht ⟨h,h'⟩)
      rcases lt_or_eq_of_le htr with h|he
      · filter_upwards [Ioi_mem_nhds h] with x hx
        exact if_neg (fun hh=>not_lt_of_ge (Set.mem_Ioi.mp hx).le hh.2)
      · subst t
        have hW := eventually_nhdsWithin_iff.mp (Filter.tendsto_atTop.mp hWr H)
        filter_upwards [hW] with x hx
        by_cases hx' : x∈Ioo ℓ r
        · change (if x∈Ioo ℓ r then min (y x) (W x) else y x)=y x
          rw [if_pos hx']
          exact min_eq_left ((hyH x ⟨ha.le.trans hx'.1.le,hx'.2.le.trans hb.le⟩).trans (hx hx'.2))
        · exact if_neg hx'
  refine ⟨⟨?_,?_⟩,hZy,hZa,hZb⟩
  · intro t ht
    by_cases h : t∈Ioo ℓ r
    · have he : Z=ᶠ[𝓝 t] fun x=>min (y x) (W x) := by
        filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx using if_pos hx
      have hc : ContinuousWithinAt (fun x=>min (y x) (W x)) (Icc a b) t :=
        (hy.1 t ht).min (hWc t h).continuousWithinAt
      exact hc.congr_of_eventuallyEq_of_mem (he.filter_mono nhdsWithin_le_nhds) ht
    · exact (hy.1 t ht).congr_of_eventuallyEq_of_mem ((hZe t h).filter_mono nhdsWithin_le_nhds) ht
  · intro t ht φ hφ hmin
    by_cases h : t∈Ioo ℓ r
    · by_cases hle : y t≤W t
      · have hZt : Z t=y t := by dsimp only [Z]; rw [if_pos h,min_eq_left hle]
        have htest : IsLocalMin (y-φ) t := by
          filter_upwards [hmin] with x hx
          change Z t-φ t≤Z x-φ x at hx
          change y t-φ t≤y x-φ x
          rw [hZt] at hx
          linarith [hZy x]
        rw [hZt]
        exact hy.2 t ht φ hφ htest
      · have hZt : Z t=W t := by dsimp only [Z]; rw [if_pos h,min_eq_right (le_of_not_ge hle)]
        have htest : IsLocalMin (W-φ) t := by
          filter_upwards [hmin,Ioo_mem_nhds h.1 h.2] with x hx h'
          change Z t-φ t≤Z x-φ x at hx
          change W t-φ t≤W x-φ x
          rw [hZt] at hx
          have hh : Z x≤W x := by dsimp only [Z]; rw [if_pos h']; exact min_le_right _ _
          linarith
        rw [hZt]
        exact hWt t h φ hφ htest
    · have he := hZe t h
      have hZt : Z t=y t := by exact if_neg h
      have htest : IsLocalMin (y-φ) t := by
        filter_upwards [he,hmin] with x hx hx'
        change Z t-φ t≤Z x-φ x at hx'
        change y t-φ t≤y x-φ x
        rw [hZt,hx] at hx'
        exact hx'
      rw [hZt]
      exact hy.2 t ht φ hφ htest

end Brezis.RadialEnergy
