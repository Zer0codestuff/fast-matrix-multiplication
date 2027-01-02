import RadialMinimalLocalBound

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Turn genuine local eventual bounds into one uniform eventual bound
    on a specified compact subinterval, by the finite-subcover theorem. -/
theorem compact_eventual_abs_bound (u : ℕ→ℝ→ℝ) (a d : ℝ)
    (h : ∀ c∈Ioo a d,∃ U : Set ℝ,U∈𝓝 c ∧ ∃ M≥0,
      ∀ᶠ j in atTop,∀ t∈U,|u j t|≤M)
    (l r : ℝ) (hl : a<l) (hr : r<d) :
    ∃ B≥0,∀ᶠ j in atTop,∀ t∈Icc l r,|u j t|≤B := by
  classical
  have hh : ∀ c∈Icc l r,∃ U : Set ℝ,U∈𝓝 c ∧ ∃ M≥0,
      ∀ᶠ j in atTop,∀ t∈U,|u j t|≤M :=
    fun c hc=>h c ⟨hl.trans_le hc.1,hc.2.trans_lt hr⟩
  choose U hU M hM hbound using hh
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_nhds_subcover' U hU
  let B := ∑ x∈s,M x x.property
  have hB : 0≤B := Finset.sum_nonneg fun x _=>hM x x.property
  refine ⟨B,hB,?_⟩
  have hev : ∀ᶠ j in atTop,∀ x∈s,∀ t∈U x x.property,|u j t|≤M x x.property :=
    (eventually_all_finset s).mpr (fun x _=>hbound x x.property)
  filter_upwards [hev] with j hj
  intro t ht
  obtain ⟨x,hxs,hx⟩ := mem_iUnion₂.mp (hs ht)
  exact (hj x hxs t hx).trans (Finset.single_le_sum (f:=fun y : Icc l r=>M y y.property) (fun y _=>hM y y.property) hxs)

theorem radial_minimal_compact_bound (F f L : ℝ→ℝ) (m : ℕ) (T a d : ℝ)
    (ha : 0<a) (had : a<d)
    (hfc : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hmono : MonotoneOn F (Ici T)) (hpos : ∀ t≥T,0<F t)
    (hf : ∀ t≥T,0≤f t) (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (hL : ContinuousOn L (Ioo a d)) (B : ℕ→ℝ) (H : ℕ→ℝ) (U y v : ℕ→ℝ→ℝ)
    (hB : Tendsto B atTop (𝓝 d))
    (hy : ∀ j t,t∈Icc a (B j)→L t≤y j t ∧ y j t≤U j t ∧ U j t≤H j ∧
        HasDerivAt (y j) (v j t) t ∧ HasDerivAt (v j) (f (y j t)-(m:ℝ)/t*v j t) t)
    (hymin : ∀ j (Z : ℝ→ℝ),scalarSupersolution (radialCoefficient m a) f Z a (B j)→
        (∀ t∈Icc a (B j),L t≤Z t ∧ Z t≤U j t)→
        y j a≤Z a→y j (B j)≤Z (B j)→∀ t∈Icc a (B j),y j t≤Z t) :
    ∀ l r, a < l → r < d →∃ C≥0,∀ᶠ j in atTop,∀ t∈Icc l r,|y j t|≤C := by
  apply compact_eventual_abs_bound y a d
  intro c hc
  obtain ⟨ℓ,r,R,M,hℓ,hℓc,hcr,hrR,hRd,hbound⟩ := radial_minimal_local_bound F f L m T a d c ha
    hc.1 hc.2 hfc hF hmono hpos hf hI hL
  have hLc : ContinuousOn (fun t=>|L t|) (Icc ℓ r) :=
    hL.abs.mono (fun t ht=>⟨hℓ.trans_le ht.1,ht.2.trans_lt (hrR.trans hRd)⟩)
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image hLc
  let C := max |D| |M|
  refine ⟨Icc ℓ r,Icc_mem_nhds hℓc hcr,C,le_trans (abs_nonneg D) (le_max_left _ _),?_⟩
  filter_upwards [hB.eventually_const_lt hRd] with j hj
  have hb := hbound (B j) (H j) (U j) (y j) (v j) hj (hy j) (hymin j)
  intro t ht
  have htB : t∈Icc a (B j) := ⟨hℓ.le.trans ht.1,ht.2.trans (hrR.le.trans hj.le)⟩
  have hl := (hy j t htB).1
  have hlow := hD (mem_image_of_mem _ ht)
  have hhi := hb t ht
  rw [abs_le]
  constructor
  · have hh : |D|≤C := le_max_left _ _
    linarith [neg_abs_le (L t),le_abs_self D]
  · exact hhi.trans ((le_abs_self M).trans (le_max_right _ _))

end Brezis.RadialEnergy
