import RadialTerminalCrossing

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- The locally bounded limit of genuine large-terminal-value finite
    radial solutions is a genuine boundary blowup solution. -/
theorem radial_lower_limit_blowup (F f : ℝ→ℝ) (m : ℕ) (a c d : ℝ)
    (ha : 0<a) (hac : a<c) (hcd : c<d)
    (hF : ∀ t,HasDerivAt F (f t) t) (hf : ∀ t,0≤f t)
    (B : ℕ→ℝ) (y v : ℕ→ℝ→ℝ) (Y : ℝ→ℝ)
    (hB : Tendsto B atTop (𝓝 d)) (hBd : ∀ j,B j≤d)
    (hYb : Tendsto (fun j=>y j (B j)) atTop atTop)
    (hjet : ∀ j t,t∈Icc a (B j)→HasDerivAt (y j) (v j t) t ∧
        HasDerivAt (v j) (f (y j t)-(m:ℝ)/t*v j t) t)
    (hbound : ∃ C≥0,∀ᶠ j in atTop,|y j c|≤C ∧ |v j c|≤C)
    (hlim : ∀ t∈Ioo a d,Tendsto (fun j=>y j t) atTop (𝓝 (Y t))) :
    Tendsto Y (𝓝[<] d) atTop := by
  obtain ⟨C,hC,hCb⟩ := hbound
  have hFm := radial_primitive_monotonic F f hF hf
  let E := C^2/2-F (-C)
  have hE : ∀ᶠ j in atTop,(v j c)^2/2-F (y j c)≤E := by
    filter_upwards [hCb] with j hj
    have hh := (sq_le_sq₀ (abs_nonneg _) hC).mpr hj.2
    rw [sq_abs] at hh
    have hFle := hFm (abs_le.mp hj.1).1
    dsimp [E]
    linarith
  apply Filter.tendsto_atTop.mpr
  intro M
  let K := max M C+1
  have hKM : M≤K := by dsimp [K]; linarith [le_max_left M C]
  have hKC : C<K := by dsimp [K]; linarith [le_max_right M C]
  let D := Real.sqrt (max 0 (2*(E+F (K+1))))+1
  have hD : 0<D := by dsimp [D]; positivity
  have hDE : 2*(E+F (K+1))≤D^2 := by
    dsimp [D]
    nlinarith [Real.sq_sqrt (le_max_left (0:ℝ) (2*(E+F (K+1)))),
      Real.sqrt_nonneg (max 0 (2*(E+F (K+1)))),le_max_right (0:ℝ) (2*(E+F (K+1)))]
  let R := max c (d-1/D)
  have hRd : R<d := max_lt hcd (sub_lt_self _ (by positivity))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hRd),self_mem_nhdsWithin] with t ht htD
  have hct : c<t := (le_max_left _ _).trans_lt (Set.mem_Ioi.mp ht)
  have htI : t∈Ioo a d := ⟨hac.trans hct,htD⟩
  have hnear : d-1/D≤t := (le_max_right _ _).trans (Set.mem_Ioi.mp ht).le
  apply hKM.trans
  apply ge_of_tendsto (hlim t htI)
  filter_upwards [hCb,hE,hB.eventually_const_lt htD,
    Filter.tendsto_atTop.mp hYb (K+2)] with j hj hEj hb hby
  have hBc : c<B j := hct.trans hb
  have hYc : y j c<K := (le_abs_self _).trans_lt (hj.1.trans_lt hKC)
  have hYbj : K+1<y j (B j) := by linarith
  exact radial_terminal_crossing F f (y j) (v j) m c (B j) K E D
    (ha.trans hac) hBc hD hF hf
    (fun s hs=>hjet j s ⟨hac.le.trans hs.1,hs.2⟩) hYc hYbj hEj hDE
    t ⟨hct.le,hb.le⟩ (by linarith [hBd j])

end Brezis.RadialEnergy
