import ActualRadialHeightData
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Literal sequences of actual high scalar windows and spatial scales. -/
structure KOWindowSequence (F : ℝ→ℝ) (S : ℝ) where
  l : ℕ→ℝ
  r : ℕ→ℝ
  c : ℕ→ℝ
  P : ℕ→ℝ
  h : ℕ→ℝ
  ordered : ∀ j,S≤l j ∧ l j<r j ∧ c j=(l j+r j)/2 ∧ P j=Real.sqrt (2*F (c j)) ∧ 0<P j ∧ 0<h j
  high : Tendsto l atTop atTop
  smallScale : Tendsto h atTop (𝓝 0)
  smallHeightScale : Tendsto (fun j=>P j*h j/(r j-l j)) atTop (𝓝 0)
  smallGapScale : Tendsto (fun j=>koCubicTail F (l j)/h j) atTop (𝓝 0)
  smallVariation : Tendsto (fun j=>(F (r j)-F (l j))/F (c j)) atTop (𝓝 0)

/-- Choose late dyadic record windows and an explicit intermediate radial
    scale. With N=j+1, the scale is width*N/v², so cubic-tail / scale
    is O(1/v) and scaled-height / width is O(N/v). -/
theorem ko_annulus_window_sequence (F : ℝ→ℝ) (T S : ℝ)
    (hTS : T≤S) (hFc : Continuous F)
    (hFm : MonotoneOn F (Ici T)) (hFp : ∀ t≥T,0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume) :
    Nonempty (KOWindowSequence F S) := by
  let a := 1+|F S|
  have ha : 0<a := by dsimp [a]; positivity
  have haF : F S≤a^2 := by dsimp [a]; nlinarith [abs_nonneg (F S),le_abs_self (F S)]
  have hSm := hFm.mono (Ici_subset_Ici.mpr hTS)
  have hI' := hI.mono_set (Ici_subset_Ici.mpr hTS)
  have hSp : ∀ t≥S,0<F t := fun t ht=>hFp t (hTS.trans ht)
  obtain ⟨y,hy,hFy,hym,hyL⟩ := ko_dyadic_levels F S a ha hFc hSm
    (ko_primitive_tendsto F T hFm hFp hI) haF
  let b := fun i : ℕ=>(y (i+1)-y i)/(a*(2:ℝ)^i)
  have hb : ∀ i,0<b i := fun i=>div_pos (sub_pos.mpr (hym (Nat.lt_succ_self i))) (by positivity)
  have hbL : Tendsto b atTop (𝓝 0) := ko_dyadic_widths_zero F S a ha hSm hSp hI' y hy hFy hym hyL
  choose m hm hmrec using late_tail_maximum b hb hbL
  have hmL : Tendsto m atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (hm j)
  let v := fun j=>a*(2:ℝ)^(m j)
  let N := fun j : ℕ=>j+1
  have hv : ∀ j,0<v j := fun j=>by dsimp [v]; positivity
  have hN : ∀ j,0<(N j:ℝ) := fun j=>by dsimp [N]; positivity
  have hvL : Tendsto v atTop atTop := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop ha).comp hmL
  have hNv : Tendsto (fun j=>(N j:ℝ)/v j) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)
    have hh : Tendsto (fun j : ℕ=>((j:ℝ)+1)/(a*(2:ℝ)^j)) atTop (𝓝 0) := by
      have h := (h1.add h0).div_const a
      convert h using 1
      · funext j
        simp only [pow_one,pow_zero]
        field_simp [ha.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
      · simp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    · intro j
      exact div_nonneg (hN j).le (hv j).le
    · intro j
      dsimp [N,v]
      push_cast
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (hm j)) ha.le)
  have hI3 := koCubic_integrable F S hSm hSp hFc hI'
  have hex : ∀ j,∃ l r : ℝ,y (m j)≤l ∧ l<r ∧ r≤y (m j+1) ∧
      (y (m j+1)-y (m j))/(N j:ℝ)≤r-l ∧
      (v j)^2≤F l ∧ F r≤4*(v j)^2 ∧
      F r-F l=3*(v j)^2/(N j:ℝ) ∧
      koCubicTail F (y (m j))≤(4/3:ℝ)*(N j:ℝ)*(r-l)/(v j)^3 := by
    intro j
    exact dyadic_record_window F S a ha hFc hSm hSp hI3 y hy hFy hym hyL
      (m j) (N j) (by dsimp [N]; omega) (hmrec j)
  choose l r hr using hex
  let c := fun j=>(l j+r j)/2
  let P := fun j=>Real.sqrt (2*F (c j))
  let h := fun j=>(r j-l j)/v j*((N j:ℝ)/v j)
  have hSl : ∀ j,S≤l j := fun j=>(hy _).trans (hr j).1
  have hwidth : ∀ j,0<r j-l j := fun j=>sub_pos.mpr (hr j).2.1
  have hcl : ∀ j,l j≤c j := fun j=>by dsimp [c]; linarith [hwidth j]
  have hcr : ∀ j,c j≤r j := fun j=>by dsimp [c]; linarith [hwidth j]
  have hFc' : ∀ j,0<F (c j) := fun j=>hSp _ ((hSl j).trans (hcl j))
  have hP : ∀ j,0<P j := fun j=>Real.sqrt_pos.mpr (by have := hFc' j; positivity)
  have hh : ∀ j,0<h j := fun j=>mul_pos (div_pos (hwidth j) (hv j)) (div_pos (hN j) (hv j))
  have hFinterval : ∀ j,(v j)^2≤F (c j) ∧ F (c j)≤4*(v j)^2 := by
    intro j
    exact ⟨(hr j).2.2.2.2.1.trans (hSm (hSl j) ((hSl j).trans (hcl j)) (hcl j)),
      (hSm ((hSl j).trans (hcl j)) ((hSl j).trans (hr j).2.1.le) (hcr j)).trans (hr j).2.2.2.2.2.1⟩
  have hPupper : ∀ j,P j≤3*v j := by
    intro j
    apply (sq_le_sq₀ (hP j).le (by positivity)).mp
    have he : (P j)^2=2*F (c j) := Real.sq_sqrt (by have := hFc' j; positivity)
    rw [he]
    nlinarith [(hFinterval j).2,sq_nonneg (v j)]
  have hwidthL : Tendsto (fun j=>(r j-l j)/v j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hbL.comp hmL)
    · intro j
      exact div_nonneg (hwidth j).le (hv j).le
    · intro j
      exact div_le_div_of_nonneg_right (by linarith [(hr j).1,(hr j).2.2.1]) (hv j).le
  have hhL : Tendsto h atTop (𝓝 0) := by simpa [h] using hwidthL.mul hNv
  have hheight : Tendsto (fun j=>P j*h j/(r j-l j)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hNv.const_mul (3:ℝ))
    · intro j
      exact div_nonneg (mul_nonneg (hP j).le (hh j).le) (hwidth j).le
    · intro j
      have he : P j*h j/(r j-l j)=(P j/v j)*((N j:ℝ)/v j) := by
        dsimp [h]; field_simp [(hv j).ne',(hwidth j).ne']
      change P j*h j/(r j-l j)≤3*((N j:ℝ)/v j)
      rw [he]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hv j)).mpr (hPupper j)) (by positivity)
  have hgap : Tendsto (fun j=>koCubicTail F (l j)/h j) atTop (𝓝 0) := by
    have hInv := (tendsto_inv_atTop_zero.comp hvL).const_mul (4/3:ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hInv)
    · intro j
      exact div_nonneg (koCubicTail_nonneg F (l j)) (hh j).le
    · intro j
      have htail := (koCubicTail_antitone F S hI3 (hy _) (hSl j) (hr j).1).trans
        (hr j).2.2.2.2.2.2.2
      have he : ((4/3:ℝ)*(N j:ℝ)*(r j-l j)/(v j)^3)/h j=(4/3:ℝ)*(v j)⁻¹ := by
        dsimp [h]
        field_simp [(hv j).ne',(hwidth j).ne',(hN j).ne']
      exact (div_le_div_of_nonneg_right htail (hh j).le).trans_eq he
  have hvar : Tendsto (fun j=>(F (r j)-F (l j))/F (c j)) atTop (𝓝 0) := by
    have hNlim : Tendsto (fun j=>(N j:ℝ)) atTop atTop := by
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hinv := (tendsto_inv_atTop_zero.comp hNlim).const_mul (3:ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hinv)
    · intro j
      exact div_nonneg (sub_nonneg.mpr (hSm (hSl j) ((hSl j).trans (hr j).2.1.le) (hr j).2.1.le)) (hFc' j).le
    · intro j
      change (F (r j)-F (l j))/F (c j)≤3*(N j:ℝ)⁻¹
      rw [(hr j).2.2.2.2.2.2.1]
      apply (div_le_iff₀ (hFc' j)).mpr
      rw [div_eq_mul_inv]
      have h := mul_le_mul_of_nonneg_left (hFinterval j).1 (show 0≤(3:ℝ)/(N j:ℝ) by positivity)
      convert h using 1 <;> ring
  exact ⟨⟨l,r,c,P,h,fun j=>⟨hSl j,(hr j).2.1,rfl,rfl,hP j,hh j⟩,
    tendsto_atTop_mono (fun j=>(hr j).1) (hyL.comp hmL),hhL,hheight,hgap,hvar⟩⟩

end Brezis.RadialEnergy
