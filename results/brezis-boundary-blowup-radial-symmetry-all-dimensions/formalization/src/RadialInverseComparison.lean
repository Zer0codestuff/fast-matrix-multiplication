import RadialVolterraContraction

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Quantitative comparison of actual inverse radii of two large radial
    profiles, derived from both genuine inverse-height energy equations. -/
theorem inverse_radial_profiles_compare (F R₁ R₂ p₁ p₂ g₁ g₂ : ℝ→ℝ) (m : ℕ)
    (T S b d : ℝ) (hb : 0<b) (hTS : T≤S)
    (hF : Continuous F) (hFm : MonotoneOn F (Ici T)) (hFp : ∀ t≥T,0<F t)
    (hI : IntegrableOn (koDensity F) (Ici T) volume)
    (h₁ : ∀ s≥S,b<R₁ s ∧ 0<p₁ s ∧ g₁ s=F s-(p₁ s)^2/2 ∧
        HasDerivAt R₁ ((p₁ s)⁻¹) s ∧ HasDerivAt g₁ ((m:ℝ)/R₁ s*p₁ s) s)
    (h₂ : ∀ s≥S,b<R₂ s ∧ 0<p₂ s ∧ g₂ s=F s-(p₂ s)^2/2 ∧
        HasDerivAt R₂ ((p₂ s)⁻¹) s ∧ HasDerivAt g₂ ((m:ℝ)/R₂ s*p₂ s) s)
    (hR₁ : Tendsto R₁ atTop (𝓝 d)) (hR₂ : Tendsto R₂ atTop (𝓝 d)) :
    ∃ B≥0,∃ A≥S,∀ s≥A,|R₁ s-R₂ s|≤B*koCubicTail F s := by
  have hg₁ := inverse_height_deficit_small F R₁ p₁ g₁ m T S b hb hTS hF hFm hFp hI
    (fun s hs=>⟨(h₁ s hs).1,(h₁ s hs).2.1,(h₁ s hs).2.2.1,(h₁ s hs).2.2.2.2⟩)
  have hg₂ := inverse_height_deficit_small F R₂ p₂ g₂ m T S b hb hTS hF hFm hFp hI
    (fun s hs=>⟨(h₂ s hs).1,(h₂ s hs).2.1,(h₂ s hs).2.2.1,(h₂ s hs).2.2.2.2⟩)
  let Cb := 2*(m:ℝ)/b^2
  have hCb : 0≤Cb := by dsimp [Cb]; positivity
  have hq : Tendsto (fun s=>Cb*(koTail F s)^2) atTop (𝓝 0) := by
    simpa using ((koTail_tendsto_zero F).pow 2).const_mul Cb
  have he := (eventually_ge_atTop S).and ((hg₁ (1/2) (by norm_num)).and
    ((hg₂ (1/2) (by norm_num)).and (hq.eventually_lt_const (by norm_num : (0:ℝ)<1))))
  obtain ⟨A,hA⟩ := eventually_atTop.mp he
  have hSS : S≤A := (hA A le_rfl).1
  have hTA := hTS.trans hSS
  have hspeed : ∀ s≥A,Real.sqrt (F s)≤p₁ s ∧ p₁ s≤2*Real.sqrt (F s) ∧
      Real.sqrt (F s)≤p₂ s ∧ p₂ s≤2*Real.sqrt (F s) := by
    intro s hs
    have hh := hA s hs
    have hFsp := hFp s (hTA.trans hs)
    obtain ⟨h1,h1'⟩ := speed_comparable_from_deficit (F s) (p₁ s) (g₁ s) hFsp
      (h₁ s hh.1).2.1 (h₁ s hh.1).2.2.1 (by linarith [hh.2.1])
    obtain ⟨h2,h2'⟩ := speed_comparable_from_deficit (F s) (p₂ s) (g₂ s) hFsp
      (h₂ s hh.1).2.1 (h₂ s hh.1).2.2.1 (by linarith [hh.2.2.1])
    exact ⟨h1,h1',h2,h2'⟩
  let w := fun s=>g₂ s-g₁ s
  let ρ := fun s=>R₁ s-R₂ s
  let α := fun s=>2*(m:ℝ)/(R₂ s*(p₁ s+p₂ s))
  let β := fun s=>(m:ℝ)*p₁ s/(R₁ s*R₂ s)
  let γ := fun s=>2/(p₁ s*p₂ s*(p₁ s+p₂ s))
  have hR₁c : ContinuousOn R₁ (Ici A) := fun s hs=>(h₁ s (hSS.trans hs)).2.2.2.1.continuousAt.continuousWithinAt
  have hR₂c : ContinuousOn R₂ (Ici A) := fun s hs=>(h₂ s (hSS.trans hs)).2.2.2.1.continuousAt.continuousWithinAt
  have hg₁c : ContinuousOn g₁ (Ici A) := fun s hs=>(h₁ s (hSS.trans hs)).2.2.2.2.continuousAt.continuousWithinAt
  have hg₂c : ContinuousOn g₂ (Ici A) := fun s hs=>(h₂ s (hSS.trans hs)).2.2.2.2.continuousAt.continuousWithinAt
  have hp₁c : ContinuousOn p₁ (Ici A) := by
    apply ((continuousOn_const.mul (hF.continuousOn.sub hg₁c)).sqrt : ContinuousOn
      (fun t=>Real.sqrt (2*(F t-g₁ t))) (Ici A)).congr
    intro t ht
    change p₁ t=Real.sqrt (2*(F t-g₁ t))
    rw [(h₁ t (hSS.trans ht)).2.2.1,show 2*(F t-(F t-p₁ t^2/2))=p₁ t^2 by ring,
      Real.sqrt_sq (h₁ t (hSS.trans ht)).2.1.le]
  have hp₂c : ContinuousOn p₂ (Ici A) := by
    apply ((continuousOn_const.mul (hF.continuousOn.sub hg₂c)).sqrt : ContinuousOn
      (fun t=>Real.sqrt (2*(F t-g₂ t))) (Ici A)).congr
    intro t ht
    change p₂ t=Real.sqrt (2*(F t-g₂ t))
    rw [(h₂ t (hSS.trans ht)).2.2.1,show 2*(F t-(F t-p₂ t^2/2))=p₂ t^2 by ring,
      Real.sqrt_sq (h₂ t (hSS.trans ht)).2.1.le]
  have hβc : ContinuousOn β (Ici A) := (continuousOn_const.mul hp₁c).div
    (hR₁c.mul hR₂c) (fun s hs=>mul_ne_zero
      (hb.trans (h₁ s (hSS.trans hs)).1).ne' (hb.trans (h₂ s (hSS.trans hs)).1).ne')
  have hγc : ContinuousOn γ (Ici A) := continuousOn_const.div
    ((hp₁c.mul hp₂c).mul (hp₁c.add hp₂c)) (fun s hs=>mul_ne_zero
      (mul_ne_zero (h₁ s (hSS.trans hs)).2.1.ne' (h₂ s (hSS.trans hs)).2.1.ne')
      (add_pos (h₁ s (hSS.trans hs)).2.1 (h₂ s (hSS.trans hs)).2.1).ne')
  have hj : ∀ s≥A,HasDerivAt w (-α s*w s+β s*ρ s) s ∧
      HasDerivAt ρ (-(γ s*w s)) s := by
    intro s hs
    obtain ⟨hr1,hp1,hg1,hRd1,hgd1⟩ := h₁ s (hSS.trans hs)
    obtain ⟨hr2,hp2,hg2,hRd2,hgd2⟩ := h₂ s (hSS.trans hs)
    have h := inverse_difference_jet (p₁ s) (p₂ s) (R₁ s) (R₂ s) (g₁ s) (g₂ s)
      (F s) (m:ℝ) hp1 hp2 (hb.trans hr1) (hb.trans hr2) (by linarith) (by linarith)
    constructor
    · have h' := hgd2.sub hgd1
      convert h' using 1
      dsimp [α,β,w,ρ]
      rw [←h.1]
      ring
    · have h' := hRd1.sub hRd2
      convert h' using 1
      dsimp [γ,w]
      rw [←neg_mul,←h.2]
      simp only [one_div]
  have hbounds : ∀ s≥A,0≤α s ∧ 0≤β s ∧ 0≤γ s ∧
      β s≤Cb*Real.sqrt (F s) ∧ γ s≤1*(koDensity F s)^3 := by
    intro s hs
    obtain ⟨hr1,hp1,_,_,_⟩ := h₁ s (hSS.trans hs)
    obtain ⟨hr2,hp2,_,_,_⟩ := h₂ s (hSS.trans hs)
    have hr1p := hb.trans hr1
    have hr2p := hb.trans hr2
    have hFsp := hFp s (hTA.trans hs)
    let u := Real.sqrt (F s)
    have hu : 0<u := Real.sqrt_pos.mpr hFsp
    obtain ⟨hp1l,hp1u,hp2l,hp2u⟩ := hspeed s hs
    refine ⟨by dsimp [α]; positivity,by dsimp [β]; positivity,by dsimp [γ]; positivity,?_,?_⟩
    · have hprod : b^2≤R₁ s*R₂ s := by rw [pow_two]; exact mul_le_mul hr1.le hr2.le hb.le hr1p.le
      dsimp only [β,Cb]
      calc
        _ ≤ ((m:ℝ)*(2*u))/(R₁ s*R₂ s) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp1u (by positivity)) (by positivity)
        _ ≤ ((m:ℝ)*(2*u))/(b^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
        _ = _ := by dsimp [u]; ring
    · have hpp : u*u≤p₁ s*p₂ s := mul_le_mul hp1l hp2l hu.le hp1.le
      have hsum : u+u≤p₁ s+p₂ s := add_le_add hp1l hp2l
      have hden : 2*u^3≤p₁ s*p₂ s*(p₁ s+p₂ s) := by
        calc
          _ = u*u*(u+u) := by ring
          _ ≤ _ := mul_le_mul hpp hsum (by positivity) (by positivity)
      dsimp only [γ,koDensity]
      calc
        _ ≤ 2/(2*u^3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = _ := by dsimp [u]; field_simp [hu.ne']
  have hρlim : Tendsto ρ atTop (𝓝 0) := by simpa [ρ] using hR₁.sub hR₂
  have hwb : ∀ s≥A,|w s|≤1*F s := by
    intro s hs
    exact (abs_sub _ _).trans (by have hh:=hA s hs; linarith [hh.2.1,hh.2.2.1])
  obtain ⟨B,hB,hres⟩ := inverse_radial_volterra_bound F w ρ α β γ A Cb 1 1
    hCb (by norm_num) (by norm_num) hF (hFm.mono (Ici_subset_Ici.mpr hTA))
    (fun s hs=>hFp s (hTA.trans hs)) (hI.mono_set (Ici_subset_Ici.mpr hTA))
    hβc hγc hbounds (fun s hs=>(hj s hs).1) (fun s hs=>(hj s hs).2) hρlim hwb
    (by simpa only [mul_one] using (hA A le_rfl).2.2.2)
  exact ⟨B,hB,A,hSS,fun s hs=>by simpa [ρ] using (hres s hs).2⟩

end Brezis.RadialEnergy
