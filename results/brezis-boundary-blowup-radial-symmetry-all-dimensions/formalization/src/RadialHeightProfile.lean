import RadialHeightInverse

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Literal inverse-height speed and energy-deficit ODE. Both are derived
    from the actual original radial solution and positive velocity. -/
theorem radial_height_profile (F f y v : ℝ→ℝ) (m : ℕ) (T a d : ℝ)
    (ha : 0<a) (had : a<d)
    (hF : ∀ t,HasDerivAt F (f t) t) (hf : ∀ t≥T,0≤f t)
    (hj : ∀ t∈Ioo a d,HasDerivAt y (v t) t ∧
        HasDerivAt v (f (y t)-(m:ℝ)/t*v t) t)
    (hlim : Tendsto y (𝓝[<] d) atTop) :
    ∃ (b S : ℝ) (R p g : ℝ→ℝ),a<b ∧ b<d ∧ T<S ∧
      (∀ s≥S,R s∈Ioo b d ∧ y (R s)=s ∧ p s=v (R s) ∧ 0<p s ∧
        g s=F s-(p s)^2/2 ∧ HasDerivAt R ((p s)⁻¹) s ∧
        HasDerivAt g ((m:ℝ)/R s*p s) s) ∧
      StrictMonoOn R (Ici S) ∧ StrictMonoOn y (Ioo b d) ∧
      (∀ t∈Ioo b d,0<v t) ∧ Tendsto R atTop (𝓝 d) := by
  obtain ⟨c,hc,hcv,hym⟩ := radial_eventual_increase F f y v m T a d ha had hF hf hj hlim
  let b := (c+d)/2
  have hcb : c<b := by dsimp [b]; linarith [hc.2]
  have hbd : b<d := by dsimp [b]; linarith [hc.2]
  have hab : a<b := hc.1.trans hcb
  obtain ⟨R,hR,hRd,hRm,hRl⟩ := radial_height_inverse y v c b d hcb hbd hym
    (fun t ht=>⟨(hj t ⟨hc.1.trans ht.1,ht.2⟩).1,(hcv t ht).2⟩) hlim
  let S := max T (y b)+1
  have hS : T<S := by dsimp [S]; linarith [le_max_left T (y b)]
  have hSy : y b<S := by dsimp [S]; linarith [le_max_right T (y b)]
  let p := fun s=>v (R s)
  let g := fun s=>F s-(p s)^2/2
  refine ⟨b,S,R,p,g,hab,hbd,hS,?_,hRm.mono (fun s hs=>hSy.trans_le hs),
    hym.mono (fun t ht=>⟨hcb.trans ht.1,ht.2⟩),fun t ht=>(hcv t ⟨hcb.trans ht.1,ht.2⟩).2,hRl⟩
  intro s hs
  have hs' := hSy.trans_le hs
  obtain ⟨hRs,hys⟩ := hR s hs'
  have hpr : 0<p s := (hcv (R s) ⟨hcb.trans hRs.1,hRs.2⟩).2
  have hRjet := hRd s hs'
  have hrJ : R s∈Ioo a d := ⟨hab.trans hRs.1,hRs.2⟩
  have hp := ((hj (R s) hrJ).2.comp s hRjet)
  have he : HasDerivAt p ((f s-(m:ℝ)/R s*p s)*(p s)⁻¹) s := by
    simpa only [p,Function.comp_def,hys] using hp
  have hg := (hF s).sub ((he.pow 2).div_const 2)
  refine ⟨hRs,hys,rfl,hpr,rfl,hRjet,?_⟩
  convert hg using 1
  norm_num
  field_simp [hpr.ne']
  ring

end Brezis.RadialEnergy
