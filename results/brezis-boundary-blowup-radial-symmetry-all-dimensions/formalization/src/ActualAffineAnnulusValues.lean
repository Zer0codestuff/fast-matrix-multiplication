import RadialWindowLinearization

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

/-- Strengthen the lower endpoint of the already proved radial height
    data without changing any of its actual functions. -/
theorem RadialHeightData.later {F y v R p : ℝ→ℝ} {a S S' : ℝ}
    (D : RadialHeightData F y v R p a S) (h : S≤S') :
    RadialHeightData F y v R p a S' :=
  ⟨D.increasing,D.positive,D.derivative,D.large,
    fun t ht=>D.inverse t (h.trans ht),D.radiusLimit,fun t ht=>D.speedBounds t (h.trans ht),D.speedRatio⟩

/-- Selected actual annuli in the original ball, including a uniform
    affine approximation of values and the strict deep radial gap. -/
theorem actual_affine_annulus_values (n : ℕ) (hn : 2≤n) (F f : ℝ→ℝ) (u : E n→ℝ)
    (hf : ContDiff ℝ 1 f) (hKO : KellerOsserman f F) (hu : LargeSolution f u) :
    ∃ (S a : ℝ) (Q : RadialEnergy.KOWindowSequence F S) (r₀ : ℕ→ℝ),
      (∀ t≥S,0≤f t ∧ 0<F t) ∧ Tendsto r₀ atTop (𝓝 (1:ℝ)) ∧
      (∀ j,r₀ j∈Ioo a 1) ∧
      (∀ (B : ℝ),0<B→∀ (δ : ℝ),0<δ→∀ᶠ j in atTop,∀ x : E n,
        |‖x‖-r₀ j|≤B*Q.h j→‖x‖∈Ioo a 1 ∧
        |u x-Q.c j-Q.P j*(‖x‖-r₀ j)|≤δ*Q.P j*Q.h j) ∧
      (∀ᶠ j in atTop,∀ x y : E n,‖x‖=r₀ j→‖y‖≤r₀ j-Q.h j/2→u y<u x) := by
  obtain ⟨a,S,C,Y,V,Z,W,R₁,R₂,p₁,p₂,ha,ha1,hC,D₁,D₂,hcomp,hsq⟩ :=
    actual_radial_height_data n hn F f u hf hKO hu
  obtain ⟨hF,T,hpos,hI⟩ := hKO
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t=>(hF t).continuousAt
  have hFm : MonotoneOn F (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T) hFc.continuousOn
    · intro t ht
      exact (hF t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF t).deriv]
      exact (hpos t (interior_subset ht)).1
  let S' := max S T
  have hSS' : S≤S' := le_max_left _ _
  have hTS' : T≤S' := le_max_right _ _
  have hFmp := hFm.mono (Ici_subset_Ici.mpr hTS')
  have hFpp : ∀ t≥S',0<F t := fun t ht=>(hpos t (hTS'.trans ht)).2
  have hI' := RadialEnergy.koDensity_integrable_Ici F T hI
  obtain ⟨Q⟩ := RadialEnergy.ko_annulus_window_sequence F T S' hTS' hFc hFm (fun t ht=>(hpos t ht).2) hI'
  have D1 := D₁.later hSS'
  have D2 := D₂.later hSS'
  let r₀ := fun j=>R₁ (Q.c j)
  have hc : ∀ j,S'≤Q.c j := fun j=>(Q.ordered j).1.trans (RadialEnergy.window_center_mem F S' Q j).1
  have hr0 : ∀ j,r₀ j∈Ioo a 1 := fun j=>(D1.inverse _ (hc j)).1
  have hr0L : Tendsto r₀ atTop (𝓝 1) := D1.radiusLimit.comp (RadialEnergy.window_center_high F S' Q)
  have hshift1 : Tendsto (fun j=>|R₁ (Q.c j)-r₀ j|/Q.h j) atTop (𝓝 0) := by simp [r₀]
  have hI3 := RadialEnergy.koCubic_integrable F T hFm (fun t ht=>(hpos t ht).2) hFc hI'
  have hshift2 : Tendsto (fun j=>|R₂ (Q.c j)-r₀ j|/Q.h j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using Q.smallGapScale.const_mul C)
    · intro j
      exact div_nonneg (abs_nonneg _) (Q.ordered j).2.2.2.2.2.le
    · intro j
      have hh := (Q.ordered j).2.2.2.2.2
      have h := (hcomp _ (hSS'.trans (hc j))).2
      have htail := RadialEnergy.koCubicTail_antitone F T hI3
        (hTS'.trans (Q.ordered j).1) (hTS'.trans (hc j)) (RadialEnergy.window_center_mem F S' Q j).1
      change |R₂ (Q.c j)-R₁ (Q.c j)|/Q.h j≤C*(RadialEnergy.koCubicTail F (Q.l j)/Q.h j)
      rw [abs_sub_comm,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left htail hC)) hh.le
  have hY := RadialEnergy.radial_window_affine F S' a Q Y V R₁ p₁ r₀ D1 hFmp hFpp hshift1
  have hZ := RadialEnergy.radial_window_affine F S' a Q Z W R₂ p₂ r₀ D2 hFmp hFpp hshift2
  refine ⟨S',a,Q,r₀,fun t ht=>hpos t (hTS'.trans ht),hr0L,hr0,?_,?_⟩
  · intro B hB δ hδ
    filter_upwards [hY B hB δ hδ,hZ B hB δ hδ] with j hy hz
    intro x hx
    let t := (‖x‖-r₀ j)/Q.h j
    have hh := (Q.ordered j).2.2.2.2.2
    have hp := (Q.ordered j).2.2.2.2.1
    have ht : t∈Icc (-B) B := by
      apply abs_le.mp
      dsimp [t]
      rw [abs_div,abs_of_pos hh]
      exact (div_le_iff₀ hh).mpr hx
    have he : r₀ j+Q.h j*t=‖x‖ := by dsimp [t]; field_simp [hh.ne']; ring
    obtain ⟨hyI,hyA⟩ := hy t ht
    obtain ⟨hzI,hzA⟩ := hz t ht
    rw [he] at hyI hyA hzI hzA
    have hε := hsq x hyI
    have he' : Q.P j*Q.h j*t=Q.P j*(‖x‖-r₀ j) := by dsimp [t]; field_simp [hh.ne']
    rw [he'] at hyA hzA
    refine ⟨hyI,?_⟩
    rw [abs_le]
    have h1 := abs_le.mp hyA
    have h2 := abs_le.mp hzA
    constructor <;> linarith [hε.1,hε.2,h1.1,h2.2]
  · have huc : ContinuousOn u (closedBall (0:E n) a) := hu.1.continuousOn.mono
      (fun x hx=>by simp only [mem_closedBall,dist_zero_right] at hx
                    simpa [unitBall,mem_ball,dist_zero_right] using hx.trans_lt ha1)
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E n) a).bddAbove_image huc
    have hcL := RadialEnergy.window_center_high F S' Q
    filter_upwards [hZ 1 one_pos (1/4:ℝ) (by norm_num),Filter.tendsto_atTop.mp hcL (M+1)] with j hz hcm
    obtain ⟨hrI,hrA⟩ := hz (-1/2) (by norm_num)
    have h₀ : Y (r₀ j)=Q.c j := (D1.inverse _ (hc j)).2.1
    have hh := (Q.ordered j).2.2.2.2.2
    have hp := (Q.ordered j).2.2.2.2.1
    have hζ : Z (r₀ j-Q.h j/2)<Q.c j := by
      rw [show r₀ j+Q.h j*(-1/2)=r₀ j-Q.h j/2 by ring] at hrA
      have h := (abs_le.mp hrA).2
      nlinarith [mul_pos hh hp]
    have hra : a<r₀ j-Q.h j/2 := by
      rw [show r₀ j+Q.h j*(-1/2)=r₀ j-Q.h j/2 by ring] at hrI
      exact hrI.1
    intro x y hx hy
    have hxI : ‖x‖∈Ioo a 1 := hx ▸ hr0 j
    have hux : Q.c j≤u x := by have h := (hsq x hxI).1; rwa [hx,h₀] at h
    by_cases hya : ‖y‖≤a
    · have hmem : y∈closedBall (0:E n) a := by simpa [mem_closedBall,dist_zero_right]
      exact (hM (mem_image_of_mem _ hmem)).trans_lt (by linarith)
    · have hyI : ‖y‖∈Ioo a 1 := ⟨lt_of_not_ge hya,hy.trans_lt (by linarith [(hr0 j).2])⟩
      have hZle := D2.increasing.monotoneOn hyI ⟨hra,by linarith [(hr0 j).2]⟩ hy
      exact ((hsq y hyI).2.trans hZle).trans_lt (hζ.trans_le hux)

end Brezis
