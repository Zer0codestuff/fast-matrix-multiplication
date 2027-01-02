import KOAnnulusWindowSequence

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

theorem window_center_mem (F : ℝ→ℝ) (S : ℝ) (Q : KOWindowSequence F S)
    (j : ℕ) : Q.c j∈Icc (Q.l j) (Q.r j) := by
  obtain ⟨_,h,he,_,_,_⟩ := Q.ordered j
  rw [he]
  exact ⟨by linarith,by linarith⟩

theorem window_scaled_height_mem (F : ℝ→ℝ) (S : ℝ) (Q : KOWindowSequence F S)
    (B : ℝ) (hB : 0<B) :
    ∀ᶠ j in atTop,∀ t∈Icc (-B) B,Q.c j+Q.P j*Q.h j*t∈Icc (Q.l j) (Q.r j) := by
  filter_upwards [Q.smallHeightScale.eventually_lt_const (show 0<1/(2*B) by positivity)] with j hj
  obtain ⟨_,hr,he,_,hp,hh⟩ := Q.ordered j
  have hw := sub_pos.mpr hr
  have h2 := (div_lt_iff₀ hw).mp (show Q.P j*Q.h j/(Q.r j-Q.l j)<1/(2*B) from hj)
  have h3 := (lt_div_iff₀ (by positivity : 0<2*B)).mp (show Q.P j*Q.h j<(Q.r j-Q.l j)/(2*B) from by convert h2 using 1; ring)
  intro t ht
  have ht' : |t|≤B := abs_le.mpr ht
  have h4 : |Q.P j*Q.h j*t|≤Q.P j*Q.h j*B := by
    rw [abs_mul,abs_of_pos (mul_pos hp hh)]
    exact mul_le_mul_of_nonneg_left ht' (mul_nonneg hp.le hh.le)
  rw [abs_le] at h4
  rw [he]
  exact ⟨by nlinarith [h4.1],by nlinarith [h4.2]⟩

theorem window_center_high (F : ℝ→ℝ) (S : ℝ) (Q : KOWindowSequence F S) :
    Tendsto Q.c atTop atTop :=
  tendsto_atTop_mono (fun j=>(window_center_mem F S Q j).1) Q.high

/-- Uniform inverse-speed linearization across the entire selected height
    window. Only the exact ratio asymptotic and small primitive variation
    are used; no regularity of f within the window is assumed. -/
theorem window_inverse_speed_uniform (F : ℝ→ℝ) (S a : ℝ) (Q : KOWindowSequence F S)
    (y v R p : ℝ→ℝ) (D : Brezis.RadialHeightData F y v R p a S)
    (hFm : MonotoneOn F (Ici S)) (hFp : ∀ t≥S,0<F t) :
    ∀ δ>0,∀ᶠ j in atTop,∀ s∈Icc (Q.l j) (Q.r j),
      |Q.P j*(p s)⁻¹-1|≤δ := by
  intro δ hδ
  let η := min (1/8:ℝ) (δ/8)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη1 : η≤1/8 := min_le_left _ _
  have hηδ : η≤δ/8 := min_le_right _ _
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp D.speedRatio η hη)
  filter_upwards [Q.high.eventually_ge_atTop A,
    Q.smallVariation.eventually_lt_const hη] with j hj hv
  obtain ⟨hSl,hρ,hcenter,hP,HP,hh⟩ := Q.ordered j
  have hc := window_center_mem F S Q j
  intro s hs
  have hSs : S≤s := hSl.trans hs.1
  have hSc : S≤Q.c j := hSl.trans hc.1
  have hFs := hFp s hSs
  have hFc := hFp (Q.c j) hSc
  have hpd : 0<p s := lt_of_lt_of_le (Real.sqrt_pos.mpr hFs) (D.speedBounds s hSs).1
  have hratio := hA s (hj.trans hs.1)
  change |p s/Real.sqrt (2*F s)-1|<η at hratio
  have hdiff : |F (Q.c j)-F s|≤F (Q.r j)-F (Q.l j) := by
    have hc1 := hFm hSl hSc hc.1
    have hc2 := hFm hSc (hSl.trans hρ.le) hc.2
    have hs1 := hFm hSl hSs hs.1
    have hs2 := hFm hSs (hSl.trans hρ.le) hs.2
    rw [abs_le]
    constructor <;> linarith
  have hdiff' := hdiff.trans (le_of_lt ((div_lt_iff₀ hFc).mp hv))
  have hsqrt := positive_speed_deficit_ratio (F (Q.c j)) (Real.sqrt (2*F s))
      (F (Q.c j)-F s) η hFc (Real.sqrt_pos.mpr (by positivity)) hη.le
      (by rw [Real.sq_sqrt (by positivity : 0≤2*F s)]; ring) hdiff'
  rw [←hP] at hsqrt
  let A := p s/Real.sqrt (2*F s)
  let B := Real.sqrt (2*F s)/Q.P j
  have hAp : 0<A := div_pos hpd (Real.sqrt_pos.mpr (by positivity))
  have hBp : 0<B := div_pos (Real.sqrt_pos.mpr (by positivity)) HP
  have ha := abs_lt.mp hratio
  have hb := abs_le.mp hsqrt
  change -η<A-1 ∧ A-1<η at ha
  change -η≤B-1 ∧ B-1≤η at hb
  have hl : 1-3*η≤A*B := by
    have he := mul_le_mul (show 1-η≤A by linarith [ha.1])
      (show 1-η≤B by linarith [hb.1]) (by linarith) hAp.le
    nlinarith [sq_nonneg η]
  have hu : A*B≤1+3*η := by
    have he := mul_le_mul (show A≤1+η by linarith [ha.2])
      (show B≤1+η by linarith [hb.2]) hBp.le (by linarith [hη.le])
    nlinarith [mul_le_mul_of_nonneg_left (show η≤1 by linarith) hη.le]
  have hAB : A*B=p s/Q.P j := by
    dsimp [A,B]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0<2*F s)).ne',HP.ne']
  have hq : 0<A*B := mul_pos hAp hBp
  have he : Q.P j*(p s)⁻¹=(A*B)⁻¹ := by rw [hAB,inv_div,div_eq_mul_inv]
  rw [he,abs_le,inv_eq_one_div,sub_le_iff_le_add,le_sub_iff_add_le]
  constructor
  · apply (le_div_iff₀ hq).mpr
    have hprod : δ*(A*B)≥3*η := by
      have hh := mul_le_mul_of_nonneg_left hl hδ.le
      have hη' : 3*η≤δ*(1-3*η) := by
        have h1 : (1-3*η)≥1/2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le]
      linarith
    nlinarith
  · apply (div_le_iff₀ hq).mpr
    have hprod : δ*(A*B)≥3*η := by
      have hh := mul_le_mul_of_nonneg_left hl hδ.le
      have h1 : (1-3*η)≥1/2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le]
    nlinarith

end Brezis.RadialEnergy
