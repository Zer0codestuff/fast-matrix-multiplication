import KOAnnulusWindowBounds

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Uniform local affine comparison of the actual inverse radius and
    its spatial center, for all bounded rescaled heights. -/
theorem inverse_window_affine (F : ℝ→ℝ) (S a : ℝ) (Q : KOWindowSequence F S)
    (y v R p : ℝ→ℝ) (r₀ : ℕ→ℝ) (D : Brezis.RadialHeightData F y v R p a S)
    (hFm : MonotoneOn F (Ici S)) (hFp : ∀ t≥S,0<F t)
    (hshift : Tendsto (fun j=>|R (Q.c j)-r₀ j|/Q.h j) atTop (𝓝 0)) :
    ∀ (B : ℝ),0<B→∀ (δ : ℝ),0<δ→∀ᶠ j in atTop,∀ t∈Icc (-B) B,
      Q.c j+Q.P j*Q.h j*t∈Icc (Q.l j) (Q.r j) ∧
      |R (Q.c j+Q.P j*Q.h j*t)-r₀ j-Q.h j*t|≤δ*Q.h j := by
  intro B hB δ hδ
  let η := δ/(4*(B+1))
  have hη : 0<η := by dsimp [η]; positivity
  have hηB : η*B≤δ/4 := by
    dsimp [η]
    have hden : 0<4*(B+1) := by positivity
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hden (by norm_num : (0:ℝ)<4)]
    nlinarith
  filter_upwards [window_scaled_height_mem F S Q B hB,
    window_inverse_speed_uniform F S a Q y v R p D hFm hFp η hη,
    hshift.eventually_lt_const (show 0<δ/2 by positivity)] with j hwin hspeed hshift'
  obtain ⟨hl,hlr,_,_,hp,hh⟩ := Q.ordered j
  let G := fun s=>Q.P j*R s-s
  let g := fun s=>Q.P j*(p s)⁻¹-1
  have hG : ∀ s∈Icc (Q.l j) (Q.r j),HasDerivAt G (g s) s := by
    intro s hs
    exact (((D.inverse s (hl.trans hs.1)).2.2.2).const_mul (Q.P j)).sub (hasDerivAt_id s)
  have hc := window_center_mem F S Q j
  intro t ht
  let s := Q.c j+Q.P j*Q.h j*t
  have hs : s∈Icc (Q.l j) (Q.r j) := hwin t ht
  have hd := scalar_deriv_abs_bound G g (Q.l j) (Q.r j) η hη.le hG hspeed s hs (Q.c j) hc
  change |Q.P j*R s-s-(Q.P j*R (Q.c j)-Q.c j)|≤η*|s-Q.c j| at hd
  have he : |Q.P j*R s-s-(Q.P j*R (Q.c j)-Q.c j)| =
      Q.P j*|R s-R (Q.c j)-Q.h j*t| := by
    dsimp [s]
    rw [show Q.P j*R (Q.c j+Q.P j*Q.h j*t)-(Q.c j+Q.P j*Q.h j*t)-
       (Q.P j*R (Q.c j)-Q.c j)=Q.P j*(R (Q.c j+Q.P j*Q.h j*t)-R (Q.c j)-Q.h j*t) by ring,
      abs_mul,abs_of_pos hp]
  rw [he,show s-Q.c j=Q.P j*Q.h j*t by dsimp [s]; ring,abs_mul,abs_of_pos (mul_pos hp hh)] at hd
  have hd' : |R s-R (Q.c j)-Q.h j*t|≤η*Q.h j*|t| := by
    apply (mul_le_mul_iff_right₀ hp).mp
    convert hd using 1 <;> ring
  have hshift'' : |R (Q.c j)-r₀ j|≤δ/2*Q.h j :=
    (div_le_iff₀ hh).mp hshift'.le
  have htri := abs_add_le (R s-R (Q.c j)-Q.h j*t) (R (Q.c j)-r₀ j)
  rw [show R s-R (Q.c j)-Q.h j*t+(R (Q.c j)-r₀ j)=R s-r₀ j-Q.h j*t by ring] at htri
  have hηt := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (show 0≤η*Q.h j by positivity)
  have hηB' := mul_le_mul_of_nonneg_right hηB hh.le
  exact ⟨hs,htri.trans (by nlinarith)⟩

/-- Genuine original radial profile becomes affine after the selected
    rescaling. The physical points in the entire bounded rescaled
    interval lie inside the original collar for all sufficiently late j. -/
theorem radial_window_affine (F : ℝ→ℝ) (S a : ℝ) (Q : KOWindowSequence F S)
    (y v R p : ℝ→ℝ) (r₀ : ℕ→ℝ) (D : Brezis.RadialHeightData F y v R p a S)
    (hFm : MonotoneOn F (Ici S)) (hFp : ∀ t≥S,0<F t)
    (hshift : Tendsto (fun j=>|R (Q.c j)-r₀ j|/Q.h j) atTop (𝓝 0)) :
    ∀ (B : ℝ),0<B→∀ (δ : ℝ),0<δ→∀ᶠ j in atTop,∀ t∈Icc (-B) B,
      r₀ j+Q.h j*t∈Ioo a 1 ∧ |y (r₀ j+Q.h j*t)-Q.c j-Q.P j*Q.h j*t|≤δ*Q.P j*Q.h j := by
  intro B hB δ hδ
  filter_upwards [inverse_window_affine F S a Q y v R p r₀ D hFm hFp hshift (B+δ) (by positivity)
    (δ/2) (by positivity)] with j hj
  obtain ⟨hl,_,_,_,hp,hh⟩ := Q.ordered j
  intro t ht
  let slo := Q.c j+Q.P j*Q.h j*(t-δ)
  let shi := Q.c j+Q.P j*Q.h j*(t+δ)
  have ht1 : t-δ∈Icc (-(B+δ)) (B+δ) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ht2 : t+δ∈Icc (-(B+δ)) (B+δ) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hslo,hdlo⟩ := hj (t-δ) ht1
  obtain ⟨hshi,hdhi⟩ := hj (t+δ) ht2
  have htlo : R slo<r₀ j+Q.h j*t := by
    have h := (abs_le.mp hdlo).2
    change R slo-r₀ j-Q.h j*(t-δ)≤δ/2*Q.h j at h
    nlinarith [mul_pos hh hδ]
  have hthi : r₀ j+Q.h j*t<R shi := by
    have h := (abs_le.mp hdhi).1
    change -(δ/2*Q.h j)≤R shi-r₀ j-Q.h j*(t+δ) at h
    nlinarith [mul_pos hh hδ]
  have hRlo := D.inverse slo (hl.trans hslo.1)
  have hRhi := D.inverse shi (hl.trans hshi.1)
  have hr : r₀ j+Q.h j*t∈Ioo a 1 := ⟨hRlo.1.1.trans htlo,hthi.trans hRhi.1.2⟩
  have hylo := D.increasing hRlo.1 hr htlo
  have hyhi := D.increasing hr hRhi.1 hthi
  rw [hRlo.2.1] at hylo
  rw [hRhi.2.1] at hyhi
  refine ⟨hr,?_⟩
  rw [abs_le]
  dsimp [slo,shi] at hylo hyhi
  constructor <;> nlinarith

end Brezis.RadialEnergy
