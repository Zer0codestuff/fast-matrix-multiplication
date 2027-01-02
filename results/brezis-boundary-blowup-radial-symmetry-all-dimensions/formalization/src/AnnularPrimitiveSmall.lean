import AnnularRescaleValues

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every bounded rescaled scalar-height set remains in the selected
    original window, and the actual rescaled primitive is nonnegative
    and uniformly vanishing there. -/
theorem annular_primitive_small (F : ℝ→ℝ) (S a : ℝ)
    (Q : RadialEnergy.KOWindowSequence F S) (r₀ : ℕ→ℝ) (u : V→ℝ)
    (hFm : MonotoneOn F (Ici S)) (hFp : ∀ s≥S,0<F s)
    (hvalues : ∀ (B : ℝ),0<B→∀ (δ : ℝ),0<δ→∀ᶠ j in atTop,∀ x : V,
      |‖x‖-r₀ j|≤B*Q.h j→‖x‖∈Ioo a 1 ∧
        |u x-Q.c j-Q.P j*(‖x‖-r₀ j)|≤δ*Q.P j*Q.h j)
    (m : ℕ→ℕ) (hm : Tendsto m atTop atTop) (x : ℕ→V)
    (hx : ∀ j,|‖x j‖-r₀ (m j)|≤Q.h (m j)/2) :
    let ε := fun j=>(F (Q.r (m j))-F (Q.l (m j)))/(Q.P (m j))^2
    (∀ j,0≤ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (B : ℝ),0<B→∀ᶠ j in atTop,∀ t∈Icc (-B) B,
        S≤u (x j)+Q.P (m j)*Q.h (m j)*t ∧
        0≤annulusPrimitive F (u (x j)) (Q.P (m j)) (Q.h (m j)) (Q.l (m j)) t ∧
        annulusPrimitive F (u (x j)) (Q.P (m j)) (Q.h (m j)) (Q.l (m j)) t≤ε j := by
  let ε := fun j=>(F (Q.r (m j))-F (Q.l (m j)))/(Q.P (m j))^2
  have hε0 : ∀ j,0≤ε j := by
    intro j
    let k := m j
    obtain ⟨hl,hr,_,_,hp,hh⟩ := Q.ordered k
    exact div_nonneg (sub_nonneg.mpr (hFm hl (hl.trans hr.le) hr.le)) (sq_nonneg _)
  have heq : ∀ j,ε j=((F (Q.r (m j))-F (Q.l (m j)))/F (Q.c (m j)))/2 := by
    intro j
    let k := m j
    obtain ⟨hl,hr,_,he,hp,hh⟩ := Q.ordered k
    have hc := (RadialEnergy.window_center_mem F S Q k).1
    have hFc := hFp (Q.c k) (hl.trans hc)
    change (F (Q.r k)-F (Q.l k))/(Q.P k)^2 = ((F (Q.r k)-F (Q.l k))/F (Q.c k))/2
    rw [he,Real.sq_sqrt (by positivity : 0≤2*F (Q.c k)),div_div,mul_comm 2 (F (Q.c k))]
  have hεL : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_div] using ((Q.smallVariation.comp hm).div_const (2:ℝ) |>.congr (fun j=>(heq j).symm))
  refine ⟨hε0,hεL,?_⟩
  intro B hB
  filter_upwards [hm.eventually (hvalues 1 one_pos (1/2:ℝ) (by norm_num)),
    hm.eventually (RadialEnergy.window_scaled_height_mem F S Q (B+1) (by positivity))] with j hval hwin
  let k := m j
  obtain ⟨hl,hr,_,he,hp,hh⟩ := Q.ordered k
  have hrad : |‖x j‖-r₀ k|≤1*Q.h k := (hx j).trans (by linarith)
  have hv := (hval (x j) hrad).2
  have hP0h : 0<Q.P k*Q.h k := mul_pos hp hh
  have hcenter : |u (x j)-Q.c k|≤Q.P k*Q.h k := by
    have ht := abs_add_le (u (x j)-Q.c k-Q.P k*(‖x j‖-r₀ k)) (Q.P k*(‖x j‖-r₀ k))
    rw [sub_add_cancel,abs_mul,abs_of_pos hp] at ht
    exact ht.trans (by nlinarith [mul_le_mul_of_nonneg_left (hx j) hp.le])
  intro t ht
  let ξ := (u (x j)-Q.c k)/(Q.P k*Q.h k)+t
  have hξ : |ξ|≤B+1 := by
    have hd : |(u (x j)-Q.c k)/(Q.P k*Q.h k)|≤1 := by
      rw [abs_div,abs_of_pos hP0h]
      exact (div_le_one hP0h).mpr hcenter
    exact (abs_add_le _ _).trans (by linarith [abs_le.mpr ht])
  have hmem := hwin ξ (abs_le.mp hξ)
  have heq' : Q.c k+Q.P k*Q.h k*ξ=u (x j)+Q.P k*Q.h k*t := by
    dsimp [ξ]
    field_simp [hp.ne',hh.ne']
    ring
  rw [heq'] at hmem
  have hheight : S≤u (x j)+Q.P k*Q.h k*t := hl.trans hmem.1
  have hF1 := hFm hl hheight hmem.1
  have hF2 := hFm hheight (hl.trans hr.le) hmem.2
  refine ⟨hheight,?_,?_⟩
  · exact div_nonneg (sub_nonneg.mpr hF1) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hF2 _) (sq_nonneg _)

end Brezis
