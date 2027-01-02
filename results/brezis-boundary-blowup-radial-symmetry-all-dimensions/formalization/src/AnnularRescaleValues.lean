import AnnularNormLinearization

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every sequence of centers in the shrinking annuli gives actual
    uniformly convergent affine normalized values on each fixed ball. -/
theorem annular_rescale_values (F : ℝ→ℝ) (S a : ℝ)
    (Q : RadialEnergy.KOWindowSequence F S) (r₀ : ℕ→ℝ) (u : V→ℝ)
    (hvalues : ∀ (B : ℝ),0<B→∀ (δ : ℝ),0<δ→∀ᶠ j in atTop,∀ x : V,
      |‖x‖-r₀ j|≤B*Q.h j→‖x‖∈Ioo a 1 ∧
        |u x-Q.c j-Q.P j*(‖x‖-r₀ j)|≤δ*Q.P j*Q.h j)
    (m : ℕ→ℕ) (hm : Tendsto m atTop atTop) (x : ℕ→V) (e : V)
    (he : ‖e‖=1) (hxlim : Tendsto x atTop (𝓝 e))
    (hx : ∀ j,|‖x j‖-r₀ (m j)|≤Q.h (m j)/2) :
    ∀ (B : ℝ),0<B→∀ (δ : ℝ),0<δ→∀ᶠ j in atTop,∀ z : V,‖z‖≤B →
      ‖Q.h (m j) • z+x j‖∈Ioo a 1 ∧
      |annulusRescale u (x j) (Q.P (m j)) (Q.h (m j)) z-⟪e,z⟫_ℝ|≤δ := by
  intro B hB δ hδ
  have hn : Tendsto (fun j=>2*B*‖x j-e‖+Q.h (m j)*B^2) atTop (𝓝 0) := by
    have hh := ((hxlim.sub (show Tendsto (fun _ : ℕ=>e) atTop (𝓝 e) from tendsto_const_nhds)).norm.const_mul (2*B)).add
      ((Q.smallScale.comp hm).mul_const (B^2))
    simpa using hh
  filter_upwards [hm.eventually (hvalues (B+1) (by positivity) (δ/4) (by positivity)),
    hn.eventually_lt_const (show 0<δ/2 by positivity)] with j hval herr
  let k := m j
  obtain ⟨_,_,_,_,hp,hh⟩ := Q.ordered k
  intro z hz
  let X := Q.h k • z+x j
  have hrad : |‖X‖-r₀ k|≤(B+1)*Q.h k := by
    have h1 := abs_norm_sub_norm_le X (x j)
    have hX : X-x j=Q.h k • z := by dsimp [X]; abel
    rw [hX,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at h1
    have h2 := abs_add_le (‖X‖-‖x j‖) (‖x j‖-r₀ k)
    rw [show ‖X‖-‖x j‖+(‖x j‖-r₀ k)=‖X‖-r₀ k by ring] at h2
    exact h2.trans (by nlinarith [hx j,mul_le_mul_of_nonneg_left hz hh.le])
  have hrad0 : |‖x j‖-r₀ k|≤(B+1)*Q.h k := (hx j).trans (by nlinarith)
  obtain ⟨hXi,hXa⟩ := hval X hrad
  obtain ⟨hxi,hxa⟩ := hval (x j) hrad0
  have hl : |(u X-u (x j))/(Q.P k*Q.h k)-(‖X‖-‖x j‖)/Q.h k|≤δ/2 := by
    have h1 := abs_sub (u X-Q.c k-Q.P k*(‖X‖-r₀ k)) (u (x j)-Q.c k-Q.P k*(‖x j‖-r₀ k))
    have h2 : |u X-u (x j)-Q.P k*(‖X‖-‖x j‖)|≤δ/2*Q.P k*Q.h k := by
      convert h1.trans (show |u X-Q.c k-Q.P k*(‖X‖-r₀ k)|+
         |u (x j)-Q.c k-Q.P k*(‖x j‖-r₀ k)|≤δ/2*Q.P k*Q.h k from by nlinarith)
        using 1
      ring
    have heq : (u X-u (x j))/(Q.P k*Q.h k)-(‖X‖-‖x j‖)/Q.h k=
        (u X-u (x j)-Q.P k*(‖X‖-‖x j‖))/(Q.P k*Q.h k) := by
      field_simp [hp.ne',hh.ne']
    rw [heq,abs_div,abs_of_pos (mul_pos hp hh)]
    exact (div_le_iff₀ (mul_pos hp hh)).mpr (by nlinarith)
  have he' := annular_norm_linearization (x j) e z (Q.h k) B hh hB.le he hz
  refine ⟨hXi,?_⟩
  have htri := abs_add_le ((u X-u (x j))/(Q.P k*Q.h k)-(‖X‖-‖x j‖)/Q.h k)
    ((‖X‖-‖x j‖)/Q.h k-⟪e,z⟫_ℝ)
  rw [show (u X-u (x j))/(Q.P k*Q.h k)-(‖X‖-‖x j‖)/Q.h k+
      ((‖X‖-‖x j‖)/Q.h k-⟪e,z⟫_ℝ)=(u X-u (x j))/(Q.P k*Q.h k)-⟪e,z⟫_ℝ by ring] at htri
  change |(u X-u (x j))/(Q.P k*Q.h k)-⟪e,z⟫_ℝ|≤δ
  change 2*B*‖x j-e‖+Q.h k*B^2<δ/2 at herr
  change |(‖X‖-‖x j‖)/Q.h k-⟪e,z⟫_ℝ|≤2*B*‖x j-e‖+Q.h k*B^2 at he'
  exact htri.trans (by linarith)

end Brezis
