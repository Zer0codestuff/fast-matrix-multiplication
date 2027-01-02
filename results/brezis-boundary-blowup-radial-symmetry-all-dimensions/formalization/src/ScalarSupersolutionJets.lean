import RadialLocalSupersolution

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators ContDiff ENat
namespace Brezis.RadialEnergy

/-- Genuine smooth radial supersolutions satisfy all lower viscosity tests,
    using only their actual two scalar derivatives on an open interval. -/
theorem scalar_super_test_from_jets (f A W v : ℝ→ℝ) (a b t : ℝ)
    (ht : t∈Ioo a b)
    (hj : ∀ s∈Ioo a b,HasDerivAt W (v s) s ∧
       ∃ g,HasDerivAt v g s ∧ g+A s*v s≤f (W s)) :
    ∀ φ : ℝ→ℝ,ContDiffAt ℝ 2 φ t→IsLocalMin (W-φ) t→
      deriv (deriv φ) t+A t*deriv φ t≤f (W t) := by
  intro φ hφ hmin
  obtain ⟨hw,g,hv,hineq⟩ := hj t ht
  have hφd : DifferentiableAt ℝ φ t := hφ.differentiableAt (by norm_num)
  have he : deriv φ t-v t=0 := by
    have hh := (hφd.hasDerivAt.sub hw).deriv
    have hm : IsLocalMax (φ-W) t := by
      filter_upwards [hmin] with x hx
      change W t-φ t≤W x-φ x at hx
      change φ x-W x≤φ t-W t
      linarith
    rw [hm.deriv_eq_zero] at hh
    exact hh.symm
  have hm : IsLocalMax (φ-W) t := by
    filter_upwards [hmin] with x hx
    change W t-φ t≤W x-φ x at hx
    change φ x-W x≤φ t-W t
    linarith
  have hd2 : HasDerivAt (deriv (φ-W)) (deriv (deriv φ) t-g) t := by
    have hφdd : DifferentiableAt ℝ (deriv φ) t := (hφ.derivWithin (m:=1) (by norm_num : (1:ℕ∞ω)+1≤2)).differentiableAt (by norm_num)
    have h := hφdd.hasDerivAt.sub hv
    apply h.congr_of_eventuallyEq
    have hφnear : ∀ᶠ s in 𝓝 t,DifferentiableAt ℝ φ s := by
      filter_upwards [hφ.eventually (by norm_num : (2:ℕ∞ω)≠∞)] with s hs
      exact hs.differentiableAt (by norm_num)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,hφnear] with s hs hφs
    exact (hφs.hasDerivAt.sub (hj s hs).1).deriv
  have h2 := scalar_second_nonpos_of_local_max (φ-W) t hm
    (hφd.continuousAt.sub hw.continuousAt)
  rw [hd2.deriv] at h2
  have hvφ : deriv φ t=v t := sub_eq_zero.mp he
  rw [hvφ]
  linarith

end Brezis.RadialEnergy
