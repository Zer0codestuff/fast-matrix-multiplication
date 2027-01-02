import RadialCollarFinite

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Literal radial energy and flux monotonicity on any positive convex
    interval, for the actual pair of first-order differential equations. -/
theorem radial_energy_flux_monotonic (F f y v : ℝ→ℝ) (m : ℕ) (S : Set ℝ)
    (hS : Convex ℝ S) (hpos : ∀ t∈S,0<t)
    (hF : ∀ t,HasDerivAt F (f t) t) (hf : ∀ t∈S,0≤f (y t))
    (h : ∀ t∈S,HasDerivAt y (v t) t ∧ HasDerivAt v (f (y t)-(m:ℝ)/t*v t) t) :
    AntitoneOn (fun t=>v t^2/2-F (y t)) S ∧ MonotoneOn (fun t=>t^m*v t) S := by
  constructor
  · have hE : ∀ t∈S,HasDerivAt (fun t=>v t^2/2-F (y t)) (-(m:ℝ)/t*(v t)^2) t := by
      intro t ht
      have hh := (((h t ht).2.pow 2).div_const 2).sub ((hF (y t)).comp t (h t ht).1)
      convert hh using 1
      · rfl
      · norm_num; ring
    apply antitoneOn_of_deriv_nonpos hS (fun t ht=>(hE t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hE t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hE t (interior_subset ht)).deriv]
      have ht0 := hpos t (interior_subset ht)
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) ht0.le) (sq_nonneg _)
  · have hP : ∀ t∈S,HasDerivAt (fun t=>t^m*v t) (t^m*f (y t)) t := by
      intro t ht
      exact scalar_radial_flux_jet v (fun t=>f (y t)) m t (hpos t ht) (h t ht).2
    apply monotoneOn_of_deriv_nonneg hS (fun t ht=>(hP t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hP t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hP t (interior_subset ht)).deriv]
      exact mul_nonneg (pow_nonneg (hpos t (interior_subset ht)).le _) (hf t (interior_subset ht))

theorem radial_primitive_monotonic (F f : ℝ→ℝ)
    (hF : ∀ t,HasDerivAt F (f t) t) (hf : ∀ t,0≤f t) : Monotone F := by
  apply monotoneOn_univ.mp
  apply monotoneOn_of_deriv_nonneg convex_univ
    (continuous_iff_continuousAt.mpr fun t=>(hF t).continuousAt).continuousOn
  · intro t ht
    exact (hF t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hF t).deriv]
    exact hf t

end Brezis.RadialEnergy
