import RadialReactionCutoff

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators ContDiff
namespace Brezis.RadialEnergy

theorem scalar_antitone_shift (f : ℝ→ℝ) (L H : ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ K>0,AntitoneOn (fun x=>f x-K*x) (Icc L H) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (hf.continuous_deriv_one.continuousOn : ContinuousOn (deriv f) (Icc L H))
  let K := max B 0+1
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  apply antitoneOn_of_deriv_nonpos (convex_Icc L H)
    (hf.continuous.sub (continuous_const.mul continuous_id)).continuousOn
  · intro x hx
    exact ((hf.differentiable (by norm_num) x).hasDerivAt.sub ((hasDerivAt_id x).const_mul K)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x∈Icc L H := interior_subset hx
    have hh := ((hf.differentiable (by norm_num) x).hasDerivAt.sub ((hasDerivAt_id x).const_mul K)).deriv
    change deriv (fun y=>f y-K*y) x=deriv f x-K*1 at hh
    change deriv (fun y=>f y-K*y) x≤0
    rw [hh]
    have h := hB (mem_image_of_mem _ hx')
    dsimp [K]; linarith [le_max_left B 0]

theorem scalar_constant_super (f A : ℝ→ℝ) (a b k : ℝ) (h : 0≤f k) :
    scalarSupersolution A f (fun _=>k) a b := by
  refine ⟨continuousOn_const,?_⟩
  intro t ht
  apply scalar_super_test_from_jets f A (fun _=>k) (fun _=>0) a b t ht
  intro s hs
  exact ⟨hasDerivAt_const s k,0,hasDerivAt_const s 0,by simpa using h⟩

theorem scalar_constant_sub (f A : ℝ→ℝ) (a b k : ℝ) (h : f k≤0) :
    scalarSubsolution A f (fun _=>k) a b := by
  refine ⟨continuousOn_const,?_⟩
  intro t ht φ hφ hmax
  have hmin : IsLocalMin φ t := by
    filter_upwards [hmax] with x hx
    change k-φ x≤k-φ t at hx
    linarith
  have hzero := hmin.deriv_eq_zero
  have hneg : IsLocalMax (fun x=>-φ x) t := by
    filter_upwards [hmin] with x hx
    exact neg_le_neg hx
  have hsecond := scalar_second_nonpos_of_local_max (fun x=>-φ x) t hneg
    hφ.continuousAt.neg
  rw [show (fun x=>-φ x)=-φ from rfl,deriv.neg'] at hsecond
  change deriv (-(deriv φ)) t≤0 at hsecond
  rw [deriv.neg] at hsecond
  rw [hzero,mul_zero,add_zero]
  linarith

end Brezis.RadialEnergy
