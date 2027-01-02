import LocalGradientUpgrade

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis

/-- The actual new noncritical C1 compactness principle under a uniformly
    vanishing nonnegative primitive. This has the exact sequence and
    classical differential hypotheses used by the Brezis annular blowup.
    No a priori gradient compactness is assumed. -/
theorem smallPrimitive_noncritical_affine_C1 (u : ℕ→CoordSpace ι→ℝ)
    (F f : ℕ→ℝ→ℝ) (ε : ℕ→ℝ)
    (R L c : ℝ) (p : CoordSpace ι→L[ℝ]ℝ) (hp : p≠0) (hR : 0<R) (hL : 0≤L)
    (hLip : ∀ j,∀ x∈closedBall (0:CoordSpace ι) R,∀ y∈closedBall (0:CoordSpace ι) R,
      |u j x-u j y|≤L*‖x-y‖)
    (hf : ∀ j,Continuous (f j)) (hF : ∀ j t,HasDerivAt (F j) (f j t) t)
    (hPDE : ∀ j x,x∈closedBall (0:CoordSpace ι) R→ContDiffAt ℝ 2 (u j) x ∧
      (Δ (u j)) x=f j (u j x) ∧ 0≤f j (u j x))
    (hsmall : ∀ (B : ℝ),0<B→∀ᶠ j in atTop,∀ t∈Set.Icc (-B) B,0≤F j t ∧ F j t≤ε j)
    (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ d>0,∀ᶠ j in atTop,∀ x∈closedBall (0:CoordSpace ι) R,|u j x-(c+p x)|≤d) :
    ∀ δ>0,∀ᶠ j in atTop,∀ x∈closedBall (0:CoordSpace ι) (R/16),
      ‖gradient (u j) x-(InnerProductSpace.toDual ℝ (CoordSpace ι)).symm p‖≤δ := by
  intro δ hδ
  obtain ⟨ε₀,τ,d₀,hε₀,hτ,hd₀,hup⟩ := local_noncritical_gradient_upgrade p hp c R δ hR hδ
  have hos := allScale_gradient_oscillation u F f ε R L c p hR hL hLip hf hF hPDE hsmall hε hclose τ hτ
  let B := |c|+‖p‖*R+2
  have hB : 0<B := by dsimp [B]; positivity
  have hFc : ∀ j,ContDiff ℝ 1 (F j) := by
    intro j
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t=>(hF j t).differentiableAt,?_⟩
    have he : deriv (F j)=f j := by funext t; exact (hF j t).deriv
    rw [he]
    exact hf j
  filter_upwards [hos,hclose d₀ hd₀,hclose 1 one_pos,hsmall B hB,
      hε.eventually (Iio_mem_nhds hε₀)] with j hosc' hc' hcb hsb he
  have hεj : 0≤ε j := by
    have hh := hsb 0 ⟨by linarith, hB.le⟩
    exact hh.1.trans hh.2
  have hFn : ∀ x∈closedBall (0:CoordSpace ι) R,0≤F j (u j x) ∧ F j (u j x)≤ε j := by
    intro x hx
    apply hsb
    have hnx : ‖x‖≤R := by simpa [mem_closedBall,dist_zero_right] using hx
    have hpx : |p x|≤‖p‖*R := by
      exact ((by simpa only [Real.norm_eq_abs] using p.le_opNorm x) :
        |p x|≤‖p‖*‖x‖).trans (mul_le_mul_of_nonneg_left hnx (norm_nonneg _))
    have hcu := hcb x hx
    have htri := abs_add_le (u j x-(c+p x)) (c+p x)
    rw [sub_add_cancel] at htri
    have htri' := abs_add_le c (p x)
    have hbound : |u j x|≤B := by dsimp [B]; linarith
    exact abs_le.mp hbound
  exact hup (u j) (F j) (f j) (ε j) d₀ hεj he.le hd₀.le le_rfl
    (fun x hx=>⟨(hPDE j x hx).1,(hPDE j x hx).2.1,(hPDE j x hx).2.2,hFn x hx⟩)
    (hFc j) (hF j) hc' hosc'

end Brezis

