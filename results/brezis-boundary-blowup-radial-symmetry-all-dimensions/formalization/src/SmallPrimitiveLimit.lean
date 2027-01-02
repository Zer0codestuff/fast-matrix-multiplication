import NoncriticalLimit

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Noncritical superharmonic lower-test property for a uniform limit
    of actual classical solutions whose nonnegative primitives vanish
    uniformly on the fixed bounded range of their values. -/
theorem smallPrimitive_limit_noncritical (u φ : V→ℝ)
    (uSeq : ℕ→V→ℝ) (F f : ℕ→ℝ→ℝ) (ε : ℕ→ℝ)
    (s₀ B R : ℝ) (x₀ : V) (hR : 0<R) (hB : s₀≤B)
    (huc : ContinuousOn u (closedBall x₀ R)) (hφ : ContDiff ℝ 2 φ)
    (hu : ∀ j (x:V),x∈closedBall x₀ R→ContDiffAt ℝ 2 (uSeq j) x)
    (hf : ∀ j,Continuous (f j)) (hF : ∀ j t,HasDerivAt (F j) (f j t) t)
    (hPDE : ∀ j (x:V),x∈closedBall x₀ R→(Δ (uSeq j)) x=f j (uSeq j x))
    (hfn : ∀ j (x:V),x∈closedBall x₀ R→0≤f j (uSeq j x))
    (hrange : ∀ j (x:V),x∈closedBall x₀ R→uSeq j x∈Icc s₀ B)
    (hFbound : ∀ j (t:ℝ),t∈Icc s₀ B→0≤F j t ∧ F j t≤ε j)
    (happrox : ∀ δ ζ : ℝ,0<δ→0<ζ→∃ j,
      (∀ x∈closedBall x₀ R,|uSeq j x-u x|≤δ) ∧ ε j≤ζ)
    (hmin : IsLocalMin (u-φ) x₀) (hgrad : 0<gradientSquare φ x₀) :
    (Δ φ) x₀≤0 := by
  apply noncritical_lower_test_stability u φ x₀ R hR huc hφ hmin hgrad
  intro m δ hm hδ
  let ζ := (δ/2)*m^2/(B-s₀+1)
  have hζ : 0<ζ := by dsimp [ζ]; positivity
  obtain ⟨j,hclose,hε⟩ := happrox (δ/2) ζ (by positivity) hζ
  let w := primitiveTransform (F j) m s₀ ∘ uSeq j
  have hwt : ContDiff ℝ 2 (primitiveTransform (F j) m s₀) :=
    primitiveTransform_C2 (F j) (f j) m s₀ (hf j) (hF j)
  have hwc : ContinuousOn w (closedBall x₀ R) :=
    fun x hx=>(hwt.contDiffAt.comp x (hu j x hx)).continuousAt.continuousWithinAt
  have hFc : Continuous (F j) := continuous_iff_continuousAt.mpr (fun t=>(hF j t).continuousAt)
  refine ⟨w,hwc,?_,?_⟩
  · intro x hx
    have hr := hrange j x hx
    have hh := primitiveTransform_close (F j) m s₀ (uSeq j x) (ε j) hm hr.1 hFc
      (fun t ht=>hFbound j t ⟨ht.1,ht.2.trans hr.2⟩)
    have hεn : 0≤ε j := (hFbound j s₀ ⟨le_rfl,hB⟩).1.trans (hFbound j s₀ ⟨le_rfl,hB⟩).2
    have ht : (uSeq j x-s₀)*ε j/m^2≤δ/2 := by
      calc
        _ ≤ (B-s₀)*ζ/m^2 := (div_le_div_iff_of_pos_right (sq_pos_of_pos hm)).mpr
          (mul_le_mul (by linarith [hr.2]) hε hεn (by linarith))
        _ ≤ _ := by
          unfold ζ
          have hd : 0<B-s₀+1 := by linarith
          apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
          rw [show (B-s₀)*(δ/2*m^2/(B-s₀+1))=((B-s₀)*(δ/2*m^2))/(B-s₀+1) by ring]
          apply (div_le_iff₀ hd).mpr
          nlinarith [mul_nonneg hδ.le (sq_nonneg m)]
    have hw : |w x-uSeq j x|≤δ/2 := by
      have hh1 : 0≤uSeq j x-w x := hh.1
      rw [abs_sub_comm,abs_of_nonneg hh1]
      exact hh.2.trans ht
    calc
      _ = |(w x-uSeq j x)+(uSeq j x-u x)| := by congr 1; ring
      _ ≤ |w x-uSeq j x|+|uSeq j x-u x| := abs_add_le _ _
      _ ≤ _ := by linarith [hclose x hx]
  · intro ψ x hx hψ hmin' hgrad'
    have hx' := ball_subset_closedBall hx
    exact primitiveTransform_lower_contact (uSeq j) ψ (F j) (f j) m s₀ x hm
      (hu j x hx') hψ (hf j) (hF j) (hPDE j x hx') (hfn j x hx')
      (hFbound j (uSeq j x) (hrange j x hx')).1 hmin' hgrad'

end Brezis
