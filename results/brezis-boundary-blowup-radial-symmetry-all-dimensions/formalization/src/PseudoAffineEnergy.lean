import SubcubePseudoVariance

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open BoxIntegral
attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis abs Neg.neg
set_option maxHeartbeats 600000

theorem gradientSquare_sub_affine (u : CoordSpace ι→ℝ) (p : CoordSpace ι→L[ℝ]ℝ)
    (c : ℝ) (x : CoordSpace ι) (hu : DifferentiableAt ℝ u x) :
    gradientSquare (u-(fun x=>c+p x)) x=
      ‖gradient u x-(InnerProductSpace.toDual ℝ (CoordSpace ι)).symm p‖^2 := by
  rw [gradientSquare_eq_norm_gradient]
  have h : HasFDerivAt (fun x=>c+p x) p x := by
    exact p.hasFDerivAt.const_add c
  unfold gradient
  rw [fderiv_sub hu h.differentiableAt,h.fderiv,map_sub]

theorem pseudo_affine_L2 (u : CoordSpace ι→ℝ) (F : ℝ→ℝ)
    (p : CoordSpace ι→L[ℝ]ℝ) (c R d ε : ℝ) (hR : 0<R) (hd : 0≤d) (hε : 0≤ε)
    (hu : ∀ x∈closedBall (0:CoordSpace ι) R,ContDiffAt ℝ 2 u x ∧ 0≤(Δ u) x ∧
      0≤F (u x) ∧ F (u x)≤ε)
    (hclose : ∀ x∈closedBall (0:CoordSpace ι) R,|u x-(c+p x)|≤d)
    (G : CoordSpace ι→CoordSpace ι) (hG : Continuous G)
    (hGe : ∀ x∈closedBall (0:CoordSpace ι) (R/4),G x=pseudoVector u F x) :
    (∫ x in closedBall (0:CoordSpace ι) (R/8),‖G x-(InnerProductSpace.toDual ℝ (CoordSpace ι)).symm p‖^2)≤
      4*d^2*(∫ x,|(Δ (ballTrim (R/4) (0:CoordSpace ι))) x|)+
        4*ε*volume.real (closedBall (0:CoordSpace ι) (R/8)) := by
  let v := fun x=>c+p x
  let S := closedBall (0:CoordSpace ι) (R/8)
  let a := (InnerProductSpace.toDual ℝ (CoordSpace ι)).symm p
  have hvc : ContDiff ℝ 2 v := contDiff_const.add p.contDiff
  have hv : ∀ x∈closedBall (0:CoordSpace ι) R,ContDiffAt ℝ 2 v x ∧ (Δ v) x=0 := by
    intro x hx
    refine ⟨hvc.contDiffAt,?_⟩
    change (Δ ((fun _ : CoordSpace ι=>c)+(p:CoordSpace ι→ℝ))) x=0
    have hh := (contDiffAt_const (c:=c) (x:=x) (𝕜:=ℝ) (n:=2)).laplacian_add p.contDiff.contDiffAt
    rw [hh,InnerProductSpace.laplacian_const,Pi.zero_apply,zero_add]
    simpa only [sub_zero] using affine_laplacian_zero p (0:CoordSpace ι) x
  have hE := local_subharmonic_gradient_error u v 0 R d hR hd
    (fun x hx=>⟨(hu x hx).1,(hu x hx).2.1⟩) hv hclose
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr (isCompact_closedBall (0:CoordSpace ι) (R/8)).measure_lt_top.ne
  have hSR : S⊆closedBall (0:CoordSpace ι) R := closedBall_subset_closedBall (by linarith)
  have hS4 : S⊆closedBall (0:CoordSpace ι) (R/4) := closedBall_subset_closedBall (by linarith)
  let g := gradientSquare (u-v)
  have hgc : ContinuousOn g S := by
    intro x hx
    have hh := (hu x (hSR hx)).1.sub hvc.contDiffAt
    have he : g=fun x=>‖gradient (u-v) x‖^2 := by funext y; exact gradientSquare_eq_norm_gradient _ _
    rw [he]
    have hc : ContinuousAt (gradient (u-v)) x := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (CoordSpace ι)).symm.continuous.continuousAt.comp
        (hh.fderiv_right (m:=1) (by norm_num)).continuousAt
    exact (hc.norm.pow 2).continuousWithinAt
  have hgi : IntegrableOn g S volume := hgc.integrableOn_compact (isCompact_closedBall _ _)
  have hGI : IntegrableOn (fun x=>‖G x-a‖^2) S volume :=
    ((hG.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hp : ∀ x∈S,‖G x-a‖^2≤2*g x+4*ε := by
    intro x hx
    have h := hu x (hSR hx)
    have hT := norm_add_le (G x-gradient u x) (gradient u x-a)
    rw [show (G x-gradient u x)+(gradient u x-a)=G x-a by abel] at hT
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hT
    have hg : g x=‖gradient u x-a‖^2 := gradientSquare_sub_affine u p c x (h.1.differentiableAt (by norm_num))
    have heb := radialPseudoVector_error (gradient u x) (F (u x)) h.2.2.1
    have heG : ‖G x-gradient u x‖^2≤2*F (u x) := by
      rw [hGe x (hS4 hx)]
      exact heb
    rw [hg]
    nlinarith [sq_nonneg (‖G x-gradient u x‖-‖gradient u x-a‖),h.2.2.2]
  have h := setIntegral_mono_on hGI ((hgi.const_mul 2).add (integrable_const (4*ε))) measurableSet_closedBall hp
  change (∫ x in S,‖G x-a‖^2)≤∫ x in S,2*g x+4*ε at h
  rw [integral_add (hgi.const_mul _) (integrable_const _),integral_const_mul,setIntegral_const,smul_eq_mul] at h
  let A := ∫ x in S,‖G x-a‖^2
  let U := ∫ x in S,g x
  let W : ℝ := ∫ x : CoordSpace ι,|(Δ (ballTrim (R/4) (0:CoordSpace ι))) x|
  let V := volume.real S
  have h₁ : A≤2*U+V*(4*ε) := h
  have h₂ : U≤2*d^2*W := hE
  change A≤4*d^2*W+4*ε*V
  calc
    A ≤ 2*U+V*(4*ε) := h₁
    _ ≤ 2*(2*d^2*W)+V*(4*ε) := add_le_add (mul_le_mul_of_nonneg_left h₂ (show 0≤(2:ℝ) by norm_num)) (le_refl (V*(4*ε)))
    _ = _ := by ring

end Brezis

