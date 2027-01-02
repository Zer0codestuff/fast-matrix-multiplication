import BrezisPrelude
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open Filter Set MeasureTheory Measure
open scoped Topology NNReal
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]

/-- Every compactly supported C1 scalar map has a finite global Lipschitz
    constant. This is used only for dominated convergence of analytic
    difference quotients. -/
theorem compact_C1_Lipschitz (f : V → ℝ) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) : ∃ C : ℝ≥0, LipschitzWith C f := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  let K := tsupport (fderiv ℝ f)
  have hK : IsCompact K := hs.fderiv ℝ
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc.norm.continuousOn
  let L : ℝ≥0 := ⟨max C 0,le_max_right C 0⟩
  refine ⟨L,lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by norm_num)) ?_⟩
  intro x
  change ‖fderiv ℝ f x‖≤max C 0
  by_cases hx : x∈K
  · exact (hC (mem_image_of_mem (fun y => ‖fderiv ℝ f y‖) hx)).trans (le_max_left C 0)
  · have hh : fderiv ℝ f x=0 := by
      apply Function.notMem_support.mp
      exact fun ha => hx (subset_tsupport _ ha)
    simp [hh]

theorem continuous_directional_deriv (f : V → ℝ) (v : V) (hf : ContDiff ℝ 1 f) :
    Continuous (fun x => fderiv ℝ f x v) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem ibp_C1_compact_first (f g : V → ℝ) (v : V)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport f) :
    ∫ x, f x*fderiv ℝ g x v ∂μ = -(∫ x, fderiv ℝ f x v*g x ∂μ) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_directional_deriv f v hf).mul hg.continuous).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ v).mul_right)
  · exact (hf.continuous.mul (continuous_directional_deriv g v hg)).integrable_of_hasCompactSupport hs.mul_right
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_right
  · exact fun x _ => hf.differentiable (by norm_num) x
  · exact fun x _ => hg.differentiable (by norm_num) x

/-- Finite translation of a C1 function preserves its directional
    derivative, with the exact translated evaluation point. -/
theorem ibp_C1_translate (f g : V → ℝ) (v b : V)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport f) :
    ∫ x, f x*fderiv ℝ g (x+b) v ∂μ =
      -(∫ x, fderiv ℝ f x v*g (x+b) ∂μ) := by
  let G := fun x => g (x+b)
  have hG : ContDiff ℝ 1 G := hg.comp (contDiff_id.add contDiff_const)
  have hh := ibp_C1_compact_first (μ:=μ) f G v hf hG hs
  have hderiv : ∀ x, fderiv ℝ G x v=fderiv ℝ g (x+b) v := by
    intro x
    dsimp [G]
    rw [fderiv_comp_add_right]
  simpa only [hderiv,G] using hh

/-- The actual finite difference identity obtained from ordinary first-order
    integration by parts and translation invariance. No second derivatives
    of f or g are assumed. -/
theorem mixed_finite_difference (f g : V → ℝ) (v w : V) (t : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport f)
    (hsg : HasCompactSupport g) :
    (∫ x, (t⁻¹ • (g (x+t • w)-g x))*fderiv ℝ f x v ∂μ) =
      -(∫ x, (t⁻¹ • (f (x+t • (-w))-f x))*fderiv ℝ g x v ∂μ) := by
  let F := fun x => fderiv ℝ f x v
  let G := fun x => fderiv ℝ g x v
  let b := t • w
  have hF : Continuous F := continuous_directional_deriv f v hf
  have hG : Continuous G := continuous_directional_deriv g v hg
  have hSF : HasCompactSupport F := hs.fderiv_apply ℝ v
  have hSG : HasCompactSupport G := hsg.fderiv_apply ℝ v
  have h1 : Integrable (fun x => g (x+b)*F x) μ :=
    ((hg.continuous.comp (continuous_add_const b)).mul hF).integrable_of_hasCompactSupport hSF.mul_left
  have h2 : Integrable (fun x => g x*F x) μ :=
    (hg.continuous.mul hF).integrable_of_hasCompactSupport hSF.mul_left
  have h3 : Integrable (fun x => f (x-b)*G x) μ :=
    ((hf.continuous.comp (continuous_id.sub (continuous_const (y:=b)))).mul hG).integrable_of_hasCompactSupport hSG.mul_left
  have h4 : Integrable (fun x => f x*G x) μ :=
    (hf.continuous.mul hG).integrable_of_hasCompactSupport hSG.mul_left
  have htrans : (∫ x, f (x-b)*G x ∂μ) = ∫ x, f x*G (x+b) ∂μ := by
    have hh := integral_add_right_eq_self (μ:=μ) (fun x => f (x-b)*G x) b
    simpa using hh.symm
  have hIBP1 := ibp_C1_translate (μ:=μ) f g v b hf hg hs
  change (∫ x, f x*G (x+b) ∂μ) = -(∫ x, F x*g (x+b) ∂μ) at hIBP1
  have hIBP0 := ibp_C1_compact_first (μ:=μ) f g v hf hg hs
  change (∫ x, f x*G x ∂μ) = -(∫ x, F x*g x ∂μ) at hIBP0
  have hmul1 : (∫ x, F x*g (x+b) ∂μ) = ∫ x, g (x+b)*F x ∂μ := by simp [mul_comm]
  have hmul0 : (∫ x, F x*g x ∂μ) = ∫ x, g x*F x ∂μ := by simp [mul_comm]
  change (∫ x, (t⁻¹ • (g (x+b)-g x))*F x ∂μ) =
    -(∫ x, (t⁻¹ • (f (x+t • (-w))-f x))*G x ∂μ)
  have hneg : ∀ x : V, x+t • (-w)=x-b := by intro x; simp [b,sub_eq_add_neg]
  simp only [hneg,smul_eq_mul,mul_assoc,sub_mul,integral_const_mul]
  rw [integral_sub h1 h2,integral_sub h3 h4]
  rw [hmul1] at hIBP1
  rw [hmul0] at hIBP0
  rw [htrans,hIBP1,hIBP0]
  ring

/-- The weak mixed-minor null Lagrangian in genuine C1 regularity,
    proved by exact finite difference integration followed by dominated
    convergence using the pinned ordinary analysis library. -/
theorem integral_mixed_minor_C1 (f g : V → ℝ) (v w : V)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport f)
    (hsg : HasCompactSupport g) :
    (∫ x, fderiv ℝ f x v*fderiv ℝ g x w ∂μ) =
      ∫ x, fderiv ℝ f x w*fderiv ℝ g x v ∂μ := by
  obtain ⟨C,hLf⟩ := compact_C1_Lipschitz f hf hs
  obtain ⟨D,hLg⟩ := compact_C1_Lipschitz g hg hsg
  have hfi : Integrable (fun x => fderiv ℝ f x v) μ :=
    (continuous_directional_deriv f v hf).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)
  have hgi : Integrable (fun x => fderiv ℝ g x v) μ :=
    (continuous_directional_deriv g v hg).integrable_of_hasCompactSupport (hsg.fderiv_apply ℝ v)
  have A := hLg.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hfi w
  have B := hLf.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hgi (-w)
  have hgline : ∀ x, lineDeriv ℝ g x w=fderiv ℝ g x w :=
    fun x => (hg.differentiable (by norm_num) x).lineDeriv_eq_fderiv
  have hfline : ∀ x, lineDeriv ℝ f x (-w)=fderiv ℝ f x (-w) :=
    fun x => (hf.differentiable (by norm_num) x).lineDeriv_eq_fderiv
  simp only [hgline] at A
  simp only [hfline,map_neg,neg_mul,integral_neg] at B
  have B' := B.neg
  simp only [neg_neg] at B'
  simp only [mixed_finite_difference (μ:=μ) f g v w _ hf hg hs hsg] at A
  have heq := tendsto_nhds_unique A B'
  simpa only [mul_comm (fderiv ℝ f _ v)] using heq

/-- The localized weak Stokes identity exactly required for the mixed
    target energy.  The scalar test ξ may in particular be a squared
    spatial cutoff.  Nothing in this theorem assumes a second derivative. -/
theorem localized_mixed_minor_C1 (ξ f g : V → ℝ) (v w : V)
    (hξ : ContDiff ℝ 1 ξ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hξs : HasCompactSupport ξ) (hgs : HasCompactSupport g) :
    (∫ x, ξ x*(fderiv ℝ f x v*fderiv ℝ g x w-fderiv ℝ f x w*fderiv ℝ g x v) ∂μ) =
      -(∫ x, f x*(fderiv ℝ ξ x v*fderiv ℝ g x w-fderiv ℝ ξ x w*fderiv ℝ g x v) ∂μ) := by
  let F : V → ℝ := ξ*f
  have hF : ContDiff ℝ 1 F := hξ.mul hf
  have hFs : HasCompactSupport F := hξs.mul_right
  have hD (x : V) (a : V) : fderiv ℝ F x a =
      fderiv ℝ ξ x a*f x + ξ x*fderiv ℝ f x a := by
    have hh := ((hξ.differentiable (by norm_num) x).hasFDerivAt.mul
      (hf.differentiable (by norm_num) x).hasFDerivAt).fderiv
    have heq : fderiv ℝ F x = ξ x • fderiv ℝ f x + f x • fderiv ℝ ξ x := hh
    rw [heq]
    change ξ x*fderiv ℝ f x a+f x*fderiv ℝ ξ x a=_
    ring
  let A : V → ℝ := fun x => ξ x*(fderiv ℝ f x v*fderiv ℝ g x w)
  let B : V → ℝ := fun x => ξ x*(fderiv ℝ f x w*fderiv ℝ g x v)
  let C : V → ℝ := fun x => f x*(fderiv ℝ ξ x v*fderiv ℝ g x w)
  let D : V → ℝ := fun x => f x*(fderiv ℝ ξ x w*fderiv ℝ g x v)
  have hcA : Continuous A := hξ.continuous.mul ((continuous_directional_deriv f v hf).mul (continuous_directional_deriv g w hg))
  have hcB : Continuous B := hξ.continuous.mul ((continuous_directional_deriv f w hf).mul (continuous_directional_deriv g v hg))
  have hcC : Continuous C := hf.continuous.mul ((continuous_directional_deriv ξ v hξ).mul (continuous_directional_deriv g w hg))
  have hcD : Continuous D := hf.continuous.mul ((continuous_directional_deriv ξ w hξ).mul (continuous_directional_deriv g v hg))
  have hiA : Integrable A μ := hcA.integrable_of_hasCompactSupport hξs.mul_right
  have hiB : Integrable B μ := hcB.integrable_of_hasCompactSupport hξs.mul_right
  have hiC : Integrable C μ := hcC.integrable_of_hasCompactSupport ((hξs.fderiv_apply ℝ v).mul_right.mul_left)
  have hiD : Integrable D μ := hcD.integrable_of_hasCompactSupport ((hξs.fderiv_apply ℝ w).mul_right.mul_left)
  have hnull := integral_mixed_minor_C1 (μ:=μ) F g v w hF hg hFs hgs
  have h1 : (fun x => fderiv ℝ F x v*fderiv ℝ g x w) = A+C := by
    funext x
    rw [hD]
    change _ = A x+C x
    dsimp [A,C]
    ring
  have h2 : (fun x => fderiv ℝ F x w*fderiv ℝ g x v) = B+D := by
    funext x
    rw [hD]
    change _ = B x+D x
    dsimp [B,D]
    ring
  change (∫ x, (fun x => fderiv ℝ F x v*fderiv ℝ g x w) x ∂μ) =
    (∫ x, (fun x => fderiv ℝ F x w*fderiv ℝ g x v) x ∂μ) at hnull
  rw [h1,h2] at hnull
  change (∫ x, A x+C x ∂μ) = ∫ x, B x+D x ∂μ at hnull
  rw [integral_add hiA hiC,integral_add hiB hiD] at hnull
  simp only [mul_sub]
  change (∫ x, A x-B x ∂μ) = -(∫ x, C x-D x ∂μ)
  rw [integral_sub hiA hiB,integral_sub hiC hiD]
  linarith

end Brezis
