import SmallPrimitiveViscosity

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem fderiv_product_directional (f g : V→ℝ) (x a : V)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y=>f y*g y) x a=
    f x*fderiv ℝ g x a+g x*fderiv ℝ f x a := by
  have hh := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change (fderiv ℝ (f*g) x) a=_
  rw [hh]
  rfl

theorem hessian_product_diagonal (f g : V→ℝ) (x a : V)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fun y=>fderiv ℝ (fun z=>f z*g z) y a) x a=
      f x*fderiv ℝ (fun y=>fderiv ℝ g y a) x a+
      g x*fderiv ℝ (fun y=>fderiv ℝ f y a) x a+
      2*fderiv ℝ f x a*fderiv ℝ g x a := by
  let F := fun y=>fderiv ℝ f y a
  let G := fun y=>fderiv ℝ g y a
  have hF : ContDiffAt ℝ 1 F x := (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have hG : ContDiffAt ℝ 1 G x := (hg.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have he : (fun y=>fderiv ℝ (fun z=>f z*g z) y a)=ᶠ[𝓝 x] fun y=>f y*G y+g y*F y := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hy hz
    exact fderiv_product_directional f g y a (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  rw [he.fderiv_eq]
  have h1 := (hf.differentiableAt (by norm_num)).hasFDerivAt.mul (hG.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := (hg.differentiableAt (by norm_num)).hasFDerivAt.mul (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hh := (h1.add h2).fderiv
  have heq : fderiv ℝ (fun y=>f y*G y+g y*F y) x=
    (f x • fderiv ℝ G x+G x • fderiv ℝ f x)+(g x • fderiv ℝ F x+F x • fderiv ℝ g x) := hh
  rw [heq]
  change f x*fderiv ℝ G x a+G x*F x+(g x*fderiv ℝ F x a+F x*G x)=_
  unfold F G
  ring

/-- Literal classical product Laplacian derived from the exact second
    derivative and finite orthonormal-basis identity. -/
theorem laplacian_product_scalar (f g : V→ℝ) (x : V)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (Δ (fun y=>f y*g y)) x=f x*(Δ g) x+g x*(Δ f) x+
      2*(∑ i,fderiv ℝ f x (stdOrthonormalBasis ℝ V i)*fderiv ℝ g x (stdOrthonormalBasis ℝ V i)) := by
  let v := stdOrthonormalBasis ℝ V
  have hp := hf.mul hg
  rw [←actualHessian_trace (fun y=>f y*g y) v x hp,
    ←actualHessian_trace f v x hf,←actualHessian_trace g v x hg]
  unfold Algebra.tr actualHessian jacobianComponents gradientCoordinate
  simp_rw [hessian_product_diagonal f g x _ hf hg]
  simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rfl

end Brezis
