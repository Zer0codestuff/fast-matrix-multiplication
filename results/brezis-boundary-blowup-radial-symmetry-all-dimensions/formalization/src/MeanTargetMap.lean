import TargetWeights

open Filter Set Finset
open scoped Topology BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def meanDisplacementSq (Z : ι → V → ℝ) (m : ι → ℝ) (x : V) : ℝ :=
  ∑ i,(Z i x-m i)^2

noncomputable def meanTargetMap (η τ : ℝ) (Z : ι → V → ℝ) (m : ι → ℝ)
    (i : ι) (x : V) : ℝ :=
  meanWeight η τ (meanDisplacementSq Z m x)*(Z i x-m i)

theorem meanDisplacementSq_contDiff (Z : ι → V → ℝ) (m : ι → ℝ)
    (hZ : ∀ i, ContDiff ℝ 1 (Z i)) : ContDiff ℝ 1 (meanDisplacementSq Z m) :=
  ContDiff.sum (fun i _ => ((hZ i).sub contDiff_const).pow 2)

theorem meanTargetMap_contDiff (η τ : ℝ) (Z : ι → V → ℝ) (m : ι → ℝ) (i : ι)
    (hZ : ∀ i, ContDiff ℝ 1 (Z i)) :
    ContDiff ℝ 1 (meanTargetMap η τ Z m i) :=
  ((meanWeight_contDiff η τ).comp (meanDisplacementSq_contDiff Z m hZ)).mul ((hZ i).sub contDiff_const)

theorem meanDisplacementSq_fderiv (Z : ι → V → ℝ) (m : ι → ℝ) (x a : V)
    (hZ : ∀ i, ContDiff ℝ 1 (Z i)) :
    fderiv ℝ (meanDisplacementSq Z m) x a=
      2*(∑ i,(Z i x-m i)*fderiv ℝ (Z i) x a) := by
  let F : ι → V → ℝ := fun i y => (Z i y-m i)^2
  have hF : ∀ i, DifferentiableAt ℝ (F i) x :=
    fun i => (((hZ i).sub contDiff_const).pow 2).differentiable (by norm_num) x
  have heq : meanDisplacementSq Z m = ∑ i, F i := by
    funext y
    simp [F,meanDisplacementSq]
  have hD (i : ι) : fderiv ℝ (F i) x a=2*(Z i x-m i)*fderiv ℝ (Z i) x a := by
    have hh := ((((hZ i).differentiable (by norm_num) x).hasFDerivAt).sub_const (m i)).pow 2
    have hd : HasFDerivAt (F i) ((2*(Z i x-m i)) • fderiv ℝ (Z i) x) x := by
      convert hh using 1
      simp
    rw [hd.fderiv]
    rfl
  rw [heq,fderiv_sum (fun i _ => hF i)]
  simp [hD,←mul_sum,mul_assoc]

/-- The actual target map Jacobian is precisely the verified radial-action
    algebra, not a hypothesized derivative identity. -/
theorem meanTargetMap_jacobian (η τ : ℝ) (v : ι → V) (Z : ι → V → ℝ) (m : ι → ℝ)
    (x : V) (hZ : ∀ i, ContDiff ℝ 1 (Z i)) :
    jacobianComponents v (meanTargetMap η τ Z m) x =
      Algebra.radialAction (meanWeight η τ (meanDisplacementSq Z m x))
        (2*deriv (meanWeight η τ) (meanDisplacementSq Z m x))
        (fun i => Z i x-m i) (jacobianComponents v Z x) := by
  funext i j
  let s := meanDisplacementSq Z m
  let ψ := meanWeight η τ
  let a := v j
  have hs : DifferentiableAt ℝ s x :=
    (meanDisplacementSq_contDiff Z m hZ).differentiable (by norm_num) x
  have hp := ((meanWeight_contDiff η τ).differentiable (by norm_num) (s x)).hasDerivAt.comp_hasFDerivAt x hs.hasFDerivAt
  have hz := ((hZ i).differentiable (by norm_num) x).hasFDerivAt.sub_const (m i)
  have hh := hp.mul hz
  have hF : fderiv ℝ (meanTargetMap η τ Z m i) x =
      ψ (s x) • fderiv ℝ (Z i) x + (Z i x-m i) • (deriv ψ (s x) • fderiv ℝ s x) := hh.fderiv
  unfold jacobianComponents Algebra.radialAction
  rw [hF]
  change ψ (s x)*fderiv ℝ (Z i) x a+(Z i x-m i)*(deriv ψ (s x)*fderiv ℝ s x a)=_
  have hDs : fderiv ℝ s x a = 2*(∑ k,(Z k x-m k)*fderiv ℝ (Z k) x a) :=
    meanDisplacementSq_fderiv Z m x a hZ
  rw [hDs]
  dsimp [ψ,s,a]
  ring

end Brezis
