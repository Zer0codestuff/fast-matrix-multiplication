import TargetCorrection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Filter Set Finset
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual directional gradient coordinate of a classical C² solution. -/
noncomputable def gradientCoordinate (u : V → ℝ) (v : ι → V) (i : ι) (x : V) : ℝ :=
  fderiv ℝ u x (v i)

theorem gradientCoordinate_contDiffAt (u : V → ℝ) (v : ι → V) (i : ι) (x : V)
    (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (gradientCoordinate u v i) x :=
  (hu.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const

theorem gradientCoordinate_fderiv (u : V → ℝ) (v : ι → V) (i : ι) (x a : V)
    (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (gradientCoordinate u v i) x a=fderiv ℝ (fderiv ℝ u) x a (v i) := by
  have hh := ((hu.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (v i) x)
  have h := congrArg (fun L : V →L[ℝ] ℝ => L a) hh.fderiv
  change fderiv ℝ (fun y => fderiv ℝ u y (v i)) x a = _
  simpa using h

/-- Literal Hessian matrix in an orthonormal basis, and its symmetry/trace. -/
noncomputable def actualHessian (u : V → ℝ) (v : ι → V) (x : V) : ι → ι → ℝ :=
  jacobianComponents v (gradientCoordinate u v) x

theorem actualHessian_symmetric (u : V → ℝ) (v : ι → V) (x : V)
    (hu : ContDiffAt ℝ 2 u x) (i j : ι) :
    actualHessian u v x j i=actualHessian u v x i j := by
  unfold actualHessian jacobianComponents
  rw [gradientCoordinate_fderiv _ _ _ _ _ hu,gradientCoordinate_fderiv _ _ _ _ _ hu]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq (v i) (v j)

theorem actualHessian_trace (u : V → ℝ) (v : OrthonormalBasis ι ℝ V) (x : V)
    (hu : ContDiffAt ℝ 2 u x) :
    Algebra.tr (actualHessian u v x)=(Δ u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ v]
  unfold Algebra.tr actualHessian jacobianComponents
  apply sum_congr rfl
  intro i hi
  rw [gradientCoordinate_fderiv _ _ _ _ _ hu,iteratedFDeriv_two_apply]
  rfl

noncomputable def speedSq (U : ι → V → ℝ) (x : V) : ℝ :=
  ∑ i,(U i x)^2

noncomputable def speed (U : ι → V → ℝ) (x : V) : ℝ := Real.sqrt (speedSq U x)

noncomputable def unitDirection (U : ι → V → ℝ) (i : ι) (x : V) : ℝ :=
  U i x/speed U x

theorem speedSq_nonneg (U : ι → V → ℝ) (x : V) : 0≤speedSq U x :=
  sum_nonneg fun i _=>sq_nonneg _

theorem speed_sq (U : ι → V → ℝ) (x : V) : speed U x^2=speedSq U x :=
  Real.sq_sqrt (speedSq_nonneg U x)

theorem speedSq_contDiffAt (U : ι → V → ℝ) (x : V)
    (hU : ∀ i, ContDiffAt ℝ 1 (U i) x) :
    ContDiffAt ℝ 1 (speedSq U) x := ContDiffAt.sum (fun i _ => (hU i).pow 2)

theorem speedSq_fderiv (U : ι → V → ℝ) (x a : V)
    (hU : ∀ i, ContDiffAt ℝ 1 (U i) x) :
    fderiv ℝ (speedSq U) x a=2*(∑ i,U i x*fderiv ℝ (U i) x a) := by
  let F : ι → V → ℝ := fun i y => (U i y)^2
  have hF : ∀ i, DifferentiableAt ℝ (F i) x := fun i =>
    ((hU i).pow 2).differentiableAt (by norm_num)
  have he : speedSq U = ∑ i,F i := by funext y; simp [speedSq,F]
  have hD (i : ι) : fderiv ℝ (F i) x a=2*U i x*fderiv ℝ (U i) x a := by
    have hh := ((hU i).differentiableAt (by norm_num)).hasFDerivAt.pow 2
    have hd : HasFDerivAt (F i) ((2*U i x) • fderiv ℝ (U i) x) x := by
      convert hh using 1
      simp
    rw [hd.fderiv]
    rfl
  rw [he,fderiv_sum (fun i _ => hF i)]
  simp [hD,←mul_sum,mul_assoc]

theorem speed_contDiffAt (U : ι → V → ℝ) (x : V)
    (hU : ∀ i, ContDiffAt ℝ 1 (U i) x) (hq : 0<speed U x) :
    ContDiffAt ℝ 1 (speed U) x := (speedSq_contDiffAt U x hU).sqrt (by
      rw [← speed_sq U x]; positivity)

theorem speed_fderiv (U : ι → V → ℝ) (x a : V)
    (hU : ∀ i, ContDiffAt ℝ 1 (U i) x) (hq : 0<speed U x) :
    fderiv ℝ (speed U) x a=(∑ i,U i x*fderiv ℝ (U i) x a)/speed U x := by
  have hh := ((speedSq_contDiffAt U x hU).differentiableAt (by norm_num)).hasFDerivAt.sqrt
    (show speedSq U x≠0 by rw [←speed_sq U x]; positivity)
  have he : fderiv ℝ (speed U) x=(1/(2*speed U x)) • fderiv ℝ (speedSq U) x := hh.fderiv
  rw [he]
  change (1/(2*speed U x))*fderiv ℝ (speedSq U) x a=_
  rw [speedSq_fderiv U x a hU]
  field_simp [hq.ne']

theorem direction_unit (U : ι → V → ℝ) (x : V) (hq : 0<speed U x) :
    Algebra.sq (fun i => unitDirection U i x)=1 := by
  unfold Algebra.sq Algebra.dot unitDirection
  calc
    _ = ∑ i, (U i x)^2/(speed U x)^2 := by
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [←sum_div]
      change speedSq U x/(speed U x)^2=_
      rw [←speed_sq U x]
      field_simp [hq.ne']

theorem direction_contDiffAt (U : ι → V → ℝ) (i : ι) (x : V)
    (hU : ∀ i, ContDiffAt ℝ 1 (U i) x) (hq : 0<speed U x) :
    ContDiffAt ℝ 1 (unitDirection U i) x :=
  (hU i).div (speed_contDiffAt U x hU hq) hq.ne'

/-- Differentiate the actual identity U=q n at a nonzero speed. -/
theorem speed_direction_decomposition (U : ι → V → ℝ) (i : ι) (x a : V)
    (hU : ∀ i, ContDiffAt ℝ 1 (U i) x) (hq : 0<speed U x) :
    fderiv ℝ (U i) x a=unitDirection U i x*fderiv ℝ (speed U) x a+
      speed U x*fderiv ℝ (unitDirection U i) x a := by
  have hc := (speed_contDiffAt U x hU hq).continuousAt
  have he : U i =ᶠ[𝓝 x] fun y => speed U y*unitDirection U i y := by
    filter_upwards [hc.eventually (Ioi_mem_nhds hq)] with y hy
    unfold unitDirection
    field_simp [hy.ne']
  have hh := (((speed_contDiffAt U x hU hq).differentiableAt (by norm_num)).hasFDerivAt.mul
    ((direction_contDiffAt U i x hU hq).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hd : fderiv ℝ (U i) x =
      speed U x • fderiv ℝ (unitDirection U i) x + unitDirection U i x • fderiv ℝ (speed U) x :=
    he.fderiv_eq.trans hh
  rw [hd]
  change speed U x*fderiv ℝ (unitDirection U i) x a+unitDirection U i x*fderiv ℝ (speed U) x a=_
  ring

/-- Derivatives of the true normalized direction are tangent to the unit
    sphere, from the exact locally constant squared norm. -/
theorem direction_deriv_tangent (U : ι → V → ℝ) (x a : V)
    (hU : ∀ i, ContDiffAt ℝ 1 (U i) x) (hq : 0<speed U x) :
    Algebra.dot (fun i => unitDirection U i x) (fun i => fderiv ℝ (unitDirection U i) x a)=0 := by
  let n := unitDirection U
  have hn : ∀ i, ContDiffAt ℝ 1 (n i) x := fun i => direction_contDiffAt U i x hU hq
  have he : speedSq n =ᶠ[𝓝 x] fun _=>1 := by
    filter_upwards [(speed_contDiffAt U x hU hq).continuousAt.eventually (Ioi_mem_nhds hq)] with y hy
    have hh := direction_unit U y hy
    simpa [speedSq,Algebra.sq,Algebra.dot,n,pow_two] using hh
  have hzero : (fderiv ℝ (speedSq n) x) a=0 := by
    rw [he.fderiv_eq]
    simp
  rw [speedSq_fderiv n x a hn] at hzero
  change (∑ i,n i x*fderiv ℝ (n i) x a)=0
  linarith

end Brezis
