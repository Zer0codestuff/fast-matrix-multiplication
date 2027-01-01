import QuadraticCompletionGauge
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! No choice of sampled normalization points is needed to certify the
quadratic coefficient bases: the determinants factor into nonzero
coordinate differences. All expressions are characteristic-free. -/
namespace M3Integration
variable {K:Type*} [Field K]

theorem leftCompletion_det (x y:Fin 3→K) :
    (leftQuadraticCoeffs x y).det=
      (x 1*y 2-x 0*y 2)*(x 2*y 1-x 0*y 1)*(x 0*y 2-x 0*y 1) := by
  rw [Matrix.det_fin_three]
  simp [leftQuadraticCoeffs]
  ring

theorem rightCompletion_det (x y:Fin 3→K) :
    (rightQuadraticCoeffs x y).det=
      (x 1*y 0-x 1*y 2)*(x 0*y 1-x 0*y 2)*(x 1*y 2-x 0*y 2) := by
  rw [Matrix.det_fin_three]
  simp [rightQuadraticCoeffs]
  ring

theorem completionCoefficientGauges (x y:Fin 3→K)
    (hx:∀ i,x i≠0) (hy:∀ i,y i≠0)
    (hxi:Function.Injective x) (hyi:Function.Injective y) :
    ∃ L R:(Fin 3→K)≃ₗ[K](Fin 3→K),
      (∀ l m:K,L (binaryQuadratic l m)=completionLeft (offPencil x y l m)) ∧
      (∀ l m:K,R (binaryQuadratic l m)=completionRight (offPencil x y l m)) := by
  have hLdet:(leftQuadraticCoeffs x y).det≠0 := by
    rw [leftCompletion_det]
    apply mul_ne_zero (mul_ne_zero _ _) _
    · rw [←sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (fun h=>(by decide:(1:Fin 3)≠0) (hxi h))) (hy 2)
    · rw [←sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (fun h=>(by decide:(2:Fin 3)≠0) (hxi h))) (hy 1)
    · rw [←mul_sub]
      exact mul_ne_zero (hx 0) (sub_ne_zero.mpr (fun h=>(by decide:(2:Fin 3)≠1) (hyi h)))
  have hRdet:(rightQuadraticCoeffs x y).det≠0 := by
    rw [rightCompletion_det]
    apply mul_ne_zero (mul_ne_zero _ _) _
    · rw [←mul_sub]
      exact mul_ne_zero (hx 1) (sub_ne_zero.mpr (fun h=>(by decide:(0:Fin 3)≠2) (hyi h)))
    · rw [←mul_sub]
      exact mul_ne_zero (hx 0) (sub_ne_zero.mpr (fun h=>(by decide:(1:Fin 3)≠2) (hyi h)))
    · rw [←sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (fun h=>(by decide:(1:Fin 3)≠0) (hxi h))) (hy 2)
  have he (M:MatThree K) (hM:M.det≠0) :
      Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hM hv
  let L:=LinearEquiv.ofInjectiveEndo (leftQuadraticCoeffs x y).mulVecLin (he _ hLdet)
  let R:=LinearEquiv.ofInjectiveEndo (rightQuadraticCoeffs x y).mulVecLin (he _ hRdet)
  exact ⟨L,R,fun l m=>leftQuadratic_mulVec _ _ _ _,fun l m=>rightQuadratic_mulVec _ _ _ _⟩

#print axioms leftCompletion_det
#print axioms rightCompletion_det
#print axioms completionCoefficientGauges
end M3Integration
