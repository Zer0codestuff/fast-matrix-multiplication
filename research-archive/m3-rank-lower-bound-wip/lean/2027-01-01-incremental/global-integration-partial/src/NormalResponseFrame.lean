import QuadraticNormalGuard
import ConductorResponses
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Abstract response frame and determinant guard. Separating this
from the dependent conductor quotient avoids unnecessary elaboration
of the physical tape in finite-dimensional basis operations. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K:Type*} [Field K] [IsAlgClosed K]

def normalResponseMatrix
    (p:(Fin 3→K)→ₗ[K](Fin 2→K))
    (f:Fin 2→MatThree K→ₗ[K](Fin 3→K)) :
    MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun T i j:=p (f j T.transpose) i
  map_add' T U:=by ext i j;change p (f j (T+U).transpose) i=p (f j T.transpose) i+p (f j U.transpose) i;simp
  map_smul' c T:=by ext i j;change p (f j (c • T).transpose) i=c*p (f j T.transpose) i;simp [Pi.smul_apply,smul_eq_mul]

theorem response_frame_det_ne_zero
    {R X:Type*} [AddCommGroup R] [Module K R] [AddCommGroup X] [Module K X]
    (BR:Basis (Fin 2) K R) (BX:Basis (Fin 2) K X)
    (f:R→ₗ[K]X) (hf:Function.Injective f) :
    Matrix.det (Matrix.of fun i j:Fin 2=>BX.equivFun (f (BR j)) i)≠0 := by
  intro hdet
  obtain ⟨c,hc,hcz⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let elem:R:=∑ j:Fin 2,c j • BR j
  have helem:BX.equivFun (f elem)=0 := by
    funext i
    have hh:=congrFun hcz i
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply] at hh
    simp only [elem,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    simpa [mul_comm] using hh
  have hzero:elem=0 := by
    apply hf
    apply BX.equivFun.injective
    simpa using helem
  have hcoeff:=Fintype.linearIndependent_iff.mp BR.linearIndependent c hzero
  exact hc (funext hcoeff)

theorem response_frame_det_of_surjective
    {R X:Type*} [AddCommGroup R] [Module K R] [AddCommGroup X] [Module K X]
    (BR:Basis (Fin 2) K R) (BX:Basis (Fin 2) K X)
    (f:R→ₗ[K]X) (hf:Function.Surjective f) :
    Matrix.det (Matrix.of fun i j:Fin 2=>BX.equivFun (f (BR j)) i)≠0 := by
  classical
  choose c hc using fun j:Fin 2=>hf (BX j)
  let M:Matrix (Fin 2) (Fin 2) K:=fun i j=>BX.equivFun (f (BR j)) i
  let N:Matrix (Fin 2) (Fin 2) K:=fun i j=>BR.repr (c j) i
  have he:M*N=1 := by
    ext i j
    have h:=congrArg (fun z:R=>BX.equivFun (f z) i) (BR.sum_repr (c j))
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hc,Basis.equivFun_self] at h
    have ht:(if j=i then (1:K) else 0)=(if i=j then 1 else 0) := by
      by_cases hji:j=i
      · subst j;simp
      · simp [hji,Ne.symm hji]
    rw [ht] at h
    change (∑ k:Fin 2,M i k*N k j)=(if i=j then 1 else 0)
    rw [← h]
    simp only [M,N]
    apply Finset.sum_congr rfl
    intro k _
    ring
  intro hdet
  have hh:=congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at hh
  change M.det=0 at hdet
  rw [hdet,zero_mul] at hh
  exact zero_ne_one hh


def normalResponseEval {X:Type*} [AddCommGroup X] [Module K X]
    (L:Submodule K (MatThree K)) (R:Submodule K (L→ₗ[K]X)) (z:L) : R→ₗ[K]X where
  toFun f:=f.val z
  map_add' f g:=by rfl
  map_smul' c f:=by rfl

theorem normalGuard_of_two_response_space
    {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (W L:Submodule K (MatThree K)) (R:Submodule K (L→ₗ[K]X))
    (pi:(Fin 3→K)→ₗ[K]X) (hX:Module.finrank K X=2) (hR:Module.finrank K R≤2)
    (hLift:∀ r:R,∃ f:MatThree K→ₗ[K](Fin 3→K),physicalResponseProjection L pi f=r.val)
    (hEval:∀ u v:Fin 3→K,u≠0→v≠0→Matrix.vecMulVec u v∈W→
      ∃ z:L,z.val=Matrix.vecMulVec v u ∧ Function.Surjective (normalResponseEval L R z)) :
    ∃ F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K,normalDetGuard W F := by
  classical
  by_cases hn:∃ u v:Fin 3→K,u≠0 ∧ v≠0 ∧ Matrix.vecMulVec u v∈W
  · obtain ⟨u0,v0,hu0,hv0,hw0⟩:=hn
    obtain ⟨z0,hz0,h0⟩:=hEval u0 v0 hu0 hv0 hw0
    have hR2:Module.finrank K R=2 := by
      have hh:=LinearMap.finrank_le_finrank_of_surjective h0
      rw [hX] at hh
      omega
    letI : Module.Free K R:=Module.Free.of_divisionRing K R
    letI : Module.Finite K R:=Module.finite_of_finrank_pos (by rw [hR2];decide)
    let BR:Basis (Fin 2) K R:=Module.finBasisOfFinrankEq K R hR2
    let BX:Basis (Fin 2) K X:=Module.finBasisOfFinrankEq K X hX
    have hLift' (j:Fin 2):∃ f:MatThree K→ₗ[K](Fin 3→K),physicalResponseProjection L pi f=(BR j).val:=hLift (BR j)
    choose f hf using hLift'
    let F:=normalResponseMatrix (BX.equivFun.toLinearMap.comp pi) f
    refine ⟨F,?_⟩
    intro u v hu hv hw
    obtain ⟨z,hz,hsurj⟩:=hEval u v hu hv hw
    have hcol : F (Matrix.vecMulVec u v)=(Matrix.of fun i j:Fin 2=>BX.equivFun (normalResponseEval L R z (BR j)) i) := by
      ext i j
      change BX.equivFun (pi (f j (Matrix.vecMulVec u v).transpose)) i=_
      have ht:(Matrix.vecMulVec u v).transpose=Matrix.vecMulVec v u:=by ext i j;simp [Matrix.vecMulVec_apply,mul_comm]
      rw [ht,←hz]
      have hh:=congrFun (congrArg (fun q:L→ₗ[K]X=>BX.equivFun (q z)) (hf j)) i
      exact hh
    rw [hcol]
    exact response_frame_det_of_surjective (R:=↥R) (X:=X) BR BX (normalResponseEval L R z) hsurj
  · refine ⟨0,fun u v hu hv hw=>?_⟩
    exact False.elim (hn ⟨u,v,hu,hv,hw⟩)

#print axioms normalResponseMatrix
#print axioms response_frame_det_of_surjective
#print axioms normalGuard_of_two_response_space
end M3Integration
