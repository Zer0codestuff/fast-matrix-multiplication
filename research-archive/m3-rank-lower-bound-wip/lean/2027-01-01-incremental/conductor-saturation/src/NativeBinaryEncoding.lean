import CoefficientSpaceUnit
import ThreeSmallRowTerminal
/-! Explicit factorization of the native block entries through the
finite-dimensional physical row aggregate. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]
theorem MatrixTape.BrentExact.second_binary_encoding
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (H:Submodule K (T.secondZ eta→ₗ[K](Fin 3→K)))
    (hrow:∀ u,(h.secondRowMap eta u).range≤H)
    (theta:Fin 2→Fin 3→K) (z:Fin 2→T.secondZ eta):
    ∃ (E:Fin (Module.finrank K H)→BinMat K) (P:Fin (Module.finrank K H)→PhysicalMat K),
      ∀ i k,(coefficientBlockEntry E P i k).mulVecLin=h.secondThetaBlock eta (theta i) (z k):=by
  classical
  let n:=Module.finrank K H
  letI : Module.Free K H:=Module.Free.of_divisionRing K H
  let e:=Module.finBasisOfFinrankEq K H (show Module.finrank K H=n from rfl)
  let r (s p:Fin 3):H:=⟨h.secondRowMap eta (Pi.single p (1:K)) (Pi.single s (1:K)),hrow _ ⟨_,rfl⟩⟩
  let E:Fin n→BinMat K:=fun j=> Matrix.of (fun i k=>dualRowEval H (theta i) (z k) (e j))
  let P:Fin n→PhysicalMat K:=fun j=> Matrix.of (fun s p=>e.repr (r s p) j)
  have he (i k:Fin 2) :
      (coefficientBlockEntry E P i k).mulVecLin=h.secondThetaBlock eta (theta i) (z k) := by
    apply (Pi.basisFun K (Fin 3)).ext
    intro p
    rw [Pi.basisFun_apply]
    funext s
    have hh:=congrArg (dualRowEval H (theta i) (z k)) (e.sum_repr (r s p))
    change dualRowEval H (theta i) (z k) (∑ j,e.repr (r s p) j•e j)=
      dualRowEval H (theta i) (z k) (r s p) at hh
    rw [map_sum] at hh
    simp_rw [map_smul,smul_eq_mul] at hh
    have hcoord:dualRowEval H (theta i) (z k) (r s p)=
        h.secondThetaBlock eta (theta i) (z k) (Pi.single p 1) s:=by
      change dotProduct (Matrix.vecMul (Pi.single s (1:K))
        (h.secondRep eta (Pi.single p 1) (z k)).val) (theta i)=
        (h.secondRep eta (Pi.single p 1) (z k)).val.mulVec (theta i) s
      simp [Matrix.vecMul,dotProduct,Matrix.mulVec,Pi.single_apply,ite_mul]
    rw [hcoord] at hh
    change (coefficientBlockEntry E P i k).mulVec (Pi.single p 1) s=
      h.secondThetaBlock eta (theta i) (z k) (Pi.single p 1) s
    rw [Matrix.mulVec_single_one]
    change (∑ j,E j i k•P j) s p=_
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    have hterm (j:Fin n):E j i k*P j s p=e.repr (r s p) j*dualRowEval H (theta i) (z k) (e j):=by
      change dualRowEval H (theta i) (z k) (e j)*e.repr (r s p) j=_
      exact mul_comm _ _
    exact (Finset.sum_congr rfl (fun j _=>hterm j)).trans hh
  exact ⟨E,P,he⟩

#print axioms MatrixTape.BrentExact.second_binary_encoding
end M3Foundation
