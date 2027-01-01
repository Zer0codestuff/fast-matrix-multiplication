import GenericDyadGroups
import OffDiagonalInfinite

/-! Projective grouping preserves the conductor's zero-free
coordinate product; obtained without a genericity assumption. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype I] [DecidableEq I]

/-- The polynomial zero-free condition is unchanged by taking projective
representatives of nonzero coordinate dyads. -/
theorem projectiveGroup_zeroFree
    (a b:I→Fin 3→K)
    (hz:∀ x y:Fin 3→K,x≠0→y≠0→evalBank a x*evalBank b y≠0) :
    let w:=fun i=>Matrix.vecMulVec (a i) (b i)
    let aa:=fun j:ProjectiveGroup w=>a (groupRepresentative w j)
    let bb:=fun j:ProjectiveGroup w=>b (groupRepresentative w j)
    ∀ x y:Fin 3→K,x≠0→y≠0→evalBank aa x*evalBank bb y≠0 := by
  classical
  dsimp only
  let w:=fun i=>Matrix.vecMulVec (a i) (b i)
  let aa:=fun j:ProjectiveGroup w=>a (groupRepresentative w j)
  let bb:=fun j:ProjectiveGroup w=>b (groupRepresentative w j)
  intro x y hx hy he
  apply hz x y hx hy
  funext i
  let φ:Module.Dual K (Matrix (Fin 3) (Fin 3) K):=(dotLin x).comp (rightApply y)
  have hcontract (a' b':Fin 3→K) :
      φ (Matrix.vecMulVec a' b')=dotProduct a' x*dotProduct b' y := by
    change dotProduct x ((Matrix.vecMulVec a' b').mulVec y)=_
    rw [vecMulVec_mulVec_row,dotProduct_smul,dotProduct_comm x a']
    simp [smul_eq_mul,mul_comm]
  cases hi:labelGroup w i with
  | none =>
      have hh:=congrArg φ ((labelGroup_none_iff w i).mp hi)
      change φ (Matrix.vecMulVec (a i) (b i))=φ 0 at hh
      rw [hcontract,map_zero] at hh
      exact hh
  | some j =>
      have hh:=congrArg φ (labelWeight_spec w i j hi).2
      change φ (Matrix.vecMulVec (a i) (b i))=
        φ (labelWeight w i • Matrix.vecMulVec (aa j) (bb j)) at hh
      rw [hcontract,map_smul,hcontract,smul_eq_mul] at hh
      have h0:=congrFun he j
      change dotProduct (aa j) x*dotProduct (bb j) y=0 at h0
      rw [h0,mul_zero] at hh
      exact hh

#print axioms projectiveGroup_zeroFree
end M3Integration
