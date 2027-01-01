import H4SingletonAligned
import H5ProjectedCommonColumn

/-! Ten-node aligned projected banks have a common nonzero vector
moment direction. A singleton passive high group with a fixed
literal V row reflects that direction to its literal inner column. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem singleton_passive_reference_coefficient
    {n:Nat} {F:Type*} [Field F]
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (probe:Fin 2→Fin 3→F) (B:(Fin 3→F)≃ₗ[F](Fin 3→F)) (g:I→Fin n) (w sigma:I→F)
    (j:Fin n) (i:I) (hG:activeGroup g w j={i})
    (c r:Fin 3→F) (tau t:F) (hV:T.V i=Matrix.vecMulVec c r) (hR:B r=tau • affineQuad t):
    (fun p:Fin 2=>alignedGroupRow T (probe p) B g w sigma j 0)=
      (w i*sigma i*tau) • probeLin probe c := by
  funext p
  have hTr:(Matrix.vecMulVec c r).transpose=Matrix.vecMulVec r c:=by
    ext p q
    simp [Matrix.vecMulVec_apply,mul_comm]
  rw [singleton_alignedGroupRow T _ B g w sigma j i hG,hV,hTr,
    Matrix.vecMulVec_mulVec,op_smul_eq_smul,map_smul,hR]
  have hh:probeLin probe c p=dotProduct (probe p) c:=rfl
  change (w i*sigma i)*(dotProduct c (probe p)*(tau*(affineQuad t 0)))=(w i*sigma i*tau)*probeLin probe c p
  rw [hh,dotProduct_comm c (probe p)]
  rw [show affineQuad t 0=1 from by simp [affineQuad]]
  ring


set_option pp.fullNames true
#print axioms singleton_passive_reference_coefficient
end M3Integration
