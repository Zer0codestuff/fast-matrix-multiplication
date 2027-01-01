import BZeroSliceTransferPack
import BMixedMatrixPack


/- SOURCE R09MixedSliceMapB.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def mixedSliceB (p q:K):Test6 K→ₗ[K]Matrix (Fin 6) (Fin 6) K where
  toFun x:=mixedMatrixB p q (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  map_add' x y:=by
    ext i j
    have hz:=congrFun (congrFun ((zeroSliceLM p q 1).map_add x y) i) j
    change zeroMatrix p q 1 (x 0+y 0) (x 1+y 1) (x 2+y 2) (x 3+y 3) (x 4+y 4) (x 5+y 5) i j=zeroMatrix p q 1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i j+zeroMatrix p q 1 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) i j at hz
    simp only [mixedMatrixB,Matrix.add_apply,Pi.add_apply]
    rw [hz]
    split_ifs <;>ring
  map_smul' lam x:=by
    ext i j
    have hz:=congrFun (congrFun ((zeroSliceLM p q 1).map_smul lam x) i) j
    change zeroMatrix p q 1 (lam*x 0) (lam*x 1) (lam*x 2) (lam*x 3) (lam*x 4) (lam*x 5) i j=lam*(zeroMatrix p q 1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i j) at hz
    simp only [mixedMatrixB,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [hz]
    split_ifs <;>ring

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedSliceB
