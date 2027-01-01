import BZeroSliceTransferPack
import BMixedMatrixPack


/- SOURCE R09MixedSliceMapC.lean -/
namespace M3Graph.R09Loc
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def mixedSliceC (p r:K):Test6 K→ₗ[K]Matrix (Fin 6) (Fin 6) K where
  toFun x:=mixedMatrixC p r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  map_add' x y:=by
    ext i j
    have hz:=congrFun (congrFun ((zeroSliceLM p 1 r).map_add x y) i) j
    change zeroMatrix p 1 r (x 0+y 0) (x 1+y 1) (x 2+y 2) (x 3+y 3) (x 4+y 4) (x 5+y 5) i j=zeroMatrix p 1 r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i j+zeroMatrix p 1 r (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) i j at hz
    simp only [mixedMatrixC,Matrix.add_apply,Pi.add_apply]
    rw [hz]
    split_ifs <;>ring
  map_smul' lam x:=by
    ext i j
    have hz:=congrFun (congrFun ((zeroSliceLM p 1 r).map_smul lam x) i) j
    change zeroMatrix p 1 r (lam*x 0) (lam*x 1) (lam*x 2) (lam*x 3) (lam*x 4) (lam*x 5) i j=lam*(zeroMatrix p 1 r (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i j) at hz
    simp only [mixedMatrixC,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [hz]
    split_ifs <;>ring

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedSliceC
