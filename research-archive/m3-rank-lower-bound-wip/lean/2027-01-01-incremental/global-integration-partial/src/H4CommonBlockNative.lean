import H4ResponsePair
import H4CommonBlockMatrix
import HinvProjectedBankKernel

/-! The four actual response cells are exactly the matrix
equations of the elementary block elimination theorem. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem matched_native_invertible_block_quadric
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→F) (probe:Fin 2→Fin 3→F)
    (r:Fin 7→Fin 3→F) (G:MatThree F) (c0 c1 c2:Fin 3→F)
    (hG:(chainRightGauge c0 c1 c2).det≠0)
    (B:Matrix (Fin 2) (Fin 2) F) (hB:B.det≠0)
    (i:I) (hP:projectedVBank probe (T.V i)≠0)
    (alpha beta:F)
    (hResp:chainResponsePair T eta probe r G c0 c1 c2 i=(alpha • B,beta • B)):
    let a:=G.mulVec ((T.U i).mulVec eta);a 0*a 2-a 1^2=0 := by
  intro a
  let P:=projectedVBank probe (T.V i)
  let m:=fun j:Fin 3=>probeLin probe ((T.V i).mulVec (![c0,c1,c2] j))
  have hmCol(j:Fin 3):P.mulVec (![c0,c1,c2] j)=m j:=by
    change ((Matrix.of probe)*T.V i).mulVec _=_
    rw [←Matrix.mulVec_mulVec]
    rfl
  have hb:=chainResponsePair_blocks T eta probe r G c0 c1 c2 i
  have h0:a 0 • m 0+a 1 • m 1=alpha • B.col 0:=by
    funext p
    exact congrFun (congrFun (congrArg Prod.fst (hb.symm.trans hResp)) p) 0
  have h1:a 0 • m 1+a 1 • m 2=alpha • B.col 1:=by
    funext p
    exact congrFun (congrFun (congrArg Prod.fst (hb.symm.trans hResp)) p) 1
  have h2:a 1 • m 0+a 2 • m 1=beta • B.col 0:=by
    funext p
    exact congrFun (congrFun (congrArg Prod.snd (hb.symm.trans hResp)) p) 0
  have h3:a 1 • m 1+a 2 • m 2=beta • B.col 1:=by
    funext p
    exact congrFun (congrFun (congrArg Prod.snd (hb.symm.trans hResp)) p) 1
  exact invertible_matched_block_quadric a P hP c0 c1 c2 hG B hB alpha beta
    (by rw [show P.mulVec c0=m 0 from hmCol 0,show P.mulVec c1=m 1 from hmCol 1];exact h0)
    (by rw [show P.mulVec c1=m 1 from hmCol 1,show P.mulVec c2=m 2 from hmCol 2];exact h1)
    (by rw [show P.mulVec c0=m 0 from hmCol 0,show P.mulVec c1=m 1 from hmCol 1];exact h2)
    (by rw [show P.mulVec c1=m 1 from hmCol 1,show P.mulVec c2=m 2 from hmCol 2];exact h3)

set_option pp.fullNames true
#print axioms matched_native_invertible_block_quadric
end M3Integration
