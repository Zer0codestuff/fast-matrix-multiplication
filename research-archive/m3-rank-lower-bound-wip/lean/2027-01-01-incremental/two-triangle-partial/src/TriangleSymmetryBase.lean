import TwoTrianglePhysicalChart
import NativePhysicalGauge

/-! Literal cyclic and transposed symmetries of the normalized
two-triangle chart. These finite permutations and matrix gauges
are independent of any later case exclusion. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def triCyclePerm:Fin 11≃Fin 11 where
  toFun:=![0,1,3,4,2,8,7,9,10,6,5]
  invFun:=![0,1,4,2,3,10,9,6,5,7,8]
  left_inv:=by decide
  right_inv:=by decide
def triTransPerm:Fin 11≃Fin 11 where
  toFun:=![1,0,2,4,3,9,10,8,7,5,6]
  invFun:=![1,0,2,4,3,9,10,8,7,5,6]
  left_inv:=by decide
  right_inv:=by decide

def cycleSlots:TriangleSlots≃TriangleSlots:=Equiv.sumCongr triCyclePerm (Equiv.refl _)
def transSlots:TriangleSlots≃TriangleSlots:=Equiv.sumCongr triTransPerm (Equiv.refl _)

def chartCycle (C:RawChart K):RawChart K:=
  ⟨![C.x 3,C.x 2,C.x 4,C.x 5,C.x 1,C.x 0],C.V8,C.V7,C.W9,C.W10,C.U6,C.U5⟩

def triJ:Mat3 K:=!![-1,1,0;1,0,0;0,0,1]
def triJi:Mat3 K:=!![0,1,0;1,1,0;0,0,1]

theorem triJ_mul_Ji:(triJ:Mat3 K)*triJi=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [triJ,triJi,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
theorem triJi_mul_J:(triJi:Mat3 K)*triJ=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [triJ,triJi,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

def triConj (M:Mat3 K):Mat3 K:=triJ*M*triJi
def triRef (M:Mat3 K):Mat3 K:=triConj M.transpose

def chartTrans (C:RawChart K):RawChart K:=
  ⟨![C.x 4,C.x 5,C.x 3,C.x 2,C.x 0,C.x 1],triRef C.W9,triRef C.W10,triRef C.V8,triRef C.V7,triRef C.U5,triRef C.U6⟩

def conjugateTriangleTape {I:Type*} (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):
    MatrixTape K (Fin 3) (Fin 3) (Fin 3) I:=⟨fun i=>triConj (T.U i),fun i=>triConj (T.V i),fun i=>triConj (T.W i)⟩

theorem conjugateTriangleTape_exact {I:Type*} [Fintype I] {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h:T.BrentExact):(conjugateTriangleTape T).BrentExact:=by
  let T₁:=T.gaugePS triJ triJi triJi triJ
  let T₂:=T₁.rotate.gaugePS triJ triJi 1 1
  have he:T₂.rotate.rotate=conjugateTriangleTape T:=by
    apply tape_eq_of_fields
    · funext i;simp [T₂,T₁,MatrixTape.gaugePS,MatrixTape.rotate,conjugateTriangleTape,triConj]
    · funext i;simp [T₂,T₁,MatrixTape.gaugePS,MatrixTape.rotate,conjugateTriangleTape,triConj,Matrix.mul_assoc]
    · funext i;simp [T₂,T₁,MatrixTape.gaugePS,MatrixTape.rotate,conjugateTriangleTape,triConj]
  rw [←he]
  have h₁:T₁.BrentExact:=h.gaugePS _ _ _ _ triJ_mul_Ji triJ_mul_Ji
  exact (h₁.rotate.gaugePS _ _ _ _ triJ_mul_Ji (by simp)).rotate.rotate

theorem conjugateTriangle_gamma {I:Type*} [Fintype I] (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (C:Mat3 K) (i:I):(conjugateTriangleTape T).gamma (triConj C) i=T.gamma C i:=by
  change Matrix.trace (triConj C*triConj (T.W i))=Matrix.trace (C*T.W i)
  unfold triConj
  have hh:(triJ*C*triJi)*(triJ*T.W i*triJi)=triJ*(C*T.W i)*triJi:=by
    calc
      _=triJ*C*(triJi*triJ)*T.W i*triJi:=by simp [Matrix.mul_assoc]
      _=_:=by rw [triJi_mul_J,Matrix.mul_one];simp [Matrix.mul_assoc]
  rw [hh,Matrix.trace_mul_comm,←Matrix.mul_assoc,triJi_mul_J,Matrix.one_mul]

theorem normalA0_matrix:(normalA 0:Mat3 K)=!![1,1,0;0,0,0;0,0,0]:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [normalA,triColStd,triRowStd,basisE,dyad,Matrix.vecMulVec_apply]
theorem normalA1_matrix:(normalA 1:Mat3 K)=!![0,0,0;0,1,0;0,0,0]:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [normalA,triColStd,triRowStd,basisE,dyad,Matrix.vecMulVec_apply]

theorem triRef_normal0:triRef (normalA 0:Mat3 K)=normalA 1:=by
  rw [normalA0_matrix,normalA1_matrix]
  ext i j
  simp only [triRef,triConj,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply]
  fin_cases i <;>fin_cases j <;>simp [triJ,triJi]
theorem triRef_normal1:triRef (normalA 1:Mat3 K)=normalA 0:=by
  rw [normalA0_matrix,normalA1_matrix]
  ext i j
  simp only [triRef,triConj,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply]
  fin_cases i <;>fin_cases j <;>simp [triJ,triJi]

#print axioms conjugateTriangleTape_exact
#print axioms conjugateTriangle_gamma
#print axioms triRef_normal0
#print axioms triRef_normal1
end M3TwoTriangle
