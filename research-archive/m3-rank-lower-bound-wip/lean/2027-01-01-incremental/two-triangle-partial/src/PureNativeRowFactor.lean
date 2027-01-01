import NativeNineSliceAtom
import ProjectedNativeRowBank

/-! Applying any output linear functional to a native rank-one
slice gives a literal rowpoint coefficient in the second bank.
This exact dual identity is used to separate genuine native mass
from the old station dyads without choosing a matrix inverse. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def nativeRowFactor (a r:Vec3 K) (f:Mat3 K→ₗ[K]K):Mat3 K:=
  dyad (fun q=>f (dyad a (basisE q))) r

theorem nativeRowFactor_mem (a r:Vec3 K) (f:Mat3 K→ₗ[K]K):
    nativeRowFactor a r f∈rowOnlyBank (P:=Fin 3) (K∙r):=
  dyad_mem_rowBank _ _

theorem matrix_point_expansion (a w:Vec3 K):
    dyad a w=∑ q:Fin 3,w q • dyad a (basisE q):=by
  ext i j
  simp [dyad,Matrix.vecMulVec_apply,basisE,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,ite_mul,mul_ite,mul_comm]

theorem nativeRowFactor_pairing (a r:Vec3 K) (f:Mat3 K→ₗ[K]K) (B:Mat3 K):
    f (dyad a r*B)=tracePairLin B (nativeRowFactor a r f):=by
  have he:dyad a r*B=dyad a (Matrix.vecMul r B):=by
    simp [dyad,Matrix.vecMulVec_mul]
  rw [he,matrix_point_expansion,map_sum]
  simp only [map_smul,smul_eq_mul]
  change (∑ q:Fin 3,Matrix.vecMul r B q*f (dyad a (basisE q)))=
    ∑ s:Fin 3,∑ q:Fin 3,B s q*(nativeRowFactor a r f) q s
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  simp [Matrix.vecMul,dotProduct,nativeRowFactor,dyad,Matrix.vecMulVec_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  ring

theorem tracePair_right_separates (A B:Mat3 K) (h:∀C:Mat3 K,tracePairLin C A=tracePairLin C B):A=B:=by
  apply tracePairLin_injective
  ext C
  have he:=h C
  change (∑ i:Fin 3,∑ j:Fin 3,A i j*C j i)=(∑ i:Fin 3,∑ j:Fin 3,B i j*C j i)
  change (∑ i:Fin 3,∑ j:Fin 3,C i j*A j i)=(∑ i:Fin 3,∑ j:Fin 3,C i j*B j i) at he
  calc
    _=∑ i:Fin 3,∑ j:Fin 3,C i j*A j i:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _=∑ i:Fin 3,∑ j:Fin 3,C i j*B j i:=he
    _=_:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem pointBank_span_dyads (a:Vec3 K):
    pointBank (Q:=Fin 3) a=Submodule.span K (Set.range fun q:Fin 3=>dyad a (basisE q)):=by
  apply le_antisymm
  · intro M hM
    choose w hw using fun q:Fin 3=>Submodule.mem_span_singleton.mp (hM q)
    have he:dyad a w=M:=by
      ext i j
      have hh:=congrFun (hw j) i
      simpa [dyad,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hh
    rw [←he,matrix_point_expansion]
    exact Submodule.sum_mem _ (fun j hj=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro M ⟨q,rfl⟩ j
    refine Submodule.mem_span_singleton.mpr ⟨basisE q j,?_⟩
    funext i
    simp [dyad,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

#print axioms nativeRowFactor_pairing
#print axioms tracePair_right_separates
#print axioms pointBank_span_dyads
end M3TwoTriangle
