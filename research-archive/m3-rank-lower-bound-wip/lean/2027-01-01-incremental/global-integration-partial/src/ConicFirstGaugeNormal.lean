import NativeMatchedGauge
import FrobNormalDual

/-! First physical chart normalization preserves the normal response
determinant guard. The transformed guard is a composition with the
contragredient left gauge, so rank-one normals are transported exactly. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

def firstChartSpace (E:Submodule K (MatThree K)) (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) :
    Submodule K (MatThree K) :=
  E.map (dyadGauge A.symm (LinearEquiv.refl K _)).toLinearMap

def leftNormalGauge (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) : MatThree K→ₗ[K]MatThree K where
  toFun X:=(gaugeMatrix A.symm).transpose*X
  map_add' X Y:=Matrix.mul_add _ _ _
  map_smul' c X:=Matrix.mul_smul _ _ _

theorem frob_left_gauge_pairing (G N C:MatThree K) :
    frobToDual (G.transpose*N) C=frobToDual N (G*C) := by
  simp only [frobToDual_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  calc
    (∑ i:Fin 3,∑ j:Fin 3,∑ k:Fin 3,G k i*N k j*C i j)=
        ∑ i:Fin 3,∑ k:Fin 3,∑ j:Fin 3,G k i*N k j*C i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _=∑ k:Fin 3,∑ i:Fin 3,∑ j:Fin 3,G k i*N k j*C i j:=Finset.sum_comm
    _=∑ k:Fin 3,∑ j:Fin 3,∑ i:Fin 3,N k j*(G k i*C i j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem firstChart_normal_transport
    (E:Submodule K (MatThree K)) (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (N:MatThree K) (hN:N∈frobNormalBank (firstChartSpace E A)) :
    leftNormalGauge A N∈frobNormalBank E := by
  apply (mem_frobNormalBank_iff _ _).mpr
  intro C hC
  change frobToDual ((gaugeMatrix A.symm).transpose*N) C=0
  rw [frob_left_gauge_pairing]
  apply (mem_frobNormalBank_iff _ _).mp hN
  rw [firstChartSpace]
  refine ⟨C,hC,?_⟩
  rw [LinearEquiv.coe_coe,dyadGauge_eq_matrix_mul]
  have hr:gaugeMatrix (LinearEquiv.refl K (Fin 3→K))=1 := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro x
    change (gaugeMatrix (LinearEquiv.refl K (Fin 3→K))).mulVec x=(1:MatThree K).mulVec x
    rw [gaugeMatrix_mulVec,LinearEquiv.refl_apply,Matrix.one_mulVec]
  rw [hr,Matrix.transpose_one,Matrix.mul_one]

theorem firstChart_normalDetGuard
    (E:Submodule K (MatThree K)) (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (F:MatThree K→ₗ[K]Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F) :
    normalDetGuard (frobNormalBank (firstChartSpace E A)) (F.comp (leftNormalGauge A)) := by
  intro u v hu hv hmem
  let G:MatThree K:=(gaugeMatrix A.symm).transpose
  have hG:(gaugeMatrix A).transpose*G=1 := by
    change (gaugeMatrix A).transpose*(gaugeMatrix A.symm).transpose=1
    rw [←Matrix.transpose_mul]
    have hi:gaugeMatrix A.symm*gaugeMatrix A=1:=by simpa using gaugeMatrix_inverse A.symm
    rw [hi,Matrix.transpose_one]
  have hGu:G.mulVec u≠0 := by
    intro hz
    have hh:=congrArg (fun x:Fin 3→K=>(gaugeMatrix A).transpose.mulVec x) hz
    rw [Matrix.mulVec_zero,Matrix.mulVec_mulVec,hG,Matrix.one_mulVec] at hh
    exact hu hh
  have hN:=firstChart_normal_transport E A (Matrix.vecMulVec u v) hmem
  change G*Matrix.vecMulVec u v∈frobNormalBank E at hN
  rw [Matrix.mul_vecMulVec] at hN
  change (F (G*Matrix.vecMulVec u v)).det≠0
  rw [Matrix.mul_vecMulVec]
  exact hF (G.mulVec u) v hGu hv hN

set_option pp.fullNames true
#print axioms frob_left_gauge_pairing
#print axioms firstChart_normal_transport
#print axioms firstChart_normalDetGuard
end M3Integration
