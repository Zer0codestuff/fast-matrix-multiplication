import ProjectedPhysicalBudget
import QuadraticAlternating

/-! Transform the normal bank by the physical first-factor gauge.
A normal N to P⁻¹E corresponds to the physical test NᵀP⁻¹.
Its projected response words are exactly the weighted square and
mixed dyad Frobenius coefficient words used in the tangent proof. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

def leftMatrixLin (P:MatThree K) : MatThree K→ₗ[K]MatThree K where
  toFun X:=P*X
  map_add' X Y:=Matrix.mul_add _ _ _
  map_smul' c X:=Matrix.mul_smul _ _ _

def tangentNormalToPhysical (Pinv:MatThree K) : MatThree K→ₗ[K]MatThree K where
  toFun X:=X.transpose*Pinv
  map_add' X Y:=by rw [Matrix.transpose_add,Matrix.add_mul]
  map_smul' c X:=by rw [Matrix.transpose_smul,Matrix.smul_mul];rfl

theorem tangent_normal_pairing (Pinv N C:MatThree K) :
    tracePairLin C (tangentNormalToPhysical Pinv N)=frobToDual N (Pinv*C) := by
  change (∑ p:Fin 3,∑ s:Fin 3,C p s*(N.transpose*Pinv) s p)=_
  simp only [frobToDual_apply_all,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  calc
    (∑ p:Fin 3,∑ s:Fin 3,∑ j:Fin 3,C p s*(N j s*Pinv j p))=
      ∑ p:Fin 3,∑ j:Fin 3,∑ s:Fin 3,C p s*(N j s*Pinv j p) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
    _=∑ j:Fin 3,∑ p:Fin 3,∑ s:Fin 3,C p s*(N j s*Pinv j p):=Finset.sum_comm
    _=∑ j:Fin 3,∑ s:Fin 3,∑ p:Fin 3,N j s*(Pinv j p*C p s):=by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro p _
        ring

theorem tangent_normal_is_physical (Pinv:MatThree K) (E:Submodule K (MatThree K))
    (N:MatThree K) (hN:N∈frobNormalBank (E.map (leftMatrixLin Pinv))) :
    ∀ C∈E,tracePairLin C (tangentNormalToPhysical Pinv N)=0 := by
  intro C hC
  rw [tangent_normal_pairing]
  exact (mem_frobNormalBank_all _ _).mp hN _ ⟨C,hC,rfl⟩

theorem leftMatrixLin_injective (P Pinv:MatThree K) (hP:P*Pinv=1) :
    Function.Injective (leftMatrixLin Pinv) := by
  intro X Y e
  have hh:=congrArg (fun Z:MatThree K=>P*Z) e
  change P*(Pinv*X)=P*(Pinv*Y) at hh
  rw [←Matrix.mul_assoc,hP,Matrix.one_mul,←Matrix.mul_assoc,hP,Matrix.one_mul] at hh
  exact hh

theorem tangent_alt_annihilates_symmetric
    (N C:MatThree K) (hN:N∈alternatingThreeBank) (hC:C.transpose=C) :
    frobToDual N C=0 := by
  obtain ⟨x,rfl⟩:=hN
  have h01:C 0 1=C 1 0:=by simpa using (congrFun (congrFun hC 1) 0)
  have h02:C 0 2=C 2 0:=by simpa using (congrFun (congrFun hC 2) 0)
  have h12:C 1 2=C 2 1:=by simpa using (congrFun (congrFun hC 2) 1)
  rw [frobToDual_apply_all]
  simp [alternatingThreeLin,Fin.sum_univ_three,h01,h02,h12]
  ring

theorem tangent_alt_le_normal (E:Submodule K (MatThree K))
    (hSym:∀ C∈E,C.transpose=C) : alternatingThreeBank (K:=K)≤frobNormalBank E := by
  intro N hN
  apply (mem_frobNormalBank_all _ _).mpr
  intro C hC
  exact tangent_alt_annihilates_symmetric N C hN (hSym C hC)

theorem frob_outer_mulVec (N:MatThree K) (a b:Fin 3→K) :
    frobToDual N (Matrix.vecMulVec a b)=dotProduct b (N.transpose.mulVec a) := by
  simp only [frobToDual_apply_all,Matrix.vecMulVec_apply,dotProduct,Matrix.mulVec,
    Matrix.transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem physical_response_gauged_coeff
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta f:Fin 3→K) (Pinv N:MatThree K) (i:I) :
    dotProduct f (T.physicalQ eta i (tangentNormalToPhysical Pinv N))=
      frobToDual N (Matrix.vecMulVec (Pinv.mulVec ((T.U i).mulVec eta))
        ((T.V i).transpose.mulVec f)) := by
  rw [frob_outer_mulVec]
  change dotProduct f ((T.V i*(N.transpose*Pinv)*T.U i).mulVec eta)=_
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec,←Matrix.vecMul_transpose (T.V i).transpose f,Matrix.transpose_transpose]

theorem physical_response_word_mem
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→K) (N:Submodule K (MatThree K)) {d:Nat}
    (B:Basis (Fin d) K N) (probe:Fin 2→Fin 3→K)
    (X:N) (j:Fin 2) :
    let M:Matrix (Fin d×Fin 2) I K:=Matrix.of fun p i=>physicalProbeMap N B probe (T.physicalQ eta i) p
    (fun i=>dotProduct (probe j) (T.physicalQ eta i X.val))∈Submodule.span K (Set.range M.row) := by
  let M:Matrix (Fin d×Fin 2) I K:=Matrix.of fun p i=>physicalProbeMap N B probe (T.physicalQ eta i) p
  let R:=Submodule.span K (Set.range M.row)
  have hsum:∑ k:Fin d,B.repr X k • (B k).val=X.val:=by
    have hh:=congrArg (fun y:N=>y.val) (B.sum_repr X)
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using hh
  have hrow:(fun i=>dotProduct (probe j) (T.physicalQ eta i X.val))=
    ∑ k:Fin d,B.repr X k • M.row (k,j) := by
    funext i
    rw [←hsum,map_sum,dotProduct_sum]
    simp only [map_smul,dotProduct_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [hrow]
  exact R.sum_mem (fun k _=>R.smul_mem _ (Submodule.subset_span ⟨(k,j),rfl⟩))

set_option pp.fullNames true
#print axioms tangent_normal_pairing
#print axioms tangent_normal_is_physical
#print axioms leftMatrixLin_injective
#print axioms tangent_alt_le_normal
#print axioms physical_response_gauged_coeff
#print axioms physical_response_word_mem
end M3Integration
