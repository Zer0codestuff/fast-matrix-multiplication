import SymmetryPenaltyBank
/-! Literal one-entry and two-entry matrices provide exact triangular
skew-defect probes; no characteristic-two division or KCF. -/
open scoped Matrix
namespace M3Foundation
open Module M3Native
variable {K:Type*} [Field K]

def penaltySingle (i j:Fin 3):PenaltyMat K:=Matrix.single i j 1

def penaltyPair (i j:Fin 3):PenaltyMat K:=penaltySingle i j+penaltySingle j i

theorem penaltySingle_mul_entry (A:PenaltyMat K) (i j p q:Fin 3):
    (penaltySingle (K:=K) i j*A) p q=if p=i then A j q else 0:=by
  by_cases hp:p=i
  · subst p
    simp [penaltySingle,Matrix.single_mul_apply_same]
  · rw [penaltySingle,Matrix.single_mul_apply_of_ne 1 i j p q hp A]
    simp [hp]

theorem defect_single_entry (A:PenaltyMat K) (i j p q:Fin 3):
    symmetryDefect A (penaltySingle i j) p q=
      (if p=i then A j q else 0)-(if q=i then A j p else 0):=by
  change (penaltySingle (K:=K) i j*A) p q-(penaltySingle (K:=K) i j*A) q p=_
  rw [penaltySingle_mul_entry,penaltySingle_mul_entry]

theorem defect_pair_entry (A:PenaltyMat K) (i j p q:Fin 3):
    symmetryDefect A (penaltyPair i j) p q=
      ((if p=i then A j q else 0)-(if q=i then A j p else 0))+
      ((if p=j then A i q else 0)-(if q=j then A i p else 0)):=by
  rw [penaltyPair,map_add,Matrix.add_apply,defect_single_entry,defect_single_entry]

theorem defect_pair_on_pair (A:PenaltyMat K) (i j:Fin 3) (hij:i≠j):
    symmetryDefect A (penaltyPair i j) i j=A j j-A i i:=by
  rw [defect_pair_entry]
  simp [hij,hij.symm] <;> ring

theorem penaltySingle_diag_mem_one (i:Fin 3):
    penaltySingle i i∈symmetryBank (1:PenaltyMat K):=by
  have ht:(penaltySingle (K:=K) i i).transpose=penaltySingle i i:=by simp [penaltySingle,Matrix.transpose_single]
  apply (mem_symmetryBank_iff _ _).mpr
  intro p q
  rw [Matrix.mul_one]
  exact congrFun (congrFun ht q) p

theorem penaltyPair_mem_one (i j:Fin 3):penaltyPair i j∈symmetryBank (1:PenaltyMat K):=by
  have ht:(penaltyPair (K:=K) i j).transpose=penaltyPair i j:=by
    simp [penaltyPair,penaltySingle,Matrix.transpose_add,Matrix.transpose_single,add_comm]
  apply (mem_symmetryBank_iff _ _).mpr
  intro p q
  rw [Matrix.mul_one]
  exact congrFun (congrFun ht q) p

theorem penaltySingle_last_mem_rankTwo (i:Fin 3):penaltySingle i 2∈symmetryBank (rankTwoDiag:PenaltyMat K):=by
  apply (symmetryBank_rankTwo_iff _).mpr
  simp [penaltySingle,Matrix.single_apply]

theorem penaltySingle_diag_mem_rankTwo (i:Fin 3):penaltySingle i i∈symmetryBank (rankTwoDiag:PenaltyMat K):=by
  apply (symmetryBank_rankTwo_iff _).mpr
  fin_cases i <;> simp [penaltySingle,Matrix.single_apply]

theorem penaltyPair_mem_rankTwo (i j:Fin 3) (hi:i≠2) (hj:j≠2):
    penaltyPair i j∈symmetryBank (rankTwoDiag:PenaltyMat K):=by
  apply (symmetryBank_rankTwo_iff _).mpr
  refine ⟨?_,?_,?_⟩
  · simp [penaltyPair,penaltySingle,Matrix.single_apply,hi,hj]
  · simp [penaltyPair,penaltySingle,Matrix.single_apply,hi,hj]
  · have hh:=(mem_symmetryBank_iff _ _).mp (penaltyPair_mem_one (K:=K) i j) 0 1
    simpa only [Matrix.mul_one] using hh

theorem fin3_two_other (j:Fin 3):∃ i k:Fin 3,i≠j∧k≠j∧k≠i:=by
  fin_cases j
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

theorem fin3_third_index (i j:Fin 3) (hij:i≠j):∃ k:Fin 3,k≠i∧k≠j:=by
  fin_cases i <;> fin_cases j <;> first
  | exact (hij rfl).elim
  | exact ⟨0,by decide,by decide⟩
  | exact ⟨1,by decide,by decide⟩
  | exact ⟨2,by decide,by decide⟩

#print axioms defect_single_entry
#print axioms defect_pair_entry
#print axioms penaltyPair_mem_rankTwo
end M3Foundation
