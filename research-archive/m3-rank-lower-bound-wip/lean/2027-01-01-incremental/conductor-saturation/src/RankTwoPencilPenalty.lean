import SymmetryPenaltyProbes
/-! A rank-two normalized pencil with no joint kernel allows at most
four common symmetric dimensions, whether or not its whole pencil is
singular. -/
open scoped Matrix
namespace M3Foundation
open Module M3Native
variable {K:Type*} [Field K]

theorem rankTwo_pencil_penalty
    (B:PenaltyMat K) (E:Submodule K (PenaltyMat K))
    (hE:E≤symmetryBank (rankTwoDiag:PenaltyMat K)) (hB:E≤symmetryBank B)
    (hcol:∃ i:Fin 3,B i 2≠0):Module.finrank K E≤4:=by
  classical
  by_cases hr:∃ j:Fin 3,B 2 j≠0
  · obtain ⟨j,hj⟩:=hr
    obtain ⟨i,k,hij,hkj,hki⟩:=fin3_two_other j
    apply symmetry_penalty_two_probes _ _ symmetryBank_rankTwo_le_six hE B hB
      (penaltySingle i 2) (penaltySingle k 2) (penaltySingle_last_mem_rankTwo _) (penaltySingle_last_mem_rankTwo _)
      i j k j
    · simpa [defect_single_entry,hij.symm] using hj
    · simp [defect_single_entry,hki,hij.symm]
    · simpa [defect_single_entry,hkj.symm] using hj
  · have hr0(j:Fin 3):B 2 j=0:=by by_contra hbad;exact hr ⟨j,hbad⟩
    obtain ⟨i,hi⟩:=hcol
    have hi2:i≠2:=by intro he;exact hi (by rw [he];exact hr0 2)
    obtain ⟨k,hki,hk2⟩:∃ k:Fin 3,k≠i∧k≠2:=by
      fin_cases i <;> first
      | exact (hi2 rfl).elim
      | exact ⟨0,by decide,by decide⟩
      | exact ⟨1,by decide,by decide⟩
    apply symmetry_penalty_two_probes _ _ symmetryBank_rankTwo_le_six hE B hB
      (penaltySingle i i) (penaltyPair i k) (penaltySingle_diag_mem_rankTwo _) (penaltyPair_mem_rankTwo _ _ hi2 hk2)
      i 2 k 2
    · simpa [defect_single_entry,hi2.symm] using hi
    · simp [defect_single_entry,hki,hi2.symm]
    · simpa [defect_pair_entry,hki,hi2.symm,hk2.symm] using hi

#print axioms rankTwo_pencil_penalty
end M3Foundation
