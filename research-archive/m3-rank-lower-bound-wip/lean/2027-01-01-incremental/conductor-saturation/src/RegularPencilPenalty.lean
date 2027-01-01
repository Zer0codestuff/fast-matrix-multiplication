import SymmetryPenaltyProbes
/-! If a normalized regular pencil direction is not scalar, two
literal symmetric probes enforce two independent extra constraints. -/
open scoped Matrix
namespace M3Foundation
open Module
variable {K:Type*} [Field K]

theorem regular_pencil_penalty
    (A:PenaltyMat K) (E:Submodule K (PenaltyMat K))
    (hE:E≤symmetryBank (1:PenaltyMat K)) (hA:E≤symmetryBank A)
    (hns:∀ a:K,A≠a•1):Module.finrank K E≤4:=by
  classical
  by_cases hoff:∃ (i j:Fin 3),i≠j∧A i j≠0
  · obtain ⟨i,j,hij,ha⟩:=hoff
    obtain ⟨k,hki,hkj⟩:=fin3_third_index i j hij
    apply symmetry_penalty_two_probes _ _ symmetryBank_one_le_six hE A hA
      (penaltySingle i i) (penaltyPair i k) (penaltySingle_diag_mem_one _) (penaltyPair_mem_one _ _) i j k j
    · simpa [defect_single_entry,hij.symm] using ha
    · simp [defect_single_entry,hki,hij.symm]
    · simpa [defect_pair_entry,hki,hij.symm,hkj.symm] using ha
  · have hOff (i j:Fin 3) (hij:i≠j):A i j=0:=by
      by_contra hn
      exact hoff ⟨i,j,hij,hn⟩
    have hd:∃ j:Fin 3,A 0 0≠A j j:=by
      by_contra hbad
      push Not at hbad
      apply hns (A 0 0)
      ext i j
      by_cases he:i=j
      · subst j
        simpa [Matrix.smul_apply,Matrix.one_apply] using (hbad i).symm
      · simp [Matrix.smul_apply,Matrix.one_apply,he,hOff i j he]
    obtain ⟨j,hj⟩:=hd
    let i:Fin 3:=0
    have hij:i≠j:=by intro he;apply hj;rw [←he]
    obtain ⟨k,hki,hkj⟩:=fin3_third_index i j hij
    have hfirst:symmetryDefect A (penaltyPair i j) i j≠0:=by
      rw [defect_pair_on_pair _ _ _ hij]
      exact sub_ne_zero.mpr hj.symm
    by_cases hk:A i i≠A k k
    · apply symmetry_penalty_two_probes _ _ symmetryBank_one_le_six hE A hA
        (penaltyPair i j) (penaltyPair i k) (penaltyPair_mem_one _ _) (penaltyPair_mem_one _ _) i j i k hfirst
      · simp [defect_pair_entry,hki,hij,hki.symm,hkj,hOff j k hkj.symm]
      · rw [defect_pair_on_pair _ _ _ hki.symm]
        exact sub_ne_zero.mpr hk.symm
    · have hk0:A i i=A k k:=not_ne_iff.mp hk
      have hkj':A j j≠A k k:=fun he=>hj (hk0.trans he.symm)
      apply symmetry_penalty_two_probes _ _ symmetryBank_one_le_six hE A hA
        (penaltyPair i j) (penaltyPair j k) (penaltyPair_mem_one _ _) (penaltyPair_mem_one _ _) i j j k hfirst
      · simp [defect_pair_entry,hij.symm,hkj,hki,hkj.symm,hOff i k hki.symm]
      · rw [defect_pair_on_pair _ _ _ hkj.symm]
        exact sub_ne_zero.mpr hkj'.symm

#print axioms regular_pencil_penalty
end M3Foundation
