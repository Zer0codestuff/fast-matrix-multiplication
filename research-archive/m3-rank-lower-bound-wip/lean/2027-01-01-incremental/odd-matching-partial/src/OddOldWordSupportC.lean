import OddOldWordSupportB

/-! Universal lower support of each old central row coordinate. The
argument uses exactly the two native common-column B tests, the
physical point/plane capacities, and actual saturated no-cross. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin M3Integration
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 1300000 in
theorem old_beta_word_support_five666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2):
    5≤(oddBetaWord666 R.T j).card:=by
  classical
  by_contra! hsmall
  let T:=R.T.rotate.rotate
  have h:T.BrentExact:=R.exact.rotate.rotate
  let a:V:=basisE (oldAxis j)
  let r:V:=basisE (oppositeAxis j)
  let s:V:=basisE 2
  let G:=activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec a s)
  have ha:a≠0:=oddBasisNZ _
  have hr:r≠0:=oddBasisNZ _
  have hli:LinearIndependent K (![r,s]:Fin 2→V):=by
    apply linearIndependent_fin2.mpr
    refine ⟨by simpa [s] using (oddBasisNZ (K:=K) 2),fun c he=>?_⟩
    change c•s=r at he
    exact oddBasisDistinct (oppositeAxis j) 2 (by fin_cases j <;> decide)
      (Submodule.mem_span_singleton.mpr ⟨c,he⟩)
  have hsub:=old_B_two_support_subset666 R D j
  change G⊆_ at hsub
  have hc:=Finset.card_le_card hsub
  have hc1:=Finset.card_union_le (oddBetaWord666 R.T j) (oddSetsB j)
  have hc2:=Finset.card_union_le (oddBetaWord666 R.T j∪oddSetsB j)
    ({oddBsolo666 (flipOld666 j),oddCsolo666 (flipOld666 j)}:Finset (Fin 21))
  have hpair:({oddBsolo666 (flipOld666 j),oddCsolo666 (flipOld666 j)}:Finset (Fin 21)).card=2:=by fin_cases j <;> decide
  rw [oddSetsB_card] at hc1
  rw [hpair] at hc2
  have hG9:G.card≤9:=by omega
  have hpoint:pointBank a≤activeU T G:=(pointBank_le_activeU h a r hr).trans
    (by apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩;exact activeU_mem T G _ (Finset.mem_union_left _ i.property))
  let P:Submodule K (Matrix (Fin 3) (Fin 3) K):=rowOnlyBank (Submodule.span K ({r,s}:Set V))
  have hrow:P≤activeV T G:=common_col_union_rowbank666 h a r s ha G rfl
  have hP:Module.finrank K P=6:=by
    have hd:Module.finrank K (Submodule.span K ({r,s}:Set V))=2:=by rw [←pair_range730,finrank_span_eq_card hli,Fintype.card_fin]
    rw [rowOnlyBank_finrank,Fintype.card_fin,hd]
  have hV6:=Submodule.finrank_mono hrow
  rw [hP] at hV6
  have hG6:6≤G.card:=hV6.trans (show Module.finrank K (activeV T G)≤G.card from activeU_cap_card730 T.rotate G)
  have hSyl:=common_col_union_rank_syl666 h a r s ha G rfl (Finset.card_pos.mp (by omega))
  have hG8:8≤G.card:=by
    by_contra! hh
    have hU4:Module.finrank K (activeU T G)≤4:=by omega
    have hcap:=fullpointU_four666 h a ha (activeU T G) hpoint hU4 G (fun i hi=>activeU_mem T G i hi)
    omega
  by_cases he:G.card=8
  · have hV:=common_col_union_rowplane666 h a r s ha hli G he rfl hpoint
    exact old_B_eight_plane_impossible666 R j G he hV hsub
  · have hG9':G.card=9:=by omega
    have hU6:6≤Module.finrank K (activeU T G):=by
      by_contra! hh
      have hcap:=fullpointU_five666 h a ha (activeU T G) hpoint (by omega) G (fun i hi=>activeU_mem T G i hi)
      omega
    have hV:activeV T G=P:=(Submodule.eq_of_le_of_finrank_le hrow (by rw [hP];omega)).symm
    have hIn:oddBsolo666 (flipOld666 j)∈G:=by
      by_contra hn
      have hh:G⊆oddBetaWord666 R.T j∪oddSetsB j∪{oddCsolo666 (flipOld666 j)}:=by
        intro i hi
        rcases Finset.mem_union.mp (hsub hi) with hL|hR
        · exact Finset.mem_union_left _ hL
        · rcases Finset.mem_insert.mp hR with hEq|hC
          · exact False.elim (hn (hEq ▸ hi))
          · exact Finset.mem_union_right _ hC
      have hsum:=Finset.card_le_card hh
      have hc3:=Finset.card_union_le (oddBetaWord666 R.T j∪oddSetsB j) ({oddCsolo666 (flipOld666 j)}:Finset (Fin 21))
      rw [Finset.card_singleton] at hc3
      omega
    exact other_Bsolo_off_rowplane666 R j G hV hIn


#print axioms old_beta_word_support_five666
end M3Odd222
