import PlaneSixPartition730
import Chart730Incidence
/-! The seven-label high group of an exact-six plane gives a
saturated complementary physical plane of eight. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem activeU_cap_card730 (T:Tape730 (K:=K)) (L:Finset (Fin 21)):
    Module.finrank K (activeU T L)≤L.card:=by
  have he:=finrank_span_le_card (R:=K) (Set.range (fun j:{j // j∈L}=>T.U j))
  rw [Set.toFinset_card] at he
  exact he.trans ((Fintype.card_range_le _).trans_eq (Fintype.card_coe L))

theorem activeU_union_le730 (T:Tape730 (K:=K)) (L H:Finset (Fin 21)):
    activeU T (L∪H)≤activeU T L⊔activeU T H:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases Finset.mem_union.mp i.property with hi|hi
  · exact (show activeU T L≤_ from le_sup_left) (activeU_mem T _ _ hi)
  · exact (show activeU T H≤_ from le_sup_right) (activeU_mem T _ _ hi)

theorem high_group_companion730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (r w:(Fin 3→K)) (hr:r≠0) (hw:w≠0)
    (I₀ H L K':Finset (Fin 21)) (h6:I₀.card=6)
    (hplane:∀i∈I₀,wRow T r i=0)
    (hH:H⊆Finset.univ\I₀) (h7:H.card=7) (hL:L.card=3)
    (hcomp:(Finset.univ\I₀)\H=L∪K')
    (hW:∀i∈H,wRow T r i∈K∙w)
    (hK:Module.finrank K (activeU T K')=3):
    let G:=(Finset.univ\I₀)\H
    G.card=8∧(∀i∈G,wRow T.rotate w i=0)∧
      (∀i∈Finset.univ\G,wRow T.rotate w i≠0):=by
  classical
  let J:=Finset.univ\I₀
  let G:=J\H
  let E:Submodule K (Mat3 (K:=K)):=(exteriorAlpha T G).ker
  have hspan:Module.finrank K (activeU T G)≤6:=by
    change Module.finrank K (activeU T ((Finset.univ\I₀)\H))≤6
    rw [hcomp]
    have hsub:=Submodule.finrank_mono (activeU_union_le730 T L K')
    have he:=Submodule.finrank_sup_add_finrank_inf_eq (activeU T L) (activeU T K')
    have hh:=activeU_cap_card730 T L
    rw [hL] at hh
    omega
  have he:Module.finrank K E≥3:=by
    have hh:=LinearMap.finrank_range_add_finrank_ker (exteriorAlpha T G)
    rw [exteriorAlpha_finrank,Module.finrank_matrix,Module.finrank_self,Fintype.card_fin] at hh
    change Module.finrank K (activeU T G)+Module.finrank K E=9 at hh
    omega
  obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
  have hl:E≤rowOnlyBank (K∙w):=by
    intro A hA
    apply plane_selector_common_row h r s0 hs0 H w A _ hW
    intro i hi
    by_cases hj:i∈I₀
    · exact Or.inr (hplane i hj)
    · left
      have hg:i∈G:=by simp [G,J,hj,hi]
      exact congrFun (LinearMap.mem_ker.mp hA) ⟨i,hg⟩
  have hd:Module.finrank K (rowOnlyBank (P:=Fin 3) (K∙w))=3:=by
    rw [rowOnlyBank_finrank,finrank_span_singleton hw,Fintype.card_fin,mul_one]
  have hfull:E=rowOnlyBank (K∙w):=Submodule.eq_of_le_of_finrank_le hl (by rw [hd];exact he)
  have hc:G.card=8:=by
    change ((Finset.univ\I₀)\H).card=8
    rw [Finset.card_sdiff_of_subset hH]
    simp [Finset.card_sdiff,h6,h7]
  have hpr:∀i∈G,wRow T.rotate w i=0:=by
    intro i hi
    apply (wRow_eq_zero_iff T.rotate w i).mpr
    apply all_row_tests_zero_implies_plane T w i
    intro q
    have hA:Matrix.vecMulVec q w∈E:=by
      rw [hfull]
      intro j
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact congrFun (LinearMap.mem_ker.mp hA) ⟨i,hi⟩
  have hcap:=exact_plane_capacity8 h (by simp) (dotLin w).ker
    (by
      have hh:=nonzeroForm_ker_finrank (dotLin w) (fun hz=>hw (dotLin_injective (by simpa using hz)))
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
      omega) (plane730 T.rotate w) (fun j hj=>(wRow_eq_zero_iff T.rotate w j).mp ((mem_plane730 T.rotate w j).mp hj))
  exact ⟨hc,hpr,by
    intro i hi he
    have hsub:insert i G⊆plane730 T.rotate w:=by
      intro j hj
      rw [mem_plane730]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he
      · exact hpr j hj
    have hm:=Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,hc] at hm
    omega⟩

#print axioms activeU_cap_card730
#print axioms activeU_union_le730
#print axioms high_group_companion730
end M3Low223
