import E1430Proof05B
import Weighted233NativeBanks


/- Exact body of BSplitDelete1430.lean; imports hoisted. -/
/-! Full five-label V spans on the B-side. Deleting any one label
preserves the union rank seven, because the intact group still supplies
the rowbank and the fullpoint4 capacity prevents a dimension drop. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem activeV_union1430 (T:Tape730 (K:=K)) (G H:Finset (Fin 21)):
    activeV T (G∪H)=activeV T G⊔activeV T H:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    rcases Finset.mem_union.mp i.property with hi|hi
    · exact (show activeV T G≤_ from le_sup_left) (activeV_mem T _ _ hi)
    · exact (show activeV T H≤_ from le_sup_right) (activeV_mem T _ _ hi)
  · exact sup_le (native_activeV_mono T Finset.subset_union_left)
      (native_activeV_mono T Finset.subset_union_right)

theorem B_full_group_delete1430 (R:Raw1430 K) (F:FramesB1430 R)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430)
    (g:Fin 2) (i:Fin 21) (hi:i∈E.G g):
    rowOnlyBank (K∙R.B.col 0)⊔activeV (SB1430 R) ((E.G g).erase i)=activeV (SB1430 R) (E.G g):=by
  classical
  let T:=SB1430 R
  let r:=R.B.col 0
  let H:=rowOnlyBank (K∙r)⊔activeV T ((E.G g).erase i)
  have hT:T.BrentExact:=R.exact.rotate.reverse
  have hr:r≠0:=R.B.colNZ 0
  have hS:activeSlice T (Matrix.vecMulVec (R.B.row 0) r)=B0set1430:=SB_C_support1430 R 0
  have hP:=B_plane_exact8_1430 R F
  have hI₀:∀i∈IB8_1430,wRow T r i=0:=fun i hi=>(mem_plane730 T r i).mp (hP.symm▸hi)
  have hrow:=rowbank_of_full_section1430 hT (R.B.row 0) r IB8_1430 hI₀ E g
  have hle:H≤activeV T (E.G g):=sup_le hrow
    (native_activeV_mono T (Finset.erase_subset _ _))
  have hd:Module.finrank K (activeV T (E.G g))=5:=stationary_group_rank1430 hT (R.B.row 0) r hr IB8_1430 hI₀ E g
  apply Submodule.eq_of_le_of_finrank_le hle
  by_contra! hsmall
  have hlt:Module.finrank K H<Module.finrank K (activeV T (E.G g)):=hsmall
  rw [hd] at hlt
  have hH:Module.finrank K H≤4:=Nat.le_of_lt_succ hlt
  have hcard:((E.G g).erase i).card=4:=by rw [Finset.card_erase_of_mem hi,E.card5 g]
  have hdis:Disjoint ((E.G g).erase i) B0set1430:=by
    apply Finset.disjoint_left.mpr
    intro k hk hB
    have hg:=Finset.mem_of_mem_erase hk
    have hh:k∈E.G 0∪E.G 1:=by
      rcases (show g=0∨g=1 by omega) with rfl|rfl
      · exact Finset.mem_union_left _ hg
      · exact Finset.mem_union_right _ hg
    rw [E.partition] at hh
    exact (Finset.mem_sdiff.mp hh).2 hB
  have hcap:=exact_fullrow_four_capacity hT (by simp) r hr H le_sup_left hH
    (((E.G g).erase i)∪B0set1430) (by
      intro k hk
      rcases Finset.mem_union.mp hk with hk|hk
      · exact (show activeV T ((E.G g).erase i)≤H from le_sup_right) (activeV_mem T _ _ hk)
      · apply (show rowOnlyBank (K∙r)≤H from le_sup_left)
        exact rankOne_support3_transpose_bank hT (R.B.row 0) r (R.B.rowNZ 0) hr (by simp)
          (by rw [hS];decide) k (hS.symm▸hk))
  rw [Finset.card_union_of_disjoint hdis,hcard,show B0set1430.card=3 by decide] at hcap
  omega

theorem B_core_rank1430 (R:Raw1430 K) (F:FramesB1430 R)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430):
    Module.finrank K (activeV (SB1430 R) CoreJ1430)=7:=by
  classical
  let T:=SB1430 R
  let r:=R.B.col 0
  let J:Finset (Fin 21):=Finset.univ\IB8_1430
  have hT:T.BrentExact:=R.exact.rotate.reverse
  have hr:r≠0:=R.B.colNZ 0
  have hS:activeSlice T (Matrix.vecMulVec (R.B.row 0) r)=B0set1430:=SB_C_support1430 R 0
  have hP:=B_plane_exact8_1430 R F
  have hI₀:∀i∈IB8_1430,wRow T r i=0:=fun i hi=>(mem_plane730 T r i).mp (hP.symm▸hi)
  have hn:∀i∈J,wRow T r i≠0:=by
    intro i hi he
    exact (Finset.mem_sdiff.mp hi).2 (hP▸(mem_plane730 T r i).mpr he)
  have h4:=exterior_plane8_code_rank hT (by simp) (by simp) (by simp) (by simp) r hr J
    (by decide) (fun i hi=>hI₀ i (by simpa [J] using hi)) hn
  have hrow:rowOnlyBank (K∙r)≤activeV T CoreJ1430:=by
    have hh:=rowbank_of_full_section1430 hT (R.B.row 0) r IB8_1430 hI₀ E 0
    exact le_trans hh (native_activeV_mono T (by rw [←show E.G 0∪E.G 1=CoreJ1430 from E.partition.trans (by decide)];exact Finset.subset_union_left))
  have he:activeV T J=activeV T CoreJ1430:=by
    rw [show J=CoreJ1430∪B0set1430 by decide,activeV_union1430]
    apply sup_eq_left.mpr
    apply Submodule.span_le.mpr
    rintro M ⟨k,rfl⟩
    exact hrow (rankOne_support3_transpose_bank hT (R.B.row 0) r (R.B.rowNZ 0) hr (by simp)
      (by rw [hS];decide) k (hS.symm▸k.property))
  have hdim:=exterior_beta_rank_rowbank T r hr J
  rw [he,sup_eq_right.mpr hrow,Fintype.card_fin,h4] at hdim
  exact hdim

theorem B_core_delete_rank1430 (R:Raw1430 K) (F:FramesB1430 R)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430)
    (i:Fin 21) (hi:i∈CoreJ1430):
    Module.finrank K (activeV (SB1430 R) (CoreJ1430.erase i))=7:=by
  classical
  let T:=SB1430 R
  let r:=R.B.col 0
  have hT:T.BrentExact:=R.exact.rotate.reverse
  have hP:=B_plane_exact8_1430 R F
  have hI₀:∀i∈IB8_1430,wRow T r i=0:=fun i hi=>(mem_plane730 T r i).mp (hP.symm▸hi)
  have hpart:E.G 0∪E.G 1=CoreJ1430:=E.partition.trans (by decide)
  have hmem:i∈E.G 0∪E.G 1:=hpart.symm▸hi
  have he:activeV T (CoreJ1430.erase i)=activeV T CoreJ1430:=by
    rcases Finset.mem_union.mp hmem with h0|h1
    · have hnot:i∉E.G 1:=fun hh=>Finset.disjoint_left.mp E.separate h0 hh
      have hrow:=rowbank_of_full_section1430 hT (R.B.row 0) r IB8_1430 hI₀ E 1
      have hdel:=B_full_group_delete1430 R F E 0 i h0
      rw [←hpart,Finset.erase_union_distrib,Finset.erase_eq_of_notMem hnot,activeV_union1430,activeV_union1430]
      apply le_antisymm
      · exact sup_le (le_trans (native_activeV_mono T (Finset.erase_subset _ _)) le_sup_left) le_sup_right
      · apply sup_le _ le_sup_right
        rw [←hdel]
        exact sup_le (le_trans hrow le_sup_right) le_sup_left
    · have hnot:i∉E.G 0:=fun hh=>Finset.disjoint_left.mp E.separate hh h1
      have hrow:=rowbank_of_full_section1430 hT (R.B.row 0) r IB8_1430 hI₀ E 0
      have hdel:=B_full_group_delete1430 R F E 1 i h1
      rw [←hpart,Finset.erase_union_distrib,Finset.erase_eq_of_notMem hnot,activeV_union1430,activeV_union1430]
      apply le_antisymm
      · exact sup_le le_sup_left (le_trans (native_activeV_mono T (Finset.erase_subset _ _)) le_sup_right)
      · apply sup_le le_sup_left
        rw [←hdel]
        exact sup_le (le_trans hrow le_sup_left) le_sup_right
  rw [he,B_core_rank1430 R F E]

#print axioms B_full_group_delete1430
#print axioms B_core_rank1430
#print axioms B_core_delete_rank1430
end M3Low1430
