import OutsideSliceBanks
import SupportedPencilSplit
import CapacityIntegration
/-! A common-row binary pencil containing an actual old atom cannot have
at most four labels outside that old triple. This is fullpoint4, not
an arbitrary coefficient-span-four bound. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem common_row_two_tests_impossible730
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (a0 a1 r:Fin 3→K) (ha0:a0≠0) (ha1:a1≠0) (hr:r≠0)
    (hd:K∙a1≠K∙a0)
    (h3:(activeSlice T (Matrix.vecMulVec a0 r)).card=3)
    (h4:(activeSlice T (Matrix.vecMulVec a1 r)\activeSlice T (Matrix.vecMulVec a0 r)).card≤4) :
    False:=by
  classical
  let G0:=activeSlice T (Matrix.vecMulVec a0 r)
  let G1:=activeSlice T (Matrix.vecMulVec a1 r)
  let O:=G1\G0
  have h10:=line_not_mem_other a1 a0 ha1 ha0 hd
  have e0:activeSlice T.reverse.rotate (Matrix.vecMulVec r a0)=G0:=
    activeSlice_reverse_rotate_outer T a0 r
  have e1:activeSlice T.reverse.rotate (Matrix.vecMulVec r a1)=G1:=
    activeSlice_reverse_rotate_outer T a1 r
  have hn:pointBank (Q:=Fin 3) r≤activeU T.reverse.rotate O:=by
    have hh:=outside_new_pointbank h.reverse.rotate r r a0 a1 hr ha0 (by simp)
      (by rw [e0]; exact h3) h10
    rw [e1,e0] at hh
    exact hh
  have hrow:rowOnlyBank (P:=Fin 3) (K∙r)≤activeV T O:=by
    intro M hM
    have hp:M.transpose∈pointBank r:=hM
    have hh:=hn hp
    rw [activeU_reverse_rotate] at hh
    obtain ⟨N,hN,hEq⟩:=Submodule.mem_map.mp hh
    have he:N.transpose=M.transpose:=hEq
    exact (Matrix.transpose_injective he) ▸ hN
  have hlow:=Submodule.finrank_mono hrow
  rw [rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one] at hlow
  have hup:=activeV_finrank_le730 T O
  have ho:O.card≤4:=h4
  have hold:∀ i∈G0,T.V i∈rowOnlyBank (K∙r):=by
    intro i hi
    have hh:=rankOne_support3_transpose_bank h a0 r ha0 hr (by simp) h3 i hi
    exact hh
  have hcap:=exact_fullrow_four_capacity h hI r hr (activeV T O) hrow
    (by omega) (G0∪O) (by
      intro i hi
      rcases Finset.mem_union.mp hi with h0|hO
      · exact hrow (hold i h0)
      · exact Submodule.subset_span ⟨⟨i,hO⟩,rfl⟩)
  have hdis:Disjoint G0 O:=by
    apply Finset.disjoint_left.mpr
    intro i hi ho
    exact (Finset.mem_sdiff.mp ho).2 hi
  rw [Finset.card_union_of_disjoint hdis] at hcap
  have hg:G0.card=3:=h3
  omega

#print axioms common_row_two_tests_impossible730
end M3Low223
