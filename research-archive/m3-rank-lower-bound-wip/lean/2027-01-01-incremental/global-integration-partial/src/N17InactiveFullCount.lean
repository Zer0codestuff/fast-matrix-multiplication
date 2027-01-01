import AllLowActiveCount

/-! Seventeen low active U terms force at least three full-U sites
among the four inactive labels. The potentially exact two-full
case saturates the split and is forbidden. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem n17_three_full_inactive
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (G:Finset I) (hG:G.card=17) (hU:∀ i∈G,(T.U i).rank≤1) :
    3≤(Gᶜ.filter (fun i=>(T.U i).rank=3)).card := by
  classical
  let F:=Gᶜ.filter (fun i=>(T.U i).rank=3)
  change 3≤F.card
  have hJ:Gᶜ.card=4:=by rw [Finset.card_compl,hi,hG]
  have hGl:∑ i∈G,(T.U i).rank≤17 := by
    calc
      _≤∑ _i∈G,1:=Finset.sum_le_sum hU
      _=17:=by simp [hG]
  have hJl:∑ i∈Gᶜ,(T.U i).rank≤8+F.card := by
    let m:I→Nat:=fun i=>2+(if (T.U i).rank=3 then 1 else 0)
    have hm(i:I):(T.U i).rank≤m i := by
      have hh:=Matrix.rank_le_card_width (T.U i)
      rw [Fintype.card_fin] at hh
      by_cases he:(T.U i).rank=3
      · simp [m,he]
      · simp [m,he];omega
    have hsum:∑ i∈Gᶜ,m i=8+F.card := by
      simp only [m,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      rw [show (∑ i∈Gᶜ,if (T.U i).rank=3 then 1 else 0)=F.card by
        rw [←Finset.sum_filter];simp [F]]
      rw [hJ];omega
    exact (Finset.sum_le_sum (fun i _=>hm i)).trans_eq hsum
  have hsum:∑ i,(T.U i).rank≤25+F.card := by
    rw [←Finset.sum_add_sum_compl G]
    omega
  have hr:27≤∑ i,(T.U i).rank := by
    have h:=hT.rotate.rotate.split_rank_bound
    simpa [MatrixTape.rotate] using h
  by_contra! h
  have hF:F.card=2:=by omega
  obtain ⟨i,j,hij,he⟩:=Finset.card_eq_two.mp hF
  have hiF:i∈F:=by rw [he];simp
  have hjF:j∈F:=by rw [he];simp
  have hi3: (T.U i).rank=3 := (Finset.mem_filter.mp hiF).2
  have hj3: (T.U j).rank=3 := (Finset.mem_filter.mp hjF).2
  have hW:=minimal_U_nonzero (exact_length21_minimal hT.rotate.rotate (by decide) (by decide) (by decide) hi.le)
  have hV:=minimal_U_nonzero (exact_length21_minimal hT.rotate (by decide) (by decide) (by decide) hi.le)
  exact saturated_split_no_two_full_middle T.rotate.rotate hT.rotate.rotate hW hV (by change (∑ i,(T.U i).rank)≤27;omega) i j hij hi3 hj3

set_option pp.fullNames true
#print axioms n17_three_full_inactive
end M3Integration
