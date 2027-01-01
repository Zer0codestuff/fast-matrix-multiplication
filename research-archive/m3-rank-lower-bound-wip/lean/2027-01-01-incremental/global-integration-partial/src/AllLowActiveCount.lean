import FullSplitTwoFull
import RestrictedSplitLow
import FoundationIntegration

/-! Native fixed-conic all-low active count is between 15 and 17.
The upper endpoint uses the actual saturated split two-full
obstruction, not a rank-sum inequality alone. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem exact_allLow_active_count_bounds
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (he:Module.finrank K E=5) (G:Finset I) (hE:supported T G E)
    (a b:I→Fin 3→K) (hU:∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i)) : 15≤G.card ∧ G.card≤17 := by
  classical
  have hl:=restricted_split_low_card_bound T hT E G hE a b hU
  rw [Fintype.card_fin,he] at hl
  refine ⟨by omega,?_⟩
  let m:I→Nat:=fun i=>if i∈G then 1 else 3
  have hb(i:I):(T.U i).rank≤m i := by
    by_cases h:i∈G
    · rw [show m i=1 from if_pos h,hU i h]
      exact Matrix.rank_vecMulVec_le _ _
    · rw [show m i=3 from if_neg h]
      simpa using Matrix.rank_le_card_width (T.U i)
  have hsum:∑ i,m i=G.card+3*(21-G.card) := by
    rw [←Finset.sum_add_sum_compl G]
    have hG:∑ i∈G,m i=G.card := by
      calc
        (∑ i∈G,m i)=∑ _i∈G,(1:Nat):=Finset.sum_congr rfl (fun i hi=>if_pos hi)
        _=_:=by simp
    have hJ:∑ i∈Gᶜ,m i=3*(21-G.card) := by
      calc
        (∑ i∈Gᶜ,m i)=∑ _i∈Gᶜ,(3:Nat):=Finset.sum_congr rfl (fun i hi=>if_neg (Finset.mem_compl.mp hi))
        _=3*(21-G.card):=by simp [Finset.card_compl,hi,mul_comm]
    rw [hG,hJ]
  have hr:27≤∑ i,(T.U i).rank := by
    have h:=hT.rotate.rotate.split_rank_bound
    simpa [MatrixTape.rotate] using h
  have hsumle:∑ i,(T.U i).rank≤∑ i,m i:=Finset.sum_le_sum (fun i _=>hb i)
  have hGc:G.card≤21:=by simpa [hi] using Finset.card_le_univ G
  have hGle:G.card≤18 := by omega
  by_contra hn
  have hG:G.card=18:=by omega
  have hs:∑ i,m i=27:=by rw [hsum,hG]
  have hex(i:I):(T.U i).rank=m i := by
    by_contra h
    have hlt:(T.U i).rank<m i:=lt_of_le_of_ne (hb i) h
    have hh:=Finset.sum_lt_sum (fun j _=>hb j) ⟨i,Finset.mem_univ _,hlt⟩
    omega
  have hJ:Gᶜ.card=3 := by rw [Finset.card_compl,hi,hG]
  obtain ⟨L,hL,hL2⟩:=Finset.exists_subset_card_eq (by omega:2≤Gᶜ.card)
  obtain ⟨i,j,hij,hLij⟩:=Finset.card_eq_two.mp hL2
  have hiJ:i∈Gᶜ :=hL (by rw [hLij];simp)
  have hjJ:j∈Gᶜ :=hL (by rw [hLij];simp)
  have hi3:(T.U i).rank=3:=by rw [hex,show m i=3 from if_neg (Finset.mem_compl.mp hiJ)]
  have hj3:(T.U j).rank=3:=by rw [hex,show m j=3 from if_neg (Finset.mem_compl.mp hjJ)]
  have hW:=minimal_U_nonzero (exact_length21_minimal hT.rotate.rotate (by decide) (by decide) (by decide) hi.le)
  have hV:=minimal_U_nonzero (exact_length21_minimal hT.rotate (by decide) (by decide) (by decide) hi.le)
  exact saturated_split_no_two_full_middle T.rotate.rotate hT.rotate.rotate hW hV (by change (∑ i,(T.U i).rank)≤27;omega) i j hij hi3 hj3

set_option pp.fullNames true
#print axioms exact_allLow_active_count_bounds
end M3Integration
