import PlaneFiveChartProbe730
/-! Every separated probe ratio fibre on the thirteen remaining
labels has at most eight by the literal thin-row capacity. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem PU_ratio_fibre_cap730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (hplane:plane730 T.reverse vec1=pu5set730)
    (P:FiveProbe730 T.reverse (vec1:Fin 3→K)) (l:K):
    Nat.card {i:{j // j∈common730} // T.reverse.gamma (Matrix.vecMulVec P.y vec1) i/
        T.reverse.gamma (Matrix.vecMulVec P.x vec1) i=l}≤8:=by
  classical
  let S:=T.reverse
  let t:{i // i∈common730}→K:=fun j=>S.gamma (Matrix.vecMulVec P.y vec1) j/S.gamma (Matrix.vecMulVec P.x vec1) j
  let G:=groupLabels common730 t l
  change Nat.card {i // t i=l}≤8
  rw [←groupLabels_card common730 t l]
  by_cases hn:G.Nonempty
  · obtain ⟨i,hi⟩:=hn
    let j:{i // i∈common730}:=⟨i,groupLabels_subset _ _ _ hi⟩
    have he:t j=l:=(groupLabels_mem_iff common730 t l j).mp hi
    have hw:wRow S vec1 i≠0:=by
      intro hz
      have hh:i∈pu5set730:=by rw [←hplane,mem_plane730];exact hz
      have ht:Disjoint common730 pu5set730:=by decide
      exact (Finset.disjoint_left.mp ht) j.property hh
    have hd:Disjoint G pu5set730:=Finset.disjoint_left.mpr (fun k hk hm=>
      (Finset.disjoint_left.mp (by decide:Disjoint common730 pu5set730)) (groupLabels_subset _ _ _ hk) hm)
    have hcap:=exact_thin_row_capacity h.reverse (by simp) vec1 (wRow S vec1 i) vec1_ne730 hw
      (G∪pu5set730) (by
        intro k hk
        rcases Finset.mem_union.mp hk with hk|hk
        · let z:{i // i∈common730}:=⟨k,groupLabels_subset _ _ _ hk⟩
          exact P.sep z j (((groupLabels_mem_iff common730 t l z).mp hk).trans he.symm)
        · have hh:wRow S vec1 k=0:=by rw [←hplane,mem_plane730] at hk;exact hk
          rw [hh];exact Submodule.zero_mem _)
    rw [Finset.card_union_of_disjoint hd,show pu5set730.card=5 by decide] at hcap
    exact Nat.le_of_add_le_add_right (show G.card+5≤8+5 by omega)
  · have hh:G=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    rw [show groupLabels common730 t l=G from rfl,hh,Finset.card_empty]
    omega

#print axioms PU_ratio_fibre_cap730
end M3Low223
