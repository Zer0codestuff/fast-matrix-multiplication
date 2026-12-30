import ChartZeroPVTerminal730
import ChartOnePUZeroTerminal730
import ChartOnePUSeven730
import ChartOnePVSeven730
/-! All exact-seven branches, including the general chart-zero
dummy parameter and the previously covered-extra overlap. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem finset_one_extra730 (F G:Finset (Fin 21)) (hsub:F⊆G) (hc:G.card=F.card+1):
    ∃k:Fin 21,k∈G∧k∉F∧G=insert k F:=by
  classical
  have he:(G\F).card=1:=by rw [Finset.card_sdiff_of_subset hsub,hc];omega
  obtain ⟨k,hk⟩:=Finset.card_eq_one.mp he
  have hmem:k∈G\F:=by rw [hk];simp
  refine ⟨k,(Finset.mem_sdiff.mp hmem).1,(Finset.mem_sdiff.mp hmem).2,?_⟩
  apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset (Finset.mem_sdiff.mp hmem).1 hsub) _).symm
  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hmem).2,hc]

theorem chartZero_PV_not_seven730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730ZeroGeneral T):
    (plane730 T.rotate.rotate vec0).card≠7:=by
  intro hh
  obtain ⟨k,hk,hnot,hplane⟩:=finset_one_extra730 pv6set730 (plane730 T.rotate.rotate vec0) (chartZeroGeneral_PV_in C)
    (by rw [hh];decide)
  have he:k=7∨13≤k.val:=(chartZeroGeneral_PV_out C k hk).resolve_left hnot
  have hgood:k∉({2,4,6,8,9,10,11,12}:Finset (Fin 21)):=by
    rcases he with rfl|he
    · decide
    · intro hm
      have hh:∀i:Fin 21,i∈({2,4,6,8,9,10,11,12}:Finset (Fin 21))→i.val<13:=by decide
      have ht:=hh k hm
      omega
  exact chartZero_PV_exact7_terminal730 h C k hgood hplane

theorem chartOne_PU_not_seven730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T):
    (plane730 T.reverse vec1).card≠7:=by
  intro hh
  by_cases hz:C.z=0
  · have hsub:pu6set730⊆plane730 T.reverse vec1:=by
      have he:pu6set730=insert 11 pu5set730:=by decide
      rw [he]
      exact Finset.insert_subset ((chartOne_PU_11 C).mpr hz) (chartOne_PU_in C)
    obtain ⟨k,hk,hnot,hplane⟩:=finset_one_extra730 pu6set730 (plane730 T.reverse vec1) hsub (by rw [hh];decide)
    have he:k=5∨13≤k.val:=by
      rcases chartOne_PU_out C k hk with hm|rfl|hm|hm
      · exact False.elim (hnot ((show pu5set730⊆pu6set730 by decide) hm))
      · exact Or.inl rfl
      · exact False.elim (hnot (hm.1.symm▸(by decide:11∈pu6set730)))
      · exact Or.inr hm
    have hgood:k∉({1,3,6,8,9,10,11,12}:Finset (Fin 21)):=by
      rcases he with rfl|he
      · decide
      · intro hm
        have hh:∀i:Fin 21,i∈({1,3,6,8,9,10,11,12}:Finset (Fin 21))→i.val<13:=by decide
        have ht:=hh k hm
        omega
    exact chartOne_PU_zero_exact7_terminal730 h C hz k hgood hplane
  · exact chartOne_PU_exact7_nonzero730 h C hz hh

#print axioms finset_one_extra730
#print axioms chartZero_PV_not_seven730
#print axioms chartOne_PU_not_seven730
end M3Low223
