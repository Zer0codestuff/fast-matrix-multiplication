import RegularRankTwoHeldFactor
/-! Two native held maps with common two-dimensional image and
common codimension-two kernel have a three-simple shared bank over
an algebraically closed field, by the singular pencil combination. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K] [Infinite K]
local notation "Mat" => Matrix (Fin 3) (Fin 3) K

theorem at_most_two_map_factor (P:Mat→ₗ[K]Mat)
    (hp:Module.finrank K P.range≤2):
    ∃ X Y:Fin 2→Mat,∀ B,P B=∑ j,tracePairLin B (Y j)•X j:=by
  by_cases hn:Module.finrank K P.range=2
  · exact rank_two_map_factor P hn
  · obtain ⟨X,Y,hXY⟩:=rank_one_matrix_map_factor P (by omega)
    refine ⟨![X,0],![Y,0],fun B=>?_⟩
    simpa [Fin.sum_univ_two] using hXY B

theorem two_map_three_simple_bank (P Q:Mat→ₗ[K]Mat)
    (hp:Module.finrank K P.range≤2) (hq:Module.finrank K Q.range≤2)
    (hCommon:Module.finrank K P.range=2→Module.finrank K Q.range=2→Q.range≤P.range∧P.ker≤Q.ker):
    ∃ X Y:Fin 3→Mat,∃ w:Fin 2→Fin 3→K,
      ∀ B,P B=∑ j,(tracePairLin B (Y j)*w 0 j)•X j ∧
          Q B=∑ j,(tracePairLin B (Y j)*w 1 j)•X j:=by
  by_cases hp2:Module.finrank K P.range=2
  · obtain ⟨X,Y,hXY⟩:=rank_two_map_factor P hp2
    have ht:∃ t:K,Module.finrank K (Q-t•P).range≤1:=by
      by_cases hq2:Module.finrank K Q.range=2
      · exact common_rank_two_map_pencil_singular P Q hp2 (hCommon hp2 hq2).1 (hCommon hp2 hq2).2
      · exact ⟨0,by rw [zero_smul,sub_zero];omega⟩
    obtain ⟨t,ht⟩:=ht
    obtain ⟨X0,Y0,h0⟩:=rank_one_matrix_map_factor (Q-t•P) ht
    refine ⟨![X 0,X 1,X0],![Y 0,Y 1,Y0],![( ![1,1,0]),(![t,t,1])],fun B=>⟨?_,?_⟩⟩
    · simpa [Fin.sum_univ_three,Fin.sum_univ_two] using hXY B
    · have hq':Q B=(Q-t•P) B+t•P B:=by change Q B=Q B-t•P B+t•P B;abel
      rw [hq',h0,hXY]
      simp [Fin.sum_univ_three,Fin.sum_univ_two,smul_add,smul_smul,mul_comm,add_assoc,add_comm,add_left_comm]
  · obtain ⟨X0,Y0,h0⟩:=rank_one_matrix_map_factor P (by omega)
    obtain ⟨X,Y,hXY⟩:=at_most_two_map_factor Q hq
    refine ⟨![X0,X 0,X 1],![Y0,Y 0,Y 1],![( ![1,0,0]),(![0,1,1])],fun B=>⟨?_,?_⟩⟩
    · simpa [Fin.sum_univ_three] using h0 B
    · simpa [Fin.sum_univ_three,Fin.sum_univ_two] using hXY B

#print axioms at_most_two_map_factor
#print axioms two_map_three_simple_bank
end M3Atoms
