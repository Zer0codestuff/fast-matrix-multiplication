import TriangleSupportSets
import ZeroSurplusCommonColumn

/-! Concrete zero-product and nine-label common-top terminal on the
exact [14,11,7] chart. The ten-label common-top case is separated
for its dual parallelism argument. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def oldVPlanePair:Finset TriangleSlots:={Sum.inl 3,Sum.inl 6}

theorem oldVPlanePair_disjoint:Disjoint D.commonTopSupport oldVPlanePair:=by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have he:i=Sum.inl 3∨i=Sum.inl 6:=by simpa [oldVPlanePair] using hj
  rcases he with rfl|rfl
  · have hh: (3:Fin 11)∈({8,9,10}:Finset (Fin 11)):=(oldKnownSet_inl_iff _ _ _).mp hi
    exact (by decide : (3:Fin 11)∉({8,9,10}:Finset (Fin 11))) hh
  · have hh: (6:Fin 11)∈({8,9,10}:Finset (Fin 11)):=(oldKnownSet_inl_iff _ _ _).mp hi
    exact (by decide : (6:Fin 11)∉({8,9,10}:Finset (Fin 11))) hh

theorem oldVPlanePair_mem (i:TriangleSlots) (hi:i∈oldVPlanePair):
    (D.C.extend D.R).V i∈rowOnlyBank (P:=Fin 3) rowPlane1:=by
  classical
  have he:i=Sum.inl 3∨i=Sum.inl 6:=by simpa [oldVPlanePair] using hi
  rcases he with rfl|rfl
  · intro j;apply (rowPlane1_mem _).mpr
    change D.C.V 3 j 1=0
    fin_cases j <;>simp [M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1]
  · intro j;apply (rowPlane1_mem _).mpr
    change D.C.V 6 j 1=0
    fin_cases j <;>simp [M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2]

theorem commonTop_zero_surplus_impossible (hsize:Module.finrank K D.UquotSpan+6=D.commonTopSupport.card):False:=
  zero_surplus_common_column D.exact (by decide) D.commonTopSupport oldVPlanePair (by decide)
    D.oldVPlanePair_disjoint rowPlane1 rowPlane1_rank D.oldVPlanePair_mem D.commonTop_native_supported hsize

theorem plus_zero_complement:D.plusZeroW=Finset.univ\D.plusActiveW:=by
  classical
  ext i;simp [plusZeroW,plusActiveW]

theorem plus_active_at_least_five:5≤D.plusActiveW.card:=by
  classical
  have h:=D.W_zero_count
  rw [D.plus_zero_complement,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin] at h
  have hle:=Finset.card_le_univ D.plusActiveW
  rw [Fintype.card_fin] at hle
  omega

theorem incoming_product_zero_impossible (hz:∀i:Fin 10,maskEval (TFwd (D.C.x 5)) (D.R.U i)=0∨maskEval TPlus (D.R.W i)=0):False:=by
  classical
  have hp:∀i∈D.plusActiveW,maskEval (TFwd (D.C.x 5)) (D.R.U i)=0:=by
    intro i hi
    rcases hz i with h|h
    · exact h
    · exact False.elim ((Finset.mem_filter.mp hi).2 h)
  have hle:D.plusActiveW⊆D.fwdZeroU:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp i hi⟩
  have hc:=Finset.card_le_card hle
  have h5:=D.plus_active_at_least_five
  have hcap:=D.U_zero_count
  have hcard:D.plusActiveW.card=5:=by omega
  have hsup:=D.commonTop_card
  have hr:=D.commonTop_zero_rank hp
  exact D.commonTop_zero_surplus_impossible (by omega)

theorem common_top_nine_impossible (p:Fin 2→K) (h:∀i∈D.plusActiveW,maskEval (TFwd (D.C.x 5)) (D.R.U i)∈K∙p)
    (hn:∃i∈D.plusActiveW,maskEval (TFwd (D.C.x 5)) (D.R.U i)≠0) (h9:D.commonTopSupport.card=9):False:=by
  classical
  have hr:=D.commonTop_ratio_rank p h hn
  exact D.commonTop_zero_surplus_impossible (by omega)

end ExactTriangleChart
#print axioms ExactTriangleChart.incoming_product_zero_impossible
#print axioms ExactTriangleChart.common_top_nine_impossible
end M3TwoTriangle
