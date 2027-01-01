import TriangleSupportSets
import CommonTopMaskCaps
import CommonTopNativeTests

/-! Native support size and exact U quotient rank for the zero and
common-top product branches. At this stage no geometric exclusion
has been asserted: the rank budgets are direct consequences of the
literal chart, known dual axes and one native projection. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def UquotSpan:Submodule K (Fin 6→K):=
  labelSpan (K:=K) (fun i=>topTwoRows ((D.C.extend D.R).U i)) D.commonTopSupport

theorem commonTop_card:D.commonTopSupport.card=3+D.plusActiveW.card:=by
  classical
  rw [commonTopSupport,oldKnownSet,Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective]
    norm_num
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
    contradiction

theorem commonTop_quotient_contains_zero:topZeroSpan (D.C.x 5)≤D.UquotSpan:=by
  classical
  apply Submodule.span_le.mpr
  rintro z ⟨i,rfl⟩
  fin_cases i
  · have hm:topTwoRows ((D.C.extend D.R).U (Sum.inl 9))∈D.UquotSpan:=Submodule.subset_span ⟨⟨Sum.inl 9,by
        exact (oldKnownSet_inl_iff _ _ _).mpr (by decide)⟩,rfl⟩
    change topTwoRows (D.C.U 9)∈D.UquotSpan at hm
    rw [D.proj_U9] at hm
    exact hm
  · have hm:topTwoRows ((D.C.extend D.R).U (Sum.inl 10))∈D.UquotSpan:=Submodule.subset_span ⟨⟨Sum.inl 10,by
        exact (oldKnownSet_inl_iff _ _ _).mpr (by decide)⟩,rfl⟩
    change topTwoRows (D.C.U 10)∈D.UquotSpan at hm
    rw [D.proj_U10] at hm
    exact hm

theorem commonTop_zero_rank (h:∀i∈D.plusActiveW,maskEval (TFwd (D.C.x 5)) (D.R.U i)=0):
    Module.finrank K D.UquotSpan=2:=by
  classical
  have he:D.UquotSpan=topZeroSpan (D.C.x 5):=by
    apply le_antisymm _ D.commonTop_quotient_contains_zero
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    rcases i with ⟨i,hi⟩
    rcases i with i|i
    · exact D.U_old_proj_Z i ((oldKnownSet_inl_iff _ _ _).mp hi)
    · exact topProjection_zero_mem _ _ (D.residual_U_constraints i).1 (D.residual_U_constraints i).2 (h i ((oldKnownSet_inr_iff _ _ _).mp hi))
  rw [he,topZeroSpan_rank]

theorem commonTop_ratio_rank (p:Fin 2→K) (h:∀i∈D.plusActiveW,maskEval (TFwd (D.C.x 5)) (D.R.U i)∈K∙p)
    (hn:∃i∈D.plusActiveW,maskEval (TFwd (D.C.x 5)) (D.R.U i)≠0):Module.finrank K D.UquotSpan=3:=by
  classical
  have hle:D.UquotSpan≤topRatioSpan (D.C.x 5) p:=by
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    rcases i with ⟨i,hi⟩
    rcases i with i|i
    · exact topZeroSpan_le_ratio _ _ (D.U_old_proj_Z i ((oldKnownSet_inl_iff _ _ _).mp hi))
    · exact topProjection_ratio_mem _ _ (D.residual_U_constraints i).1 (D.residual_U_constraints i).2 _ (h i ((oldKnownSet_inr_iff _ _ _).mp hi))
  have hr:=(Submodule.finrank_mono hle).trans (topRatioSpan_rank_le (D.C.x 5) p)
  obtain ⟨i,hi,hnz⟩:=hn
  have hm:topTwoRows (D.R.U i)∈D.UquotSpan:=Submodule.subset_span ⟨⟨Sum.inr i,(oldKnownSet_inr_iff _ _ _).mpr hi⟩,rfl⟩
  have hz:projectedTopMask (D.C.x 5) (topTwoRows (D.R.U i))≠0:=by rwa [projectedTopMask_eq]
  have hl:=quotient_top_nonzero_adds_dimension (D.C.x 5) D.UquotSpan D.commonTop_quotient_contains_zero _ hm hz
  omega

theorem commonTop_survivor_budget (Z:Finset TriangleSlots)
    (hli:LinearIndependent K (fun i:{i // i∈Z}=>topTwoRows ((D.C.extend D.R).U i))):
    Module.finrank K (labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) rowPlane1).mkQ ((D.C.extend D.R).V i))
      (D.commonTopSupport\Z))+6≤(D.commonTopSupport\Z).card:=by
  have hπ:∀M∈pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K),topTwoRows M=0:=by
    intro M hM
    apply LinearMap.mem_ker.mp
    rwa [topTwoRows_ker]
  have hh:=point_projected_native_budget_general D.exact D.commonTopSupport Z (![0,0,1]:Vec3 K) e2_ne_vec rowPlane1
    D.commonTop_native_supported topTwoRows hπ hli
  rw [rowPlane1_rank] at hh
  exact hh

theorem commonTop_native_min:
    Module.finrank K D.UquotSpan+6≤D.commonTopSupport.card:=by
  classical
  obtain ⟨Z,hZ,hli,hspan⟩:=M3NoConic.literal_basis_subset (K:=K) (fun i=>topTwoRows ((D.C.extend D.R).U i)) D.commonTopSupport
  have hcard:=finrank_span_eq_card hli
  change Module.finrank K (labelSpan (K:=K) (fun i=>topTwoRows ((D.C.extend D.R).U i)) Z)=Fintype.card {i // i∈Z} at hcard
  rw [hspan,Fintype.card_coe] at hcard
  have hcard':Module.finrank K D.UquotSpan=Z.card:=hcard
  have hh:=D.commonTop_survivor_budget Z hli
  rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hZ] at hh
  omega

theorem commonTop_ratio_size (p:Fin 2→K) (h:∀i∈D.plusActiveW,maskEval (TFwd (D.C.x 5)) (D.R.U i)∈K∙p)
    (hn:∃i∈D.plusActiveW,maskEval (TFwd (D.C.x 5)) (D.R.U i)≠0):
    D.commonTopSupport.card=9∨D.commonTopSupport.card=10:=by
  classical
  have hcap:=D.U_ratio_proj_cap D.plusActiveW p h
  have hc:=D.commonTop_card
  have hmin:=D.commonTop_native_min
  rw [D.commonTop_ratio_rank p h hn] at hmin
  omega

end ExactTriangleChart
#print axioms ExactTriangleChart.commonTop_zero_rank
#print axioms ExactTriangleChart.commonTop_ratio_rank
#print axioms ExactTriangleChart.commonTop_native_min
#print axioms ExactTriangleChart.commonTop_ratio_size
end M3TwoTriangle
