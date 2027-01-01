import TriangleSupportSets
import CommonTopQuotientChart
import LiteralFiveCapacity
import CriticalMaskSets

/-! Native zero/ratio mask caps with their exact old-label occupancy.
Only fullpoint5/fullpoint6 for U and ordinary span5 for W are used.
No arbitrary six-dimensional cap is needed. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem proj_U8:topTwoRows (D.C.U 8)=0:=by
  classical
  funext j;fin_cases j <;>simp [topTwoRows,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]
theorem proj_U9:topTwoRows (D.C.U 9)=topProjZ₀:=by
  classical
  funext j;fin_cases j <;>simp [topTwoRows,topProjZ₀,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2]
theorem proj_U10:topTwoRows (D.C.U 10)=topProjZ₁ (D.C.x 5):=by
  classical
  funext j;fin_cases j <;>simp [topTwoRows,topProjZ₁,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0]

theorem U_old_proj_Z (i:Fin 11) (hi:i∈({8,9,10}:Finset (Fin 11))):topTwoRows (D.C.U i)∈topZeroSpan (D.C.x 5):=by
  classical
  fin_cases i <;>try exact False.elim (by simpa using hi)
  · change topTwoRows (D.C.U 8)∈topZeroSpan (D.C.x 5)
    rw [D.proj_U8];exact Submodule.zero_mem _
  · change topTwoRows (D.C.U 9)∈topZeroSpan (D.C.x 5)
    rw [D.proj_U9];exact Submodule.subset_span ⟨0,rfl⟩
  · change topTwoRows (D.C.U 10)∈topZeroSpan (D.C.x 5)
    rw [D.proj_U10];exact Submodule.subset_span ⟨1,rfl⟩

theorem U_zero_proj_cap (J:Finset (Fin 10)) (hJ:∀i∈J,maskEval (TFwd (D.C.x 5)) (D.R.U i)=0):J.card≤5:=by
  classical
  let G:=oldKnownSet {8,9,10} J
  have hle:labelSpan (K:=K) (fun i=>topTwoRows ((D.C.extend D.R).U i)) G≤topZeroSpan (D.C.x 5):=by
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    rcases i with ⟨i,hi⟩
    rcases i with i|i
    · exact D.U_old_proj_Z i ((oldKnownSet_inl_iff _ _ i).mp hi)
    · exact topProjection_zero_mem _ _ (D.residual_U_constraints i).1 (D.residual_U_constraints i).2 (hJ i ((oldKnownSet_inr_iff _ _ i).mp hi))
  have hr:=Submodule.finrank_mono hle
  rw [topZeroSpan_rank] at hr
  have hcap:=topTwoRows_small_cap D.exact (by decide) G hr
  have hcard:G.card=3+J.card:=by
    rw [show G=oldKnownSet {8,9,10} J from rfl,oldKnownSet,Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective]
      norm_num
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
      contradiction
  omega

theorem U_ratio_proj_cap (J:Finset (Fin 10)) (p:Fin 2→K) (hJ:∀i∈J,maskEval (TFwd (D.C.x 5)) (D.R.U i)∈K∙p):J.card≤7:=by
  classical
  let G:=oldKnownSet {8,9,10} J
  have hle:labelSpan (K:=K) (fun i=>topTwoRows ((D.C.extend D.R).U i)) G≤topRatioSpan (D.C.x 5) p:=by
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    rcases i with ⟨i,hi⟩
    rcases i with i|i
    · exact topZeroSpan_le_ratio _ _ (D.U_old_proj_Z i ((oldKnownSet_inl_iff _ _ i).mp hi))
    · exact topProjection_ratio_mem _ _ (D.residual_U_constraints i).1 (D.residual_U_constraints i).2 p (hJ i ((oldKnownSet_inr_iff _ _ i).mp hi))
  have hr:=(Submodule.finrank_mono hle).trans (topRatioSpan_rank_le (D.C.x 5) p)
  have hcap:=topTwoRows_ratio_cap D.exact (by decide) G hr
  have hcard:G.card=3+J.card:=by
    rw [show G=oldKnownSet {8,9,10} J from rfl,oldKnownSet,Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective]
      norm_num
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
      contradiction
  omega

theorem U_zero_count:D.fwdZeroU.card≤5:=by
  classical
  apply D.U_zero_proj_cap
  intro i hi
  exact (Finset.mem_filter.mp hi).2

end ExactTriangleChart

def WzeroEmbed:(Fin 5→K)→ₗ[K]Mat3 K where
  toFun z:=!![-z 1,z 0,0;z 1,0,z 2;z 3,z 4,0]
  map_add' x y:=by ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.add_apply,Pi.add_apply] <;>ring
  map_smul' c x:=by ext i j;fin_cases i <;>fin_cases j <;>simp [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;>ring

def WzeroSpace:Submodule K (Mat3 K):=WzeroEmbed.range

theorem WzeroSpace_rank:Module.finrank K (WzeroSpace (K:=K))≤5:=by
  classical
  have he:=LinearMap.finrank_range_le (WzeroEmbed (K:=K))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  change Module.finrank K ↥(WzeroEmbed (K:=K)).range≤5
  exact he

theorem WzeroSpace_mem (M:Mat3 K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0) (h2:M 0 2=0) (h3:M 2 2=0):M∈WzeroSpace:=by
  classical
  refine ⟨![M 0 1,M 1 0,M 1 2,M 2 0,M 2 1],?_⟩
  ext i j;fin_cases i <;>fin_cases j <;>simp [WzeroEmbed,h0,h1,h2,h3]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem Wzero_known (i:Fin 11) (hi:i∈({3,5,6,7}:Finset (Fin 11))):D.C.W i∈WzeroSpace:=by
  classical
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;>apply WzeroSpace_mem <;>
    simp [M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]

theorem Wzero_residual (i:Fin 10) (hi:i∈D.plusZeroW):D.R.W i∈WzeroSpace:=by
  classical
  have he:maskEval TPlus (D.R.W i)=0:=(Finset.mem_filter.mp hi).2
  apply WzeroSpace_mem _ (D.residual_W_constraints i).1 (D.residual_W_constraints i).2
  · simpa [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord] using congrFun he (0:Fin 2)
  · simpa [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord] using congrFun he (1:Fin 2)

theorem W_zero_count:D.plusZeroW.card≤5:=by
  classical
  let G:=oldKnownSet {3,5,6,7} D.plusZeroW
  have hle:labelSpan (K:=K) (D.C.extend D.R).W G≤WzeroSpace:=by
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    rcases i with ⟨i,hi⟩
    rcases i with i|i
    · exact D.Wzero_known i ((oldKnownSet_inl_iff _ _ i).mp hi)
    · exact D.Wzero_residual i ((oldKnownSet_inr_iff _ _ i).mp hi)
  have hcap:=M3Native.literalFiveCapacity_W D.exact (by decide) (by decide) (by decide) (by decide) G ((Submodule.finrank_mono hle).trans WzeroSpace_rank)
  have hcard:G.card=4+D.plusZeroW.card:=by
    rw [show G=oldKnownSet {3,5,6,7} D.plusZeroW from rfl,oldKnownSet,Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective]
      norm_num
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
      contradiction
  omega

end ExactTriangleChart
#print axioms ExactTriangleChart.U_zero_count
#print axioms ExactTriangleChart.U_ratio_proj_cap
#print axioms ExactTriangleChart.W_zero_count
end M3TwoTriangle
