import CommonStarFiveDelete
import CommonStarThirdStation
import ProductRankClassification

/-! Common-star rank2 forces exactly three zero top labels and an
honestly mixed star direction. Pure central is excluded by fullpoint6
capacity. Pure first or too few exterior labels contradict the native
third-station rank-nine atom obstruction. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def starOut (l:Vec2 K):Finset (Fin 10):=by
  classical
  exact Finset.univ.filter fun i=>maskEval M3Foundation.TwoTriangle.plusStar (D.R.W i)∉K∙l

theorem starOut_subset_zero (l:Vec2 K)
    (h:∀i:Fin 10,maskEval (M3Foundation.TwoTriangle.forward (D.C.x 5)) (D.R.U i)≠0→
      maskEval M3Foundation.TwoTriangle.plusStar (D.R.W i)∈K∙l):
    D.starOut l⊆D.fwdZeroU:=by
  classical
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_contra hn
  exact (Finset.mem_filter.mp hi).2 (h i hn)

theorem starOut_card_le_three (h2:Module.finrank K D.codeVf=2) (l:Vec2 K)
    (h:∀i:Fin 10,maskEval (M3Foundation.TwoTriangle.forward (D.C.x 5)) (D.R.U i)≠0→
      maskEval M3Foundation.TwoTriangle.plusStar (D.R.W i)∈K∙l): (D.starOut l).card≤3:=
  (Finset.card_le_card (D.starOut_subset_zero l h)).trans (D.commonStar_zero_count_le_three h2)

end ExactTriangleChart

def centralStarProj:(Fin 3→K)→ₗ[K](Fin 6→K) where
  toFun z:=![-z 0,z 1,0,z 0,0,z 2]
  map_add' a b:=by funext j;fin_cases j <;>simp [Pi.add_apply,add_comm]
  map_smul' t a:=by funext j;fin_cases j <;>simp [Pi.smul_apply,smul_eq_mul] <;>ring

theorem centralStarProj_mem (M:Mat3 K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0) (h2:M 0 2=0):
    topTwoRows M∈(centralStarProj (K:=K)).range:=by
  classical
  refine ⟨![M 1 0,M 0 1,M 1 2],?_⟩
  funext j;fin_cases j <;>simp [centralStarProj,topTwoRows,h0,h1,h2]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem centralStar_count (l:Vec2 K) (hl:l 0=0):
    4≤(D.starOut l).card:=by
  classical
  let J:Finset (Fin 10):=Finset.univ\D.starOut l
  let G:=oldKnownSet {3,5,6,7} J
  have hspan:labelSpan (K:=K) (fun i=>topTwoRows ((D.C.extend D.R).W i)) G≤(centralStarProj (K:=K)).range:=by
    apply Submodule.span_le.mpr
    rintro z ⟨⟨i,hi⟩,rfl⟩
    rcases i with i|i
    · have he:i∈({3,5,6,7}:Finset (Fin 11)):=(oldKnownSet_inl_iff _ _ _).mp hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl <;>apply centralStarProj_mem <;>
        simp [M3Foundation.TwoTriangle.Chart.extend,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,
        dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]
    · have hj:i∈J:=(oldKnownSet_inr_iff _ _ _).mp hi
      have hm:maskEval M3Foundation.TwoTriangle.plusStar (D.R.W i)∈K∙l:=by simpa [J,starOut] using hj
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
      have hx:D.R.W i 0 2=0:=by
        have h00:=congrFun hc (0:Fin 2)
        simpa [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord,Pi.smul_apply,smul_eq_mul,hl] using h00.symm
      exact centralStarProj_mem _ (D.residual_W_constraints i).1 (D.residual_W_constraints i).2 hx
  have hd:=Submodule.finrank_mono hspan
  have he:=LinearMap.finrank_range_le (centralStarProj (K:=K))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  have hcap:=topTwoRows_ratio_cap D.exact.rotate.rotate (by decide) G (by exact hd.trans he)
  have hc:G.card=4+J.card:=by
    rw [show G=oldKnownSet {3,5,6,7} J from rfl,oldKnownSet,Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective]
      norm_num
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
      contradiction
  have hj:J.card+(D.starOut l).card=10:=by
    simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (D.starOut l))
  omega

end ExactTriangleChart
#print axioms ExactTriangleChart.starOut_subset_zero
#print axioms ExactTriangleChart.starOut_card_le_three
#print axioms ExactTriangleChart.centralStar_count
end M3TwoTriangle
