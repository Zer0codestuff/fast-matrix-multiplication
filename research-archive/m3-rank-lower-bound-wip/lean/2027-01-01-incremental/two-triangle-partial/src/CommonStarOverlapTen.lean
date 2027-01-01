import CommonStarOverlapSlot

/-! If the one mixed overlap were old slot10, the four pure U
factors, C1's three U factors and U7 would be eight literal
matrices in the plane annihilated by old A1. Native saturated
plane propagation then forces A0's U2 into that plane,
contrary to its fixed nonzero second physical row. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def rowOne : Mat3 K→ₗ[K]Vec3 K where
  toFun M:=M.row 1
  map_add' A B:=rfl
  map_smul' c A:=rfl

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem overlapTen_pure_row_zero (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (hm:D.thirdMixed l={Sum.inl (10:Fin 11)}):
    ∀i∈D.thirdPure l,((D.C.extend D.R).U i).row 1=0:=by
  classical
  obtain ⟨_,he⟩:=D.thirdOverlap_one l hc hd h3
  have hle:pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K)⊔labelSpan (K:=K) (D.C.extend D.R).U (D.thirdMixed l)≤
      (rowOne (K:=K)).ker:=by
    apply sup_le
    · intro M hM
      apply LinearMap.mem_ker.mpr
      funext q
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hM q)
      have hh:=congrFun hc (1:Fin 3)
      change M 1 q=0
      simpa [Matrix.row,Pi.smul_apply,smul_eq_mul] using hh.symm
    · rw [hm]
      apply Submodule.span_le.mpr
      rintro M ⟨i,rfl⟩
      have hi:i.val=Sum.inl (10:Fin 11):=Finset.mem_singleton.mp i.property
      change ((D.C.extend D.R).U i.val)∈(rowOne (K:=K)).ker
      rw [hi]
      apply LinearMap.mem_ker.mpr
      funext q;fin_cases q <;>simp [rowOne,Matrix.row,M3Foundation.TwoTriangle.Chart.extend,
        M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,dyad,Matrix.vecMulVec_apply]
  rw [he] at hle
  intro i hi
  exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))

theorem overlapTen_impossible (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (hm:D.thirdMixed l={Sum.inl (10:Fin 11)}):False:=by
  classical
  let L:=oldKnownSet {0,4,7,10} ∅
  let G:=D.thirdPure l∪L
  have hdis:Disjoint (D.thirdPure l) L:=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rcases i with i|i
    · have h8:i=8:=by simpa using (oldKnownSet_inl_iff _ _ _).mp hi
      subst i
      exact (by decide:(8:Fin 11)∉({0,4,7,10}:Finset (Fin 11))) ((oldKnownSet_inl_iff _ _ _).mp hj)
    · exact Finset.notMem_empty i ((oldKnownSet_inr_iff _ _ _).mp hj)
  have hG8:G.card=8:=by
    rw [show G=D.thirdPure l∪L from rfl,Finset.card_union_of_disjoint hdis,D.thirdPure_card l h3]
    decide
  have hG:∀i∈G,wRow (D.C.extend D.R).rotate (triRowStd 1) i=0:=by
    intro i hi
    have he:wRow (D.C.extend D.R).rotate (triRowStd 1) i=((D.C.extend D.R).U i).row 1:=by
      funext q;simp [wRow,MatrixTape.rotate,triRowStd,Matrix.vecMul,dotProduct,Matrix.row,Fin.sum_univ_succ]
    rw [he]
    rcases Finset.mem_union.mp hi with hp|hp
    · exact D.overlapTen_pure_row_zero l hc hd h3 hm i hp
    · rcases i with i|i
      · have hk:i∈({0,4,7,10}:Finset (Fin 11)):=(oldKnownSet_inl_iff _ _ _).mp hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl|rfl|rfl <;>funext q <;>fin_cases q <;>simp [Matrix.row,M3Foundation.TwoTriangle.Chart.extend,
          M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
          M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]
      · exact False.elim (Finset.notMem_empty i ((oldKnownSet_inr_iff _ _ _).mp hp))
  have hs1:(activeSlice (D.C.extend D.R).rotate (dyad (triColStd 1) (triRowStd 1))).card=3:=by
    change (activeSlice (D.C.extend D.R).rotate (normalA 1)).card=3
    rw [D.A_support 1];decide
  have hs0:(activeSlice (D.C.extend D.R).rotate (dyad (triColStd 0) (triRowStd 0))).card=3:=by
    change (activeSlice (D.C.extend D.R).rotate (normalA 0)).card=3
    rw [D.A_support 0];decide
  have hdis':Disjoint (activeSlice (D.C.extend D.R).rotate (dyad (triColStd 1) (triRowStd 1)))
      (activeSlice (D.C.extend D.R).rotate (dyad (triColStd 0) (triRowStd 0))):=by
    change Disjoint (activeSlice (D.C.extend D.R).rotate (normalA 1)) (activeSlice (D.C.extend D.R).rotate (normalA 0))
    rw [D.A_support 1,D.A_support 0];decide
  have hinc:=exact_saturated_plane8_no_cross D.exact.rotate (by decide)
    (triColStd 1) (triColStd 0) (triRowStd 1) (triRowStd 0)
    (triCol_ne 1) (triCol_ne 0) (triRow_ne 1) (triRow_ne 0) hs1 hs0 hdis' G hG8 hG
  have hm2:Sum.inl (2:Fin 11)∈activeSlice (D.C.extend D.R).rotate (dyad (triColStd 0) (triRowStd 0)):=by
    change Sum.inl (2:Fin 11)∈activeSlice (D.C.extend D.R).rotate (normalA 0)
    rw [D.A_support 0];decide
  have hbad:=hG _ (hinc hm2)
  have hn:=congrFun hbad (0:Fin 3)
  simp [wRow,MatrixTape.rotate,triRowStd,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,M3Foundation.TwoTriangle.Chart.extend,
    M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1] at hn

end ExactTriangleChart
#print axioms ExactTriangleChart.overlapTen_pure_row_zero
#print axioms ExactTriangleChart.overlapTen_impossible
end M3TwoTriangle
