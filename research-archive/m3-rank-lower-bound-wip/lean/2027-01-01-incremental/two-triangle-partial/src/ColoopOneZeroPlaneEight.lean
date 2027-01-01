import ColoopOneZeroPlane

/-! The exact arbitrary physical saturated plane associated with a
onezero coloop. The normal is e0*, not either old C station row.
The old B0 triple is inside, B1 outside, and the two old C triples
have precisely the prescribed lone outsider. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace VColoopData
namespace OneZeroShape
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} (E:P.OneZeroShape)
def eightSet (_E:P.OneZeroShape):Finset TriangleSlots:=oldKnownSet {1,4,5,6,7,9,10} {i}

theorem eightSet_card:E.eightSet.card=8:=by rw [eightSet,oldKnownSet_card_eq];norm_num

theorem eightSet_row_zero (hx1:D.C.x 1=0) (j:TriangleSlots) (hj:j∈E.eightSet):((D.C.extend D.R).W j).row 0=0:=by
  classical
  rcases j with j|j
  · have hk:j∈({1,4,5,6,7,9,10}:Finset (Fin 11)):=(oldKnownSet_inl_iff _ _ _).mp hj
    by_cases h4:j∈({6,9,10}:Finset (Fin 11))
    · exact E.outsideFour_row_zero _ ((oldKnownSet_inl_iff _ _ _).mpr h4)
    · have hsmall:j∈({1,4,5,7}:Finset (Fin 11)):=
        ((by decide : ({1,4,5,6,7,9,10}:Finset (Fin 11)) \ {6,9,10}⊆{1,4,5,7}) (Finset.mem_sdiff.mpr ⟨hk,h4⟩))
      simp only [Finset.mem_insert,Finset.mem_singleton] at hsmall
      rcases hsmall with rfl|rfl|rfl|rfl
      all_goals funext q;fin_cases q <;>simp [Matrix.row,M3Foundation.TwoTriangle.Chart.extend,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e1,
        M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply,hx1]
  · exact E.outsideFour_row_zero _ ((oldKnownSet_inr_iff _ _ _).mpr ((oldKnownSet_inr_iff _ _ _).mp hj))

theorem eightSet_colPlane (hx1:D.C.x 1=0) (j:TriangleSlots) (hj:j∈E.eightSet):
    (D.C.extend D.R).W j∈columnBank (Q:=Fin 3) rowPlane0:=by
  intro q;apply (rowPlane0_mem _).mpr
  exact congrFun (E.eightSet_row_zero hx1 j hj) q

theorem eightSet_outside_row_ne (hx1:D.C.x 1=0) (j:TriangleSlots) (hj:j∉E.eightSet):
    ((D.C.extend D.R).W j).row 0≠0:=by
  classical
  intro hz
  let G:=insert j E.eightSet
  have hcard:G.card=9:=by rw [show G=insert j E.eightSet from rfl,Finset.card_insert_of_notMem hj,E.eightSet_card] <;>decide
  have hmem:∀k∈G,(D.C.extend D.R).rotate.rotate.U k∈columnBank (Q:=Fin 3) rowPlane0:=by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · intro q;apply (rowPlane0_mem _).mpr;exact congrFun hz q
    · exact E.eightSet_colPlane hx1 _ hk
  have hb:=exact_plane_capacity8 D.exact.rotate.rotate (by decide) rowPlane0 rowPlane0_rank G hmem
  omega

theorem eightSet_full_B0:stationSet (Bidx 0)⊆E.eightSet:=by
  classical
  intro j hj;rcases j with j|j
  · apply (oldKnownSet_inl_iff _ _ _).mpr
    fin_cases j <;>simp [stationSet,Bidx,Fin.exists_fin_succ] at hj ⊢ <;>decide
  · exact False.elim (stationSet_inr _ _ hj)

theorem eightSet_disjoint_B1:Disjoint (stationSet (Bidx 1)) E.eightSet:=by
  classical
  apply Finset.disjoint_left.mpr
  intro j hj hk
  rcases j with j|j
  · have he:= (oldKnownSet_inl_iff _ _ _).mp hk
    fin_cases j <;>simp [stationSet,Bidx,Fin.exists_fin_succ] at hj he <;>decide
  · exact stationSet_inr _ _ hj

theorem eightSet_C0_outside:stationSet (Cidx 0)\E.eightSet={Sum.inl 2}:=by
  classical
  ext j;rcases j with j|j
  · fin_cases j <;>simp [eightSet,stationSet,Cidx,oldKnownSet_inl_iff,Fin.exists_fin_succ] <;>decide
  · simp [stationSet,Cidx]

theorem eightSet_C1_outside:stationSet (Cidx 1)\E.eightSet={Sum.inl 0}:=by
  classical
  ext j;rcases j with j|j
  · fin_cases j <;>simp [eightSet,stationSet,Cidx,oldKnownSet_inl_iff,Fin.exists_fin_succ] <;>decide
  · simp [stationSet,Cidx]

end OneZeroShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.eightSet_outside_row_ne
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.eightSet_full_B0
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.eightSet_disjoint_B1
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.eightSet_C0_outside
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.eightSet_C1_outside
end M3TwoTriangle
