import TwoTriangleRawAssembly

/-! Full exact physical chart interface of the [14,11,7] residual:
one literal tape, exact 11+10 reindexing/scaling, the six prescribed
actual old supports, and exhaustiveness of all three atom families.
The arbitrary owned solo matrices are retained without assumptions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

structure ExactTriangleChart (K:Type*) [Field K] where
  C:RawChart K
  R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 10)
  exact:(C.extend R).BrentExact
  A_support:∀j:Fin 2,activeSlice (C.extend R).rotate (normalA j)=stationSet (Aidx j)
  B_support:∀j:Fin 2,activeSlice (C.extend R).rotate.rotate (normalB j)=stationSet (Bidx j)
  C_support:∀j:Fin 2,activeSlice (C.extend R) (normalC j)=stationSet (Cidx j)
  coverA:∀G:Finset TriangleSlots,CAtom (C.extend R).rotate G→∃j:Fin 2,G=stationSet (Aidx j)
  coverB:∀G:Finset TriangleSlots,CAtom (C.extend R).rotate.rotate G→∃j:Fin 2,G=stationSet (Bidx j)
  coverC:∀G:Finset TriangleSlots,CAtom (C.extend R) G→∃j:Fin 2,G=stationSet (Cidx j)

namespace TriangleNormal
variable {F:StationFamilies I ns222} (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)

include N L in
set_option maxHeartbeats 800000 in
theorem exact_chart (hI:Fintype.card I≤21):Nonempty (ExactTriangleChart K):=by
  classical
  have hI21:Fintype.card I=21:=by have hh:=N.exact.length_ge_twenty_one;omega
  let S:=N.scaledTape L hI21
  let C:=fillOwned S (N.rawChart L)
  let R:=fillResidual S
  have hCS:C.extend R=S:=fill_tape_eq S (N.rawChart L)
    (N.scaledTape_U_known L hI21) (N.scaledTape_V_known L hI21) (N.scaledTape_W_known L hI21)
  refine ⟨⟨C,R,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;>rw [hCS]
  · exact N.scaledTape_exact L hI21
  · exact N.scaled_support_A L hI21
  · exact N.scaled_support_B L hI21
  · exact N.scaled_support_C L hI21
  · exact N.scaled_cover_A L hI21
  · exact N.scaled_cover_B L hI21
  · exact N.scaled_cover_C L hI21

end TriangleNormal

theorem physical_two_triangle_chart {T:TTape} (N:PhysicalNumbering T ns222)
    (h:T.IsMinimal) (hI:Fintype.card I≤21) (hg:N.family.graph=graphTwoTriangle):
    Nonempty (ExactTriangleChart K):=by
  let A:=triangleAxesOfNumbering N h
  obtain ⟨D⟩:=A.exists_normal hg
  exact D.exact_chart (TwoTriangleLabeling.ofGraph N.family hg) hI

#print axioms TriangleNormal.exact_chart
#print axioms physical_two_triangle_chart
end M3TwoTriangle
