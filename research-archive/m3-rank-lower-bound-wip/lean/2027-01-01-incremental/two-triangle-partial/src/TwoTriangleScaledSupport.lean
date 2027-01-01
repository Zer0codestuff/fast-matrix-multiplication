import TwoTriangleScaledTape

/-! The six literal support equalities and exhaustive actual-atom
covers transported from one physical frame to the same scaled tape.
No station maximality assumption is introduced. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
namespace TriangleNormal
variable {F:StationFamilies I ns222} (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)

theorem scaled_support_A (hI21:Fintype.card I=21) (j:Fin 2):
    activeSlice (N.scaledTape L hI21).rotate (normalA j)=stationSet (Aidx j):=by
  change activeSlice (scaleTape (N.T.rotate.reindex (L.indexEquiv hI21)) (N.sV L) (N.sW L) (N.sU L)) (normalA j)=_
  exact scale_reindex_support_transfer N.T.rotate (L.indexEquiv hI21) (N.sV L) (N.sW L) (N.sU L) (N.sU_ne L)
    _ _ (N.A_support j) _ (L.A_index_mem hI21 j)

theorem scaled_support_B (hI21:Fintype.card I=21) (j:Fin 2):
    activeSlice (N.scaledTape L hI21).rotate.rotate (normalB j)=stationSet (Bidx j):=by
  change activeSlice (scaleTape (N.T.rotate.rotate.reindex (L.indexEquiv hI21)) (N.sW L) (N.sU L) (N.sV L)) (normalB j)=_
  exact scale_reindex_support_transfer N.T.rotate.rotate (L.indexEquiv hI21) (N.sW L) (N.sU L) (N.sV L) (N.sV_ne L)
    _ _ (N.B_support j) _ (L.B_index_mem hI21 j)

theorem scaled_support_C (hI21:Fintype.card I=21) (j:Fin 2):
    activeSlice (N.scaledTape L hI21) (normalC j)=stationSet (Cidx j):=by
  exact scale_reindex_support_transfer N.T (L.indexEquiv hI21) (N.sU L) (N.sV L) (N.sW L) (N.sW_ne L)
    _ _ (N.C_support j) _ (L.C_index_mem hI21 j)

end TriangleNormal
#print axioms TriangleNormal.scaled_support_A
#print axioms TriangleNormal.scaled_support_B
#print axioms TriangleNormal.scaled_support_C
end M3TwoTriangle
