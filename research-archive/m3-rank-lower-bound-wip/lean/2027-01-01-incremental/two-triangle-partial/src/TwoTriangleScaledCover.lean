import TwoTriangleScaledSupport

/-! The six literal support equalities and exhaustive actual-atom
covers transported from one physical frame to the same scaled tape.
No station maximality assumption is introduced. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
namespace TriangleNormal
variable {F:StationFamilies I ns222} (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)

theorem scaled_cover_A (hI21:Fintype.card I=21) (G:Finset TriangleSlots)
    (hG:CAtom (N.scaledTape L hI21).rotate G):∃j:Fin 2,G=stationSet (Aidx j):=by
  change CAtom (scaleTape (N.T.rotate.reindex (L.indexEquiv hI21)) (N.sV L) (N.sW L) (N.sU L)) G at hG
  have old:=scaled_reindex_atom_old N.T.rotate (L.indexEquiv hI21) (N.sV L) (N.sW L) (N.sU L) (N.sU_ne L) G hG
  obtain ⟨j,hj⟩:=N.coverA _ old
  refine ⟨j,Finset.map_injective (L.indexEquiv hI21).toEmbedding ?_⟩
  rw [L.stationSet_map_eq hI21 _ _ (L.A_index_mem hI21 j)]
  exact hj.symm

theorem scaled_cover_B (hI21:Fintype.card I=21) (G:Finset TriangleSlots)
    (hG:CAtom (N.scaledTape L hI21).rotate.rotate G):∃j:Fin 2,G=stationSet (Bidx j):=by
  change CAtom (scaleTape (N.T.rotate.rotate.reindex (L.indexEquiv hI21)) (N.sW L) (N.sU L) (N.sV L)) G at hG
  have old:=scaled_reindex_atom_old N.T.rotate.rotate (L.indexEquiv hI21) (N.sW L) (N.sU L) (N.sV L) (N.sV_ne L) G hG
  obtain ⟨j,hj⟩:=N.coverB _ old
  refine ⟨j,Finset.map_injective (L.indexEquiv hI21).toEmbedding ?_⟩
  rw [L.stationSet_map_eq hI21 _ _ (L.B_index_mem hI21 j)]
  exact hj.symm

theorem scaled_cover_C (hI21:Fintype.card I=21) (G:Finset TriangleSlots)
    (hG:CAtom (N.scaledTape L hI21) G):∃j:Fin 2,G=stationSet (Cidx j):=by
  have old:=scaled_reindex_atom_old N.T (L.indexEquiv hI21) (N.sU L) (N.sV L) (N.sW L) (N.sW_ne L) G hG
  obtain ⟨j,hj⟩:=N.coverC _ old
  refine ⟨j,Finset.map_injective (L.indexEquiv hI21).toEmbedding ?_⟩
  rw [L.stationSet_map_eq hI21 _ _ (L.C_index_mem hI21 j)]
  exact hj.symm

end TriangleNormal
#print axioms TriangleNormal.scaled_cover_A
#print axioms TriangleNormal.scaled_cover_B
#print axioms TriangleNormal.scaled_cover_C
end M3TwoTriangle
