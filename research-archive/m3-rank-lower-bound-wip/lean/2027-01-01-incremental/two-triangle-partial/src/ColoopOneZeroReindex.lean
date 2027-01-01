import ColoopOneZeroPlaneEight

/-! Literal reindexing of the C chart to the canonical Fin21
arbitrary-plane splitter used in D and E. Every old station and
the exact eight-label plane are transported without relabel
ambiguity. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def triFinEquiv:TriangleSlots≃Fin 21:=finSumFinEquiv

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)
def finTape:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21):=(D.C.extend D.R).reindex triFinEquiv.symm

theorem finTape_exact:D.finTape.BrentExact:=D.exact.reindex _

theorem fin_support_A (j:Fin 2):
    activeSlice D.finTape.rotate (normalA j)=(stationSet (Aidx j)).map triFinEquiv.toEmbedding:=by
  apply Finset.map_injective triFinEquiv.symm.toEmbedding
  change (activeSlice ((D.C.extend D.R).rotate.reindex triFinEquiv.symm) (normalA j)).map triFinEquiv.symm.toEmbedding=_
  rw [activeSlice_reindex_map,D.A_support,Finset.map_map]
  simp

theorem fin_support_B (j:Fin 2):
    activeSlice D.finTape.rotate.rotate (normalB j)=(stationSet (Bidx j)).map triFinEquiv.toEmbedding:=by
  apply Finset.map_injective triFinEquiv.symm.toEmbedding
  change (activeSlice ((D.C.extend D.R).rotate.rotate.reindex triFinEquiv.symm) (normalB j)).map triFinEquiv.symm.toEmbedding=_
  rw [activeSlice_reindex_map,D.B_support,Finset.map_map]
  simp

theorem fin_support_C (j:Fin 2):
    activeSlice D.finTape (normalC j)=(stationSet (Cidx j)).map triFinEquiv.toEmbedding:=by
  apply Finset.map_injective triFinEquiv.symm.toEmbedding
  change (activeSlice ((D.C.extend D.R).reindex triFinEquiv.symm) (normalC j)).map triFinEquiv.symm.toEmbedding=_
  rw [activeSlice_reindex_map,D.C_support,Finset.map_map]
  simp

theorem fin_C_cover (a r:Vec3 K) (ha:a≠0) (hr:r≠0) (h3:(activeSlice D.finTape (dyad a r)).card=3):
    ∃j:Fin 2,activeSlice D.finTape (dyad a r)=activeSlice D.finTape (normalC j):=by
  have hc:(activeSlice (D.C.extend D.R) (dyad a r)).card=3:=by
    rw [←activeSlice_reindex_map (D.C.extend D.R) triFinEquiv.symm,Finset.card_map]
    exact h3
  obtain ⟨j,hj⟩:=D.coverC _ ⟨hc,a,r,ha,hr,rfl⟩
  refine ⟨j,?_⟩
  apply Finset.map_injective triFinEquiv.symm.toEmbedding
  change (activeSlice ((D.C.extend D.R).reindex triFinEquiv.symm) (dyad a r)).map triFinEquiv.symm.toEmbedding=(activeSlice ((D.C.extend D.R).reindex triFinEquiv.symm) (normalC j)).map triFinEquiv.symm.toEmbedding
  rw [activeSlice_reindex_map,activeSlice_reindex_map,hj,D.C_support]

theorem fin_A_cover (a r:Vec3 K) (ha:a≠0) (hr:r≠0) (h3:(activeSlice D.finTape.rotate (dyad a r)).card=3):
    ∃j:Fin 2,activeSlice D.finTape.rotate (dyad a r)=activeSlice D.finTape.rotate (normalA j):=by
  have hc:(activeSlice (D.C.extend D.R).rotate (dyad a r)).card=3:=by
    rw [←activeSlice_reindex_map (D.C.extend D.R).rotate triFinEquiv.symm,Finset.card_map]
    exact h3
  obtain ⟨j,hj⟩:=D.coverA _ ⟨hc,a,r,ha,hr,rfl⟩
  refine ⟨j,?_⟩
  apply Finset.map_injective triFinEquiv.symm.toEmbedding
  change (activeSlice ((D.C.extend D.R).rotate.reindex triFinEquiv.symm) (dyad a r)).map triFinEquiv.symm.toEmbedding=(activeSlice ((D.C.extend D.R).rotate.reindex triFinEquiv.symm) (normalA j)).map triFinEquiv.symm.toEmbedding
  rw [activeSlice_reindex_map,activeSlice_reindex_map,hj,D.A_support]

namespace VColoopData
namespace OneZeroShape
variable {D} {i:Fin 10} {P:D.VColoopData i} (E:P.OneZeroShape)
def finEight:Finset (Fin 21):=E.eightSet.map triFinEquiv.toEmbedding
def finNormal (_E:P.OneZeroShape):Vec3 K:=![1,0,0]

theorem finEight_card:E.finEight.card=8:=by rw [finEight,Finset.card_map,E.eightSet_card]
theorem finNormal_ne:E.finNormal≠0:=by
  intro hz;have he:=congrFun hz (0:Fin 3);simpa [finNormal] using he

theorem finEight_wrow (hx1:D.C.x 1=0) (k:Fin 21) (hk:k∈E.finEight):
    wRow D.finTape E.finNormal k=0:=by
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hk
  have h:=E.eightSet_row_zero hx1 j hj
  funext q;have he:=congrFun h q
  simpa [wRow,finTape,finNormal,MatrixTape.reindex,Matrix.vecMul,dotProduct,Matrix.row,Fin.sum_univ_succ] using he

theorem finEight_exterior (hx1:D.C.x 1=0) (k:Fin 21) (hk:k∈Finset.univ\E.finEight):
    wRow D.finTape E.finNormal k≠0:=by
  obtain ⟨j,rfl⟩:=triFinEquiv.surjective k
  intro hz
  have hn:j∉E.eightSet:=fun h=>(Finset.mem_sdiff.mp hk).2 (Finset.mem_map.mpr ⟨j,h,rfl⟩)
  apply E.eightSet_outside_row_ne hx1 j hn
  funext q;have he:=congrFun hz q
  simpa [wRow,finTape,finNormal,MatrixTape.reindex,Matrix.vecMul,dotProduct,Matrix.row,Fin.sum_univ_succ] using he

theorem finEight_no_oldC_atom (hx1:D.C.x 1=0) (a:Vec3 K) (ha:a≠0)
    (h3:(activeSlice D.finTape (dyad a E.finNormal)).card=3):False:=by
  obtain ⟨j,hj⟩:=D.fin_C_cover a E.finNormal ha E.finNormal_ne h3
  have hi:∃k:Fin 21,k∈E.finEight∧k∈activeSlice D.finTape (normalC j):=by
    rw [D.fin_support_C]
    fin_cases j
    · exact ⟨triFinEquiv (Sum.inl 1),Finset.mem_map.mpr ⟨_,(oldKnownSet_inl_iff _ _ _).mpr (by decide),rfl⟩,
        Finset.mem_map.mpr ⟨_,by decide,rfl⟩⟩
    · exact ⟨triFinEquiv (Sum.inl 4),Finset.mem_map.mpr ⟨_,(oldKnownSet_inl_iff _ _ _).mpr (by decide),rfl⟩,
        Finset.mem_map.mpr ⟨_,by decide,rfl⟩⟩
  obtain ⟨k,hk,hk'⟩:=hi
  rw [←hj] at hk'
  have hn:D.finTape.gamma (dyad a E.finNormal) k≠0:=by
    classical
    simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hk'
  exact hn (by rw [show dyad a E.finNormal=Matrix.vecMulVec a E.finNormal from rfl,gamma_outer_wRow,E.finEight_wrow hx1 k hk,zero_dotProduct])

end OneZeroShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.finTape_exact
#print axioms ExactTriangleChart.fin_support_A
#print axioms ExactTriangleChart.fin_support_B
#print axioms ExactTriangleChart.fin_support_C
#print axioms ExactTriangleChart.fin_C_cover
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.finEight_wrow
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.finEight_exterior
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.finEight_no_oldC_atom
end M3TwoTriangle
