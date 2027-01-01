import RawStation627
import HeldTriple730
import AtomPairAxes
import ExactPlaneEight
/-! Raw physical station frames and interaction trees in residual 730. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

structure RawGeometry627 (R:Raw627 K) : Prop where
  AcolLI : LinearIndependent K R.A.col
  ArowLI : LinearIndependent K R.A.row
  BcolLI : LinearIndependent K R.B.col
  BrowLI : LinearIndependent K R.B.row
  CcolLI : LinearIndependent K R.C.col
  CrowLI : LinearIndependent K R.C.row
  AC : ∀ i j,dotProduct (R.A.row i) (R.C.col j)=0 ↔ Disjoint (setsA627 i) (setsC627 j)
  BA : ∀ i j,dotProduct (R.B.row i) (R.A.col j)=0 ↔ Disjoint (setsB627 i) (setsA627 j)
  CB : ∀ i j,dotProduct (R.C.row i) (R.B.col j)=0 ↔ Disjoint (setsC627 i) (setsB627 j)

theorem raw627_geometry (R:Raw627 K):RawGeometry627 R:=by
  classical
  have hmin:=exact_minimal21 R.exact (by simp)
  have hAinj:Function.Injective setsA627:=by decide
  have hBinj:Function.Injective setsB627:=by decide
  have hCinj:Function.Injective setsC627:=by decide
  have hA3:∀j,(setsA627 j).card=3:=by decide
  have hB3:∀j,(setsB627 j).card=3:=by decide
  have hC3:∀j,(setsC627 j).card=3:=by decide
  have hAc:=two_atom_columns_independent (minimal_rotate hmin) (by simp)
    (exact_point_capacity3 R.exact.rotate (by simp)) setsA627 hAinj
    R.A.col R.A.row R.A.colNZ R.A.rowNZ hA3 R.A.support
  have hAr:=two_atom_rows_independent (minimal_rotate hmin) (by simp)
    (exact_point_capacity3 R.exact.rotate.reverse.rotate (by simp)) setsA627 hAinj
    R.A.col R.A.row R.A.colNZ R.A.rowNZ hA3 R.A.support
  have hBc:=two_atom_columns_independent (minimal_rotate (minimal_rotate hmin)) (by simp)
    (exact_point_capacity3 R.exact.rotate.rotate (by simp)) setsB627 hBinj
    R.B.col R.B.row R.B.colNZ R.B.rowNZ hB3 R.B.support
  have hBr:=two_atom_rows_independent (minimal_rotate (minimal_rotate hmin)) (by simp)
    (exact_point_capacity3 R.exact.rotate.rotate.reverse.rotate (by simp)) setsB627 hBinj
    R.B.col R.B.row R.B.colNZ R.B.rowNZ hB3 R.B.support
  obtain ⟨hCc,hCr⟩:=station_complete_independent hmin (by simp) R.C hC3 hCinj
  refine ⟨hAc,hAr,hBc,hBr,hCc,hCr,?_,?_,?_⟩
  · intro i j
    exact station_pair_zero_iff R.exact R.C R.A hC3 j i
  · intro i j
    exact station_pair_zero_iff R.exact.rotate R.A R.B hA3 j i
  · intro i j
    let C':StationAxes 3 R.T.rotate.rotate.rotate setsC627:=R.C
    exact station_pair_zero_iff R.exact.rotate.rotate R.B C' hB3 j i

theorem raw627_AB_tree (R:Raw627 K) (G:RawGeometry627 R):
    dotProduct (R.B.row 0) (R.A.col 0)=0 ∧
    dotProduct (R.B.row 0) (R.A.col 1)≠0 ∧
    dotProduct (R.B.row 1) (R.A.col 0)≠0 ∧
    dotProduct (R.B.row 1) (R.A.col 1)=0:=by
  exact ⟨(G.BA 0 0).mpr (by decide),
    fun h=>(show ¬Disjoint (setsB627 0) (setsA627 1) by decide) ((G.BA 0 1).mp h),
    fun h=>(show ¬Disjoint (setsB627 1) (setsA627 0) by decide) ((G.BA 1 0).mp h),
    (G.BA 1 1).mpr (by decide)⟩

theorem raw627_CA_tree (R:Raw627 K) (G:RawGeometry627 R):
    dotProduct (R.A.row 0) (R.C.col 0)≠0 ∧
    dotProduct (R.A.row 0) (R.C.col 1)=0 ∧
    dotProduct (R.A.row 0) (R.C.col 2)≠0 ∧
    dotProduct (R.A.row 1) (R.C.col 0)≠0 ∧
    dotProduct (R.A.row 1) (R.C.col 1)≠0 ∧
    dotProduct (R.A.row 1) (R.C.col 2)=0:=by
  exact ⟨fun h=>(show ¬Disjoint (setsA627 0) (setsC627 0) by decide) ((G.AC 0 0).mp h),
    (G.AC 0 1).mpr (by decide),
    fun h=>(show ¬Disjoint (setsA627 0) (setsC627 2) by decide) ((G.AC 0 2).mp h),
    fun h=>(show ¬Disjoint (setsA627 1) (setsC627 0) by decide) ((G.AC 1 0).mp h),
    fun h=>(show ¬Disjoint (setsA627 1) (setsC627 1) by decide) ((G.AC 1 1).mp h),
    (G.AC 1 2).mpr (by decide)⟩

theorem raw627_BC_tree (R:Raw627 K) (G:RawGeometry627 R):
    dotProduct (R.C.row 0) (R.B.col 0)≠0 ∧
    dotProduct (R.C.row 0) (R.B.col 1)≠0 ∧
    dotProduct (R.C.row 1) (R.B.col 0)=0 ∧
    dotProduct (R.C.row 1) (R.B.col 1)≠0 ∧
    dotProduct (R.C.row 2) (R.B.col 0)≠0 ∧
    dotProduct (R.C.row 2) (R.B.col 1)=0:=by
  exact ⟨fun h=>(show ¬Disjoint (setsC627 0) (setsB627 0) by decide) ((G.CB 0 0).mp h),
    fun h=>(show ¬Disjoint (setsC627 0) (setsB627 1) by decide) ((G.CB 0 1).mp h),
    (G.CB 1 0).mpr (by decide),
    fun h=>(show ¬Disjoint (setsC627 1) (setsB627 1) by decide) ((G.CB 1 1).mp h),
    fun h=>(show ¬Disjoint (setsC627 2) (setsB627 0) by decide) ((G.CB 2 0).mp h),
    (G.CB 2 1).mpr (by decide)⟩

#print axioms raw627_geometry
#print axioms raw627_AB_tree
#print axioms raw627_CA_tree
#print axioms raw627_BC_tree
end M3Low627
