import E1430Proof01B
import HeldTriple730
import AtomPairAxes
import ExactPlaneEight


/- Exact body of RawGeometry1430.lean; imports hoisted. -/
/-! Raw physical station frames and interaction trees in residual 730. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

structure RawGeometry1430 (R:Raw1430 K) : Prop where
  AcolLI : LinearIndependent K R.A.col
  ArowLI : LinearIndependent K R.A.row
  BcolLI : LinearIndependent K R.B.col
  BrowLI : LinearIndependent K R.B.row
  CcolLI : LinearIndependent K R.C.col
  CrowLI : LinearIndependent K R.C.row
  AC : ∀ i j,dotProduct (R.A.row i) (R.C.col j)=0 ↔ Disjoint (setsA1430 i) (setsC1430 j)
  BA : ∀ i j,dotProduct (R.B.row i) (R.A.col j)=0 ↔ Disjoint (setsB1430 i) (setsA1430 j)
  CB : ∀ i j,dotProduct (R.C.row i) (R.B.col j)=0 ↔ Disjoint (setsC1430 i) (setsB1430 j)

theorem raw1430_geometry (R:Raw1430 K):RawGeometry1430 R:=by
  classical
  have hmin:=exact_minimal21 R.exact (by simp)
  have hAinj:Function.Injective setsA1430:=by decide
  have hBinj:Function.Injective setsB1430:=by decide
  have hCinj:Function.Injective setsC1430:=by decide
  have hA3:∀j,(setsA1430 j).card=3:=by decide
  have hB3:∀j,(setsB1430 j).card=3:=by decide
  have hC3:∀j,(setsC1430 j).card=3:=by decide
  have hAc:=two_atom_columns_independent (minimal_rotate hmin) (by simp)
    (exact_point_capacity3 R.exact.rotate (by simp)) setsA1430 hAinj
    R.A.col R.A.row R.A.colNZ R.A.rowNZ hA3 R.A.support
  have hAr:=two_atom_rows_independent (minimal_rotate hmin) (by simp)
    (exact_point_capacity3 R.exact.rotate.reverse.rotate (by simp)) setsA1430 hAinj
    R.A.col R.A.row R.A.colNZ R.A.rowNZ hA3 R.A.support
  have hBc:=two_atom_columns_independent (minimal_rotate (minimal_rotate hmin)) (by simp)
    (exact_point_capacity3 R.exact.rotate.rotate (by simp)) setsB1430 hBinj
    R.B.col R.B.row R.B.colNZ R.B.rowNZ hB3 R.B.support
  have hBr:=two_atom_rows_independent (minimal_rotate (minimal_rotate hmin)) (by simp)
    (exact_point_capacity3 R.exact.rotate.rotate.reverse.rotate (by simp)) setsB1430 hBinj
    R.B.col R.B.row R.B.colNZ R.B.rowNZ hB3 R.B.support
  obtain ⟨hCc,hCr⟩:=station_complete_independent hmin (by simp) R.C hC3 hCinj
  refine ⟨hAc,hAr,hBc,hBr,hCc,hCr,?_,?_,?_⟩
  · intro i j
    exact station_pair_zero_iff R.exact R.C R.A hC3 j i
  · intro i j
    exact station_pair_zero_iff R.exact.rotate R.A R.B hA3 j i
  · intro i j
    let C':StationAxes 3 R.T.rotate.rotate.rotate setsC1430:=R.C
    exact station_pair_zero_iff R.exact.rotate.rotate R.B C' hB3 j i

#print axioms raw1430_geometry
end M3Low1430
