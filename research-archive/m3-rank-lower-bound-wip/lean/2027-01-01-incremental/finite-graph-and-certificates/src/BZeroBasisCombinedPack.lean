import BZeroBasisProbePack
import BBasisChunk01Pack
import BBasisChunk03Pack
import BBasisChunk05Pack
import BBasisChunk07Pack
import BBasisChunk09Pack
import BBasisChunk11Pack
import Mathlib.Tactic.IntervalCases


/- SOURCE R09BasisCombined.lean -/
namespace M3R09Linear
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem basisCheck_all : ∀s<39,∀j<9,basisCheck s j=true:=by
  intro s hs j hj
  interval_cases s
  · exact Basis.c0 ⟨j,hj⟩
  · exact Basis.c1 ⟨j,hj⟩
  · exact Basis.c2 ⟨j,hj⟩
  · exact Basis.c3 ⟨j,hj⟩
  · exact Basis.c4 ⟨j,hj⟩
  · exact Basis.c5 ⟨j,hj⟩
  · exact Basis.c6 ⟨j,hj⟩
  · exact Basis.c7 ⟨j,hj⟩
  · exact Basis.c8 ⟨j,hj⟩
  · exact Basis.c9 ⟨j,hj⟩
  · exact Basis.c10 ⟨j,hj⟩
  · exact Basis.c11 ⟨j,hj⟩
  · exact Basis.c12 ⟨j,hj⟩
  · exact Basis.c13 ⟨j,hj⟩
  · exact Basis.c14 ⟨j,hj⟩
  · exact Basis.c15 ⟨j,hj⟩
  · exact Basis.c16 ⟨j,hj⟩
  · exact Basis.c17 ⟨j,hj⟩
  · exact Basis.c18 ⟨j,hj⟩
  · exact Basis.c19 ⟨j,hj⟩
  · exact Basis.c20 ⟨j,hj⟩
  · exact Basis.c21 ⟨j,hj⟩
  · exact Basis.c22 ⟨j,hj⟩
  · exact Basis.c23 ⟨j,hj⟩
  · exact Basis.c24 ⟨j,hj⟩
  · exact Basis.c25 ⟨j,hj⟩
  · exact Basis.c26 ⟨j,hj⟩
  · exact Basis.c27 ⟨j,hj⟩
  · exact Basis.c28 ⟨j,hj⟩
  · exact Basis.c29 ⟨j,hj⟩
  · exact Basis.c30 ⟨j,hj⟩
  · exact Basis.c31 ⟨j,hj⟩
  · exact Basis.c32 ⟨j,hj⟩
  · exact Basis.c33 ⟨j,hj⟩
  · exact Basis.c34 ⟨j,hj⟩
  · exact Basis.c35 ⟨j,hj⟩
  · exact Basis.c36 ⟨j,hj⟩
  · exact Basis.c37 ⟨j,hj⟩
  · exact Basis.c38 ⟨j,hj⟩
end M3R09Linear
#print axioms M3R09Linear.basisCheck_all
