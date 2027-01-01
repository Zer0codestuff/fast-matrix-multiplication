import AxisGauge627
import AxisSupport730
/-! Exact gauge transport of all seven atom supports. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem axisGauge627_stations (R:Raw627 K) (D:AxisGauge627 R):
    Station627 (D.G.applyTape R.T):=by
  classical
  let T:=D.G.applyTape R.T
  have hc0:D.G.P.mulVec (R.C.col 0)=D.cScale 0•vec0:=by simpa [basisE730,Fin.castAdd] using D.Pcol 0
  have hc1:D.G.P.mulVec (R.C.col 1)=D.cScale 1•vec1:=by simpa [basisE730,Fin.castAdd] using D.Pcol 1
  have hc2:D.G.P.mulVec (R.C.col 2)=D.cScale 2•vec2:=by simpa [basisE730,Fin.castAdd] using D.Pcol 2
  have ha0:D.G.Q.mulVec (R.A.col 0)=D.aScale 0•vec0:=by simpa [basisE730,Fin.castAdd] using D.Qcol 0
  have ha1:D.G.Q.mulVec (R.A.col 1)=D.aScale 1•vec1:=by simpa [basisE730,Fin.castAdd] using D.Qcol 1
  have hb0:D.G.S.mulVec (R.B.col 0)=D.bScale 0•vec0:=by simpa [basisE730,Fin.castAdd] using D.Scol 0
  have hb1:D.G.S.mulVec (R.B.col 1)=D.bScale 1•vec1:=by simpa [basisE730,Fin.castAdd] using D.Scol 1
  obtain ⟨p0,hp0,hp0e⟩:=D.Arow0
  obtain ⟨p1,hp1,hp1e⟩:=D.Arow1
  obtain ⟨s1,hs1,hs1e⟩:=D.Crow1
  obtain ⟨s2,hs2,hs2e⟩:=D.Crow2
  have hb0r:Matrix.vecMul (R.B.row 0) D.G.Qi=(1:K)•(vec1:Vec3 K):=by rw [D.Brow0,one_smul]
  have hb1r:Matrix.vecMul (R.B.row 1) D.G.Qi=(1:K)•vec0:=by rw [D.Brow1,one_smul]
  have hc0r:Matrix.vecMul (R.C.row 0) D.G.Si=(1:K)•vecJ:=by rw [D.Crow0,one_smul]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hh:=D.G.matchedA R.T (R.A.col 0) (R.A.row 0)
    simp only [dyad] at hh
    rw [matched_scale730 _ _ (D.na 0) hp0 ha0 hp0e,R.A.support 0] at hh
    exact hh
  · have hh:=D.G.matchedA R.T (R.A.col 1) (R.A.row 1)
    simp only [dyad] at hh
    rw [matched_scale730 _ _ (D.na 1) hp1 ha1 hp1e,R.A.support 1] at hh
    exact hh
  · have hh:=D.G.matchedB R.T (R.B.col 0) (R.B.row 0)
    simp only [dyad] at hh
    rw [matched_scale730 _ 1 (D.nb 0) one_ne_zero hb0 hb0r,R.B.support 0] at hh
    exact hh
  · have hh:=D.G.matchedB R.T (R.B.col 1) (R.B.row 1)
    simp only [dyad] at hh
    rw [matched_scale730 _ 1 (D.nb 1) one_ne_zero hb1 hb1r,R.B.support 1] at hh
    exact hh
  · have hh:=D.G.matchedC R.T (R.C.col 0) (R.C.row 0)
    simp only [dyad] at hh
    rw [matched_scale730 _ 1 (D.nc 0) one_ne_zero hc0 hc0r,R.C.support 0] at hh
    exact hh
  · have hh:=D.G.matchedC R.T (R.C.col 1) (R.C.row 1)
    simp only [dyad] at hh
    rw [matched_scale730 _ _ (D.nc 1) hs1 hc1 hs1e,R.C.support 1] at hh
    exact hh
  · have hh:=D.G.matchedC R.T (R.C.col 2) (R.C.row 2)
    simp only [dyad] at hh
    rw [matched_scale730 _ _ (D.nc 2) hs2 hc2 hs2e,R.C.support 2] at hh
    exact hh
  · intro H hh
    obtain ⟨j,hj⟩:=R.coverA H (D.G.Aatom_old R.T _ hh)
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  · intro H hh
    obtain ⟨j,hj⟩:=R.coverB H (Gauge3.Batom_old730 D.G R.T _ hh)
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  · intro H hh
    obtain ⟨j,hj⟩:=R.coverC H (Gauge3.Catom_old730 D.G R.T _ hh)
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr (Or.inl hj.symm)
    · exact Or.inr (Or.inr hj.symm)

structure AxisNormalized627 (T:Tape730 (K:=K)) where
  exact:T.BrentExact
  stations:Station627 T

theorem axisNormalized627_exists (R:Raw627 K):
    ∃T:Tape730 (K:=K),Nonempty (AxisNormalized627 T):=by
  obtain ⟨D⟩:=axisGauge627_exists R
  exact ⟨_,⟨D.G.exact R.exact,axisGauge627_stations R D⟩⟩

#print axioms axisGauge627_stations
#print axioms axisNormalized627_exists
end M3Low627
