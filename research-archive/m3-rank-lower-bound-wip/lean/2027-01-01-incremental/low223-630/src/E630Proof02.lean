import E630Proof01
import AxisDummy627
import AxisFrame730
import ChartFrames730
import AxisSupport730


/- Exact body of AxisDummy630.lean; imports hoisted. -/
/-! Nondegenerate AB crossing gives an actual third Q axis in the common
annihilator, with no dummy chart parameter or extra gauge assumption. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233 M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem Qcomplement630 (R:Raw630 K):
    Nonempty (AxisComplement627 (R.A.col 0) (R.A.col 1) (R.B.row 1) (R.B.row 0)):=by
  have G:=raw630_geometry R
  obtain ⟨h0,h1,h2,h3⟩:=raw630_AB_tree R G
  have hli:LinearIndependent K (![R.A.col 0,R.A.col 1]:Fin 2→Vec3 K):=by
    have he:(![R.A.col 0,R.A.col 1]:Fin 2→Vec3 K)=R.A.col:=by funext j;fin_cases j <;>rfl
    rw [he];exact G.AcolLI
  exact axisComplement627_exists _ _ _ _ hli h2 h3 h0 h1

theorem Scomplement630 (R:Raw630 K):
    ∃ S:AxisComplement627 (R.B.col 0) (R.B.col 1) (R.C.row 2) (R.C.row 1),
      dotProduct (R.C.row 0) S.v≠0:=by
  have G:=raw630_geometry R
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=raw630_BC_tree R G
  have hli:LinearIndependent K (![R.B.col 0,R.B.col 1]:Fin 2→Vec3 K):=by
    have he:(![R.B.col 0,R.B.col 1]:Fin 2→Vec3 K)=R.B.col:=by funext j;fin_cases j <;>rfl
    rw [he];exact G.BcolLI
  obtain ⟨S⟩:=axisComplement627_exists _ _ _ _ hli h4 h5 h2 h3
  refine ⟨S,?_⟩
  intro hz
  let F:=Frame3.ofRows R.C.row G.CrowLI
  have he:F.M.mulVec S.v=0:=by
    funext i
    change dotProduct (R.C.row i) S.v=0
    fin_cases i
    · exact hz
    · exact S.hs
    · exact S.hr
  have hh:=congrArg (F.N.mulVec) he
  rw [Matrix.mulVec_mulVec,F.NM,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact S.hn hh

#print axioms Qcomplement630
#print axioms Scomplement630
end M3Low630

/- Exact body of AxisGauge630.lean; imports hoisted. -/
/-! Simultaneous all-field physical gauge of the 630 interaction tree. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

structure AxisGauge630 (R:Raw630 K) where
  G : Gauge3 K
  cScale : Fin 3→K
  aScale : Fin 2→K
  bScale : Fin 2→K
  nc : ∀j,cScale j≠0
  na : ∀j,aScale j≠0
  nb : ∀j,bScale j≠0
  Pcol : ∀j,G.P.mulVec (R.C.col j)=cScale j • basisE j
  Qcol : ∀j:Fin 2,G.Q.mulVec (R.A.col j)=aScale j • basisE (Fin.castAdd 1 j)
  Scol : ∀j:Fin 2,G.S.mulVec (R.B.col j)=bScale j • basisE (Fin.castAdd 1 j)
  Arow0 : ∃k:K,k≠0∧ Matrix.vecMul (R.A.row 0) G.Pi=k • ![0,1,1]
  Arow1 : ∃k:K,k≠0∧ Matrix.vecMul (R.A.row 1) G.Pi=k • ![1,1,0]
  Brow0 : Matrix.vecMul (R.B.row 0) G.Qi=vec1
  Brow1 : Matrix.vecMul (R.B.row 1) G.Qi=vec0
  Crow0 : Matrix.vecMul (R.C.row 0) G.Si=vecJ
  Crow1 : ∃k:K,k≠0∧ Matrix.vecMul (R.C.row 1) G.Si=k • vec1
  Crow2 : ∃k:K,k≠0∧ Matrix.vecMul (R.C.row 2) G.Si=k • vec0

theorem axisGauge630_exists (R:Raw630 K):Nonempty (AxisGauge630 R):=by
  classical
  have geom:=raw630_geometry R
  obtain ⟨hp00,hp01,hp02,hp10,hp11,hp12⟩:=raw630_CA_tree R geom
  obtain ⟨hq00,hq01,hq10,hq11⟩:=raw630_AB_tree R geom
  obtain ⟨hs00,hs01,hs10,hs11,hs20,hs21⟩:=raw630_BC_tree R geom
  obtain ⟨Q⟩:=Qcomplement630 R
  obtain ⟨S,hS0⟩:=Scomplement630 R
  let cp:=dotProduct (R.A.row 0) (R.C.col 1)/dotProduct (R.A.row 1) (R.C.col 1)
  have hc:cp≠0:=div_ne_zero hp01 hp11
  let dp:Vec3 K:=![(dotProduct (R.A.row 1) (R.C.col 0))⁻¹,
    (dotProduct (R.A.row 1) (R.C.col 1))⁻¹,
    cp/(dotProduct (R.A.row 0) (R.C.col 2))]
  have hdp:∀j,dp j≠0:=by
    intro j;fin_cases j
    · exact inv_ne_zero hp10
    · exact inv_ne_zero hp11
    · exact div_ne_zero hc hp02
  let q:=![R.A.col 0,R.A.col 1,Q.v]
  let dq:Vec3 K:=![(dotProduct (R.B.row 1) (R.A.col 0))⁻¹,
    (dotProduct (R.B.row 0) (R.A.col 1))⁻¹,1]
  have hdq:∀j,dq j≠0:=by
    intro j;fin_cases j
    · exact inv_ne_zero hq10
    · exact inv_ne_zero hq01
    · exact one_ne_zero
  let s:=![R.B.col 0,R.B.col 1,S.v]
  let ds:Vec3 K:=![(dotProduct (R.C.row 0) (R.B.col 0))⁻¹,
    (dotProduct (R.C.row 0) (R.B.col 1))⁻¹,(dotProduct (R.C.row 0) S.v)⁻¹]
  have hds:∀j,ds j≠0:=by
    intro j;fin_cases j
    · exact inv_ne_zero hs00
    · exact inv_ne_zero hs01
    · exact inv_ne_zero hS0
  let P:=axisFrame730 R.C.col geom.CcolLI dp hdp
  let Qf:=axisFrame730 q Q.hLI dq hdq
  let Sf:=axisFrame730 s S.hLI ds hds
  let G:Gauge3 K:=⟨P.N,P.M,Qf.N,Qf.M,Sf.N,Sf.M,P.NM,P.MN,Qf.NM,Qf.MN,Sf.NM,Sf.MN⟩
  have hP (j:Fin 3):G.P.mulVec (R.C.col j)=(dp j)⁻¹ • basisE j:=axisFrame730_invCol _ _ _ _ j
  have hQ (j:Fin 3):G.Q.mulVec (q j)=(dq j)⁻¹ • basisE j:=axisFrame730_invCol _ _ _ _ j
  have hS (j:Fin 3):G.S.mulVec (s j)=(ds j)⁻¹ • basisE j:=axisFrame730_invCol _ _ _ _ j
  have hPr (r:Vec3 K) (j:Fin 3):Matrix.vecMul r G.Pi j=dp j*dotProduct r (R.C.col j):=
    axisFrame730_row _ _ _ _ _ _
  have hQr (r:Vec3 K) (j:Fin 3):Matrix.vecMul r G.Qi j=dq j*dotProduct r (q j):=
    axisFrame730_row _ _ _ _ _ _
  have hSr (r:Vec3 K) (j:Fin 3):Matrix.vecMul r G.Si j=ds j*dotProduct r (s j):=
    axisFrame730_row _ _ _ _ _ _
  refine ⟨⟨G,fun j=>(dp j)⁻¹,fun j=>(dq (Fin.castAdd 1 j))⁻¹,
    fun j=>(ds (Fin.castAdd 1 j))⁻¹,fun j=>inv_ne_zero (hdp j),
    fun j=>inv_ne_zero (hdq _),fun j=>inv_ne_zero (hds _),
    hP,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j;fin_cases j
    · exact hQ 0
    · exact hQ 1
  · intro j;fin_cases j
    · exact hS 0
    · exact hS 1
  · refine ⟨cp,hc,?_⟩
    funext j;rw [hPr];fin_cases j <;> simp [dp,cp,hp00,hp01,hp02,hp10,hp11,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  · refine ⟨1,one_ne_zero,?_⟩
    funext j;rw [hPr];fin_cases j <;> simp [dp,hp10,hp11,hp12]
  · funext j;rw [hQr];fin_cases j <;> simp [dq,q,vec1,hq00,hq01,Q.hs]
  · funext j;rw [hQr];fin_cases j <;> simp [dq,q,vec0,hq10,hq11,Q.hr]
  · funext j;rw [hSr];fin_cases j <;> simp [ds,s,vecJ,hs00,hs01,hS0]
  · let k:=dotProduct (R.C.row 1) (R.B.col 1)/dotProduct (R.C.row 0) (R.B.col 1)
    refine ⟨k,div_ne_zero hs11 hs01,?_⟩
    funext j;rw [hSr];fin_cases j <;> simp [ds,s,k,vec1,hs10,hs11,S.hs,div_eq_mul_inv,mul_comm]
  · let k:=dotProduct (R.C.row 2) (R.B.col 0)/dotProduct (R.C.row 0) (R.B.col 0)
    refine ⟨k,div_ne_zero hs20 hs00,?_⟩
    funext j;rw [hSr];fin_cases j <;> simp [ds,s,k,vec0,hs20,hs21,S.hr,div_eq_mul_inv,mul_comm]

#print axioms axisGauge630_exists
end M3Low630

/- Exact body of AxisSupport630.lean; imports hoisted. -/
/-! Exact gauge transport of all seven atom supports. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem axisGauge630_stations (R:Raw630 K) (D:AxisGauge630 R):
    Station630 (D.G.applyTape R.T):=by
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

structure AxisNormalized630 (T:Tape730 (K:=K)) where
  exact:T.BrentExact
  stations:Station630 T

theorem axisNormalized630_exists (R:Raw630 K):
    ∃T:Tape730 (K:=K),Nonempty (AxisNormalized630 T):=by
  obtain ⟨D⟩:=axisGauge630_exists R
  exact ⟨_,⟨D.G.exact R.exact,axisGauge630_stations R D⟩⟩

#print axioms axisGauge630_stations
#print axioms axisNormalized630_exists
end M3Low630

/- Exact body of ChartFrames630.lean; imports hoisted. -/
/-! All ordered reciprocal held frames over the normalized physical axes.
The labels, their two held directions, and actual support completeness
are derived, not imposed on the given tape. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def p0_630 : Vec3 K:=![0,1,1]
def p1_630 : Vec3 K:=![1,1,0]
def b0_630 : Vec3 K:=vec1
def b1_630 : Vec3 K:=vec0

theorem p0_ne630:(p0_630:Vec3 K)≠0:=by intro h;have hh:=congrFun h 1;simpa [p0_630] using hh
def idxA0_630:Fin 3→Fin 21:=![0,5,6]
def idxA1_630:Fin 3→Fin 21:=![1,4,7]
def idxB0_630:Fin 3→Fin 21:=![1,2,8]
def idxB1_630:Fin 3→Fin 21:=![0,3,9]
def idxC0_630:Fin 3→Fin 21:=![1,3,10]
def idxC1_630:Fin 3→Fin 21:=![0,4,11]
def idxC2_630:Fin 3→Fin 21:=![2,5,12]

structure Frames630 (T:Tape730 (K:=K)) (D:AxisNormalized630 T) where
  A0:HeldTriple730 T.rotate vec0 p0_630 idxA0_630
  A1:HeldTriple730 T.rotate vec1 p1_630 idxA1_630
  B0:HeldTriple730 T.rotate.rotate vec0 b0_630 idxB0_630
  B1:HeldTriple730 T.rotate.rotate vec1 b1_630 idxB1_630
  C0:HeldTriple730 T vec0 vecJ idxC0_630
  C1:HeldTriple730 T vec1 vec1 idxC1_630
  C2:HeldTriple730 T vec2 vec0 idxC2_630

theorem frames630_exists {T:Tape730 (K:=K)} (D:AxisNormalized630 T):Nonempty (Frames630 T D):=by
  classical
  obtain ⟨A0⟩:=held_at_set730 D.exact.rotate _ _ frame_vec0_ne730 p0_ne630 idxA0_630 (by decide)
    A0set630 (by decide) D.stations.A0 (by decide)
  obtain ⟨A1⟩:=held_at_set730 D.exact.rotate _ _ frame_vec1_ne730 p1_ne730 idxA1_630 (by decide)
    A1set630 (by decide) D.stations.A1 (by decide)
  obtain ⟨B0⟩:=held_at_set730 D.exact.rotate.rotate _ _ frame_vec0_ne730 frame_vec1_ne730 idxB0_630 (by decide)
    B0set630 (by decide) D.stations.B0 (by decide)
  obtain ⟨B1⟩:=held_at_set730 D.exact.rotate.rotate _ _ frame_vec1_ne730 frame_vec0_ne730 idxB1_630 (by decide)
    B1set630 (by decide) D.stations.B1 (by decide)
  obtain ⟨C0⟩:=held_at_set730 D.exact _ _ frame_vec0_ne730 vecJ_ne730 idxC0_630 (by decide)
    C0set630 (by decide) D.stations.C0 (by decide)
  obtain ⟨C1⟩:=held_at_set730 D.exact _ _ frame_vec1_ne730 frame_vec1_ne730 idxC1_630 (by decide)
    C1set630 (by decide) D.stations.C1 (by decide)
  obtain ⟨C2⟩:=held_at_set730 D.exact _ _ frame_vec2_ne730 frame_vec0_ne730 idxC2_630 (by decide)
    C2set630 (by decide) D.stations.C2 (by decide)
  exact ⟨⟨A0,A1,B0,B1,C0,C1,C2⟩⟩


#print axioms frames630_exists
end M3Low630
