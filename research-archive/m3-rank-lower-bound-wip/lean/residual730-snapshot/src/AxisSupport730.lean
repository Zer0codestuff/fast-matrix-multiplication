import AxisFrame730
/-! Transport complete actual atom cover through the simultaneous
three-axis gauge. No new atom may appear. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

def rotateGauge730 (G:Gauge3 K):Gauge3 K:=
  ⟨G.Q,G.Qi,G.S,G.Si,G.P,G.Pi,G.QQi,G.QiQ,G.SSi,G.SiS,G.PPi,G.PiP⟩

theorem rotateGauge730_apply (G:Gauge3 K) (T:Tape730 (K:=K)):
    (rotateGauge730 G).applyTape T.rotate=(G.applyTape T).rotate:=rfl

theorem Gauge3.Catom_old730 (G:Gauge3 K) (T:Tape730 (K:=K)) (H:Finset (Fin 21))
    (h:CAtom (G.applyTape T) H):CAtom T H:=by
  obtain ⟨h3,a,r,ha,hr,hs⟩:=h
  let a0:=G.Pi.mulVec a
  let r0:=Matrix.vecMul r G.S
  have ha0:a0≠0:=mat_mulVec_ne_zero _ _ G.PPi _ ha
  have hr0:r0≠0:=vecMul_mat_ne_zero _ _ G.SSi _ hr
  have hh:=G.matchedC T a0 r0
  have hca:G.P.mulVec a0=a:=by rw [show a0=G.Pi.mulVec a from rfl,Matrix.mulVec_mulVec,G.PPi,Matrix.one_mulVec]
  have hcr:Matrix.vecMul r0 G.Si=r:=by rw [show r0=Matrix.vecMul r G.S from rfl,Matrix.vecMul_vecMul,G.SSi,Matrix.vecMul_one]
  rw [hca,hcr] at hh
  exact ⟨h3,a0,r0,ha0,hr0,hh.symm.trans hs⟩

theorem Gauge3.Batom_old730 (G:Gauge3 K) (T:Tape730 (K:=K)) (H:Finset (Fin 21))
    (h:CAtom (G.applyTape T).rotate.rotate H):CAtom T.rotate.rotate H:=by
  exact (rotateGauge730 G).Aatom_old T.rotate H h

theorem matched_scale730 {T:Tape730 (K:=K)} {a r a' r':Vec3 K}
    (c d:K) (hc:c≠0) (hd:d≠0) (ha:a'=c•a) (hr:r'=d•r):
    activeSlice T (Matrix.vecMulVec a' r')=activeSlice T (Matrix.vecMulVec a r):=by
  rw [ha,hr]
  exact scaleOuter_support _ _ _ _ _ hc hd

theorem axisGauge730_stations (R:Raw730 K) (Q:QDummy730 R) (S:SDummy730 R) (D:AxisGauge730 R Q S):
    Station730 (D.G.applyTape R.T) ![1,0,D.eps]:=by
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
  obtain ⟨b1,hb1n,hb1e⟩:=D.Brow1
  obtain ⟨s1,hs1,hs1e⟩:=D.Crow1
  obtain ⟨s2,hs2,hs2e⟩:=D.Crow2
  have hb0r:Matrix.vecMul (R.B.row 0) D.G.Qi=(1:K)•(![1,1,0]:Vec3 K):=by rw [D.Brow0,one_smul]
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
    rw [matched_scale730 _ _ (D.nb 1) hb1n hb1 hb1e,R.B.support 1] at hh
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

/-- The gauge leaves all scalar pairings unchanged. -/
theorem dot_after_gauge730 (M N:Mat3 (K:=K)) (h:N*M=1) (a r:Vec3 K):
    dotProduct (Matrix.vecMul r N) (M.mulVec a)=dotProduct r a:=by
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,h,Matrix.vecMul_one]

theorem gauge_dyad730 (P S:Mat3 (K:=K)) (a r:Vec3 K):
    P*Matrix.vecMulVec a r*S=Matrix.vecMulVec (P.mulVec a) (Matrix.vecMul r S):=by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

theorem scaled_outer730 (a r:Vec3 K) (c d:K):
    Matrix.vecMulVec (c•a) (d•r)=(c*d)•Matrix.vecMulVec a r:=by
  ext i j;simp [Matrix.vecMulVec_apply] <;> ring

def Projective730 (M:Mat3 (K:=K)) (a r:Vec3 K):Prop:=
  ∃k:K,k≠0∧M=k•Matrix.vecMulVec a r

structure AxisNormalized730 (T:Tape730 (K:=K)) where
  eps : K
  heps : eps=0∨eps=1
  z : K
  hz : eps=0∨z≠1
  exact : T.BrentExact
  stations : Station730 T ![1,0,eps]
  V11 : Projective730 (T.V 11) vec2 vec0
  V12 : Projective730 (T.V 12) ![-1,1,z] vec0
  W5 : Projective730 (T.W 5) vec2 ![0,1,1]

theorem axisGauge730_normalized (R:Raw730 K) (Q:QDummy730 R) (S:SDummy730 R) (D:AxisGauge730 R Q S):
    Nonempty (AxisNormalized730 (D.G.applyTape R.T)):=by
  classical
  let G:=D.G
  let w:=G.Q.mulVec Q.pair.d12
  have hw:w≠0:=mat_mulVec_ne_zero _ _ G.QiQ _ Q.pair.hn12
  have hlin:LinearIndependent K (![G.Q.mulVec Q.pair.d11,w]:Fin 2→Vec3 K):=by
    let L:=G.Q.mulVecLin
    have hinj:Function.Injective L:=by
      intro x y he
      have hh:=congrArg (G.Qi.mulVec) he
      change G.Qi.mulVec (G.Q.mulVec x)=G.Qi.mulVec (G.Q.mulVec y) at hh
      simpa only [Matrix.mulVec_mulVec,G.QiQ,Matrix.one_mulVec] using hh
    have hli:=Q.pair.hli.map_injOn L hinj.injOn
    convert hli using 1
    funext j;fin_cases j <;> rfl
  have ha:dotProduct (![1,1,0]:Vec3 K) w=0:=by
    rw [←D.Brow0]
    exact (dot_after_gauge730 _ _ G.QiQ Q.pair.d12 (R.B.row 0)).trans Q.pair.hAnn12
  have ha':w 0+w 1=0:=by simpa [dotProduct,Fin.sum_univ_three] using ha
  have hw0:w 0≠0:=by
    intro hz
    have hw1:w 1=0:=by simpa [hz] using ha'
    have he:w=w 2•vec2:=by funext j;fin_cases j <;> simp [vec2,hz,hw1]
    have hn:=Fintype.linearIndependent_iff.mp hlin (![w 2,-D.sScale]:Fin 2→K) (by
      rw [Fin.sum_univ_two]
      change w 2•G.Q.mulVec Q.pair.d11+(-D.sScale)•w=0
      rw [D.Qdummy,smul_smul]
      have hlast:(-D.sScale)•w=((-D.sScale)*w 2)•vec2:=by
        calc
          _=(-D.sScale)•(w 2•vec2):=congrArg (fun v:Vec3 K=>(-D.sScale)•v) he
          _=_:=smul_smul _ _ _
      rw [hlast,←add_smul]
      have hh:w 2*D.sScale+(-D.sScale)*w 2=0:=by ring
      rw [hh,zero_smul])
    exact D.ns (neg_eq_zero.mp (hn 1))
  let z:=w 2/(-w 0)
  have hwe:w=(-w 0)•(![-1,1,z]:Vec3 K):=by
    have hw1:w 1= -w 0:=eq_neg_of_add_eq_zero_right ha'
    funext j;fin_cases j <;> simp [hw1,z,hw0,neg_ne_zero.mpr hw0,mul_div_cancel₀]
  have hguard:D.eps=0∨z≠1:=by
    rcases D.otherGuard with he|hother
    · exact Or.inl he
    · rcases D.heps with he|he
      · exact Or.inl he
      · right
        intro hz
        obtain ⟨k,hk,hb⟩:=D.Brow1
        have hh:=dot_after_gauge730 G.Q G.Qi G.QiQ Q.pair.d12 (R.B.row 1)
        change dotProduct (Matrix.vecMul (R.B.row 1) G.Qi) w=dotProduct (R.B.row 1) Q.pair.d12 at hh
        rw [hb,hwe,smul_dotProduct,dotProduct_smul,he,hz] at hh
        apply hother
        simpa [dotProduct,Fin.sum_univ_three] using hh.symm
  obtain ⟨k,hk,hs⟩:=D.Crow2
  obtain ⟨j,hj,ht⟩:=D.Sdummy
  obtain ⟨p,hp,hpe⟩:=D.Arow0
  refine ⟨⟨D.eps,D.heps,z,hguard,D.G.exact R.exact,axisGauge730_stations R Q S D,?_,?_,?_⟩⟩
  · refine ⟨D.sScale*k,mul_ne_zero D.ns hk,?_⟩
    change G.Q*R.T.V 11*G.Si=_
    rw [Q.pair.h11,gauge_dyad730,D.Qdummy,hs,scaled_outer730]
  · refine ⟨(-w 0)*k,mul_ne_zero (neg_ne_zero.mpr hw0) hk,?_⟩
    change G.Q*R.T.V 12*G.Si=_
    rw [Q.pair.h12,gauge_dyad730]
    change Matrix.vecMulVec w (Matrix.vecMul (R.C.row 2) G.Si)=_
    conv_lhs => rw [hwe,hs,scaled_outer730]
  · refine ⟨j*p,mul_ne_zero hj hp,?_⟩
    change G.S*R.T.W 5*G.Pi=_
    rw [S.W5,gauge_dyad730,ht,hpe,scaled_outer730]

theorem axisNormalized730_exists (R:Raw730 K):
    ∃T:Tape730 (K:=K),Nonempty (AxisNormalized730 T):=by
  obtain hQ|hQ:=QDummy730_exists R
  · obtain ⟨Q⟩:=hQ
    obtain ⟨S⟩:=SDummy730_exists R
    obtain ⟨D⟩:=axisGauge730_exists R Q S
    exact ⟨_,axisGauge730_normalized R Q S D⟩
  · obtain ⟨Q⟩:=hQ
    obtain ⟨S⟩:=SDummy730_exists R.swap
    obtain ⟨D⟩:=axisGauge730_exists R.swap Q S
    exact ⟨_,axisGauge730_normalized R.swap Q S D⟩

#print axioms Gauge3.Catom_old730
#print axioms Gauge3.Batom_old730
#print axioms axisGauge730_stations
#print axioms dot_after_gauge730
#print axioms axisGauge730_normalized
#print axioms axisNormalized730_exists
end M3Low223
