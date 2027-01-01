import AxisDummy627
/-! Simultaneous all-field physical gauge of the 627 interaction tree. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

structure AxisGauge627 (R:Raw627 K) where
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
  Arow0 : ∃k:K,k≠0∧ Matrix.vecMul (R.A.row 0) G.Pi=k • ![1,0,1]
  Arow1 : ∃k:K,k≠0∧ Matrix.vecMul (R.A.row 1) G.Pi=k • ![1,1,0]
  Brow0 : Matrix.vecMul (R.B.row 0) G.Qi=vec1
  Brow1 : Matrix.vecMul (R.B.row 1) G.Qi=vec0
  Crow0 : Matrix.vecMul (R.C.row 0) G.Si=vecJ
  Crow1 : ∃k:K,k≠0∧ Matrix.vecMul (R.C.row 1) G.Si=k • vec1
  Crow2 : ∃k:K,k≠0∧ Matrix.vecMul (R.C.row 2) G.Si=k • vec0

theorem axisGauge627_exists (R:Raw627 K):Nonempty (AxisGauge627 R):=by
  classical
  have geom:=raw627_geometry R
  obtain ⟨hp00,hp01,hp02,hp10,hp11,hp12⟩:=raw627_CA_tree R geom
  obtain ⟨hq00,hq01,hq10,hq11⟩:=raw627_AB_tree R geom
  obtain ⟨hs00,hs01,hs10,hs11,hs20,hs21⟩:=raw627_BC_tree R geom
  obtain ⟨Q⟩:=Qcomplement627 R
  obtain ⟨S,hS0⟩:=Scomplement627 R
  let cp:=dotProduct (R.A.row 0) (R.C.col 0)/dotProduct (R.A.row 1) (R.C.col 0)
  have hc:cp≠0:=div_ne_zero hp00 hp10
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

#print axioms axisGauge627_exists
end M3Low627
