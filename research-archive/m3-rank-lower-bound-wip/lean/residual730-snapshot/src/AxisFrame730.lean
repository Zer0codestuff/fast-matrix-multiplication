import DummyS730
/-! Pairing-tree normalization by nonzero diagonal changes of bases.
All gauges are actual invertible matrices in the original field. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

noncomputable def axisFrame730 (v:Fin 3→Vec3 K) (hli:LinearIndependent K v)
    (d:Vec3 K) (hd:∀i,d i≠0):Frame3 K:=(Frame3.ofCols v hli).mul (Frame3.diag d hd)

theorem axisFrame730_col (v:Fin 3→Vec3 K) (hli:LinearIndependent K v)
    (d:Vec3 K) (hd:∀i,d i≠0) (j:Fin 3):
    (axisFrame730 v hli d hd).M.col j=d j • v j:=by
  funext i
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j=>v j i)
  change (M*Matrix.diagonal d) i j=d j*v j i
  rw [Matrix.mul_diagonal]
  change v j i*d j=d j*v j i
  ring

theorem axisFrame730_invCol (v:Fin 3→Vec3 K) (hli:LinearIndependent K v)
    (d:Vec3 K) (hd:∀i,d i≠0) (j:Fin 3):
    (axisFrame730 v hli d hd).N.mulVec (v j)=(d j)⁻¹ • basisE j:=by
  let F:=axisFrame730 v hli d hd
  have he:=frame_inverse_col F j
  rw [axisFrame730_col v hli d hd j,Matrix.mulVec_smul] at he
  rw [←he,smul_smul,inv_mul_cancel₀ (hd j),one_smul]

theorem axisFrame730_row (v:Fin 3→Vec3 K) (hli:LinearIndependent K v)
    (d:Vec3 K) (hd:∀i,d i≠0) (r:Vec3 K) (j:Fin 3):
    Matrix.vecMul r (axisFrame730 v hli d hd).M j=d j*dotProduct r (v j):=by
  change dotProduct r ((axisFrame730 v hli d hd).M.col j)=_
  rw [axisFrame730_col,dotProduct_smul,smul_eq_mul]

theorem basisE730 (j:Fin 3):basisE j=(if j=0 then vec0 else if j=1 then vec1 else vec2 : Vec3 K):=by
  funext i
  fin_cases i <;> fin_cases j <;> rfl

structure AxisGauge730 (R:Raw730 K) (Q:QDummy730 R) (S:SDummy730 R) where
  G : Gauge3 K
  eps : K
  heps : eps=0∨eps=1
  cScale : Fin 3→K
  aScale : Fin 2→K
  bScale : Fin 2→K
  sScale : K
  nc : ∀j,cScale j≠0
  na : ∀j,aScale j≠0
  nb : ∀j,bScale j≠0
  ns : sScale≠0
  Pcol : ∀j,G.P.mulVec (R.C.col j)=cScale j • basisE j
  Qcol : ∀j:Fin 2,G.Q.mulVec (R.A.col j)=aScale j • basisE (Fin.castAdd 1 j)
  Scol : ∀j:Fin 2,G.S.mulVec (R.B.col j)=bScale j • basisE (Fin.castAdd 1 j)
  Qdummy : G.Q.mulVec Q.pair.d11=sScale • vec2
  Sdummy : ∃k:K,k≠0∧ G.S.mulVec S.t=k • vec2
  Arow0 : ∃k:K,k≠0∧ Matrix.vecMul (R.A.row 0) G.Pi=k • ![0,1,1]
  Arow1 : ∃k:K,k≠0∧ Matrix.vecMul (R.A.row 1) G.Pi=k • ![1,1,0]
  Brow0 : Matrix.vecMul (R.B.row 0) G.Qi=![1,1,0]
  Brow1 : ∃k:K,k≠0∧ Matrix.vecMul (R.B.row 1) G.Qi=k • ![1,0,eps]
  Crow0 : Matrix.vecMul (R.C.row 0) G.Si=vecJ
  Crow1 : ∃k:K,k≠0∧ Matrix.vecMul (R.C.row 1) G.Si=k • vec1
  Crow2 : ∃k:K,k≠0∧ Matrix.vecMul (R.C.row 2) G.Si=k • vec0
  otherGuard : eps=0∨ dotProduct (R.B.row 1) Q.pair.d12≠0

theorem axisGauge730_exists (R:Raw730 K) (Q:QDummy730 R) (S:SDummy730 R):
    Nonempty (AxisGauge730 R Q S):=by
  classical
  have geom:=raw730_geometry R
  obtain ⟨hp00,hp01,hp02,hp10,hp11,hp12⟩:=raw730_CA_tree R geom
  obtain ⟨hq00,hq01,hq10,hq11⟩:=raw730_AB_tree R geom
  obtain ⟨hs00,hs01,hs10,hs11,hs20,hs21⟩:=raw730_BC_tree R geom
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
  let q:=![R.A.col 0,R.A.col 1,Q.pair.d11]
  let cq:=dotProduct (R.B.row 1) (R.A.col 0)/dotProduct (R.B.row 0) (R.A.col 0)
  have hcq:cq≠0:=div_ne_zero hq10 hq00
  let rho:=dotProduct (R.B.row 1) Q.pair.d11
  let ep:K:=if rho=0 then 0 else 1
  let dq:Vec3 K:=![(dotProduct (R.B.row 0) (R.A.col 0))⁻¹,
    (dotProduct (R.B.row 0) (R.A.col 1))⁻¹,if rho=0 then 1 else cq/rho]
  have hdq:∀j,dq j≠0:=by
    intro j;fin_cases j
    · exact inv_ne_zero hq00
    · exact inv_ne_zero hq01
    · change (if rho=0 then 1 else cq/rho)≠0
      split_ifs with h
      · exact one_ne_zero
      · exact div_ne_zero hcq h
  let s:=![R.B.col 0,R.B.col 1,S.t]
  let ds:Vec3 K:=![(dotProduct (R.C.row 0) (R.B.col 0))⁻¹,
    (dotProduct (R.C.row 0) (R.B.col 1))⁻¹,(dotProduct (R.C.row 0) S.t)⁻¹]
  have hds:∀j,ds j≠0:=by
    intro j;fin_cases j
    · exact inv_ne_zero hs00
    · exact inv_ne_zero hs01
    · exact inv_ne_zero S.h0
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
  refine ⟨⟨G,ep,?_,fun j=>(dp j)⁻¹,fun j=>(dq (Fin.castAdd 1 j))⁻¹,
    fun j=>(ds (Fin.castAdd 1 j))⁻¹,(dq 2)⁻¹,fun j=>inv_ne_zero (hdp j),
    fun j=>inv_ne_zero (hdq _),fun j=>inv_ne_zero (hds _),inv_ne_zero (hdq 2),
    hP,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · by_cases hr:rho=0 <;> simp [ep,hr]
  · intro j;fin_cases j
    · exact hQ 0
    · exact hQ 1
  · intro j;fin_cases j
    · exact hS 0
    · exact hS 1
  · change G.Q.mulVec (q 2)=(dq 2)⁻¹•vec2
    simpa only [basisE730,if_neg (by decide: (2:Fin 3)≠0),if_neg (by decide: (2:Fin 3)≠1)] using hQ 2
  · refine ⟨(ds 2)⁻¹,inv_ne_zero (hds 2),?_⟩
    change G.S.mulVec (s 2)=(ds 2)⁻¹•vec2
    simpa only [basisE730,if_neg (by decide: (2:Fin 3)≠0),if_neg (by decide: (2:Fin 3)≠1)] using hS 2
  · refine ⟨cp,hc,?_⟩
    funext j;rw [hPr];fin_cases j <;> simp [dp,cp,hp00,hp01,hp02,hp10,hp11,div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  · refine ⟨1,one_ne_zero,?_⟩
    funext j;rw [hPr];fin_cases j <;> simp [dp,hp10,hp11,hp12]
  · funext j;rw [hQr];fin_cases j <;> simp [dq,q,hq00,hq01,Q.pair.hAnn11]
  · refine ⟨cq,hcq,?_⟩
    funext j;rw [hQr];fin_cases j
    · simp [dq,q,cq,div_eq_mul_inv,mul_comm]
    · simp [dq,q,hq11]
    · change (if rho=0 then 1 else cq/rho)*rho=cq*(if rho=0 then 0 else 1)
      by_cases h:rho=0 <;> simp [h,div_mul_cancel₀]
  · funext j;rw [hSr];fin_cases j <;> simp [ds,s,vecJ,hs00,hs01,S.h0]
  · let k:=dotProduct (R.C.row 1) (R.B.col 1)/dotProduct (R.C.row 0) (R.B.col 1)
    refine ⟨k,div_ne_zero hs11 hs01,?_⟩
    funext j;rw [hSr];fin_cases j <;> simp [ds,s,k,vec1,hs10,hs11,S.h1,div_eq_mul_inv,mul_comm]
  · let k:=dotProduct (R.C.row 2) (R.B.col 0)/dotProduct (R.C.row 0) (R.B.col 0)
    refine ⟨k,div_ne_zero hs20 hs00,?_⟩
    funext j;rw [hSr];fin_cases j <;> simp [ds,s,k,vec0,hs20,hs21,S.h2,div_eq_mul_inv,mul_comm]
  · rcases Q.guard with hh|hh
    · exact Or.inl (if_pos hh)
    · exact Or.inr hh

#print axioms axisFrame730_col
#print axioms axisFrame730_invCol
#print axioms axisFrame730_row
#print axioms axisGauge730_exists
end M3Low223
