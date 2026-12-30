import CWeighted233Proof09

/-! Canonical source body: Weighted233DyadCoefficients -/

/-! Literal dyad evaluation and scalar coordinate shapes for the two
BC-only triangle positions. All normalizing coordinates are proved
nonzero by their actual station coefficients. -/
namespace M3Weighted233
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I]

def Projective (M N:Mat3 K):Prop:=∃c:K,c≠0∧M=c • N

theorem dyad_smul_left (a b:Vec3 K) (c:K):dyad (c • a) b=c • dyad a b:=by
  ext i j;simp [dyad,Matrix.vecMulVec_apply] <;>ring
theorem dyad_smul_right (a b:Vec3 K) (c:K):dyad a (c • b)=c • dyad a b:=by
  ext i j;simp [dyad,Matrix.vecMulVec_apply] <;>ring

theorem projective_mul_zero_left {A B C:Mat3 K} (h:Projective A B)
    (hz:A*C=0):B*C=0:=by
  obtain ⟨c,hc,rfl⟩:=h
  rw [Matrix.smul_mul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hc

theorem projective_mul_zero_right {A B C:Mat3 K} (h:Projective A B)
    (hz:C*A=0):C*B=0:=by
  obtain ⟨c,hc,rfl⟩:=h
  rw [Matrix.mul_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hc

theorem gamma_dyad_eval (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (i:I) (a r t p:Vec3 K) (h:T.W i=dyad t p):
    T.gamma (dyad a r) i=dotProduct r t*dotProduct a p:=by
  change Matrix.trace (dyad a r*T.W i)=_
  rw [h,dyad_mul,Matrix.trace_smul,dyad,Matrix.trace_vecMulVec,smul_eq_mul]

theorem dotBasis_left (j:Fin 3) (v:Vec3 K):dotProduct (basisE j) v=v j:=by
  simp [dotProduct,basisE]
theorem dotBasis_right (j:Fin 3) (v:Vec3 K):dotProduct v (basisE j)=v j:=by
  rw [dotProduct_comm,dotBasis_left]

theorem coord_v4 (v:Vec3 K) (hs:v 0+v 1+v 2=0) (hn:v 1≠0):
    ∃e c:K,c≠0∧v=c • ![-e,1,-1+e]:=by
  refine ⟨-v 0/v 1,v 1,hn,?_⟩
  funext i;fin_cases i <;> simp [smul_eq_mul,div_eq_mul_inv]
  · field_simp [hn]
  · field_simp [hn]
    linear_combination hs

theorem coord_v5 (v:Vec3 K) (hs:v 0+v 1+v 2=0) (hn:v 0≠0):
    ∃d c:K,c≠0∧v=c • ![-1,d,1-d]:=by
  refine ⟨v 1/(-v 0),-v 0,neg_ne_zero.mpr hn,?_⟩
  funext i;fin_cases i <;> simp [smul_eq_mul,div_eq_mul_inv]
  · field_simp [hn]
  · field_simp [hn];linear_combination hs

theorem coord_w4 (w:Vec3 K) (hz:w 0=0) (hn:w 2≠0):
    ∃b c:K,c≠0∧w=c • ![0,-b,1]:=by
  refine ⟨-w 1/w 2,w 2,hn,?_⟩
  funext i;fin_cases i <;>simp [smul_eq_mul,hz,div_eq_mul_inv] <;>field_simp [hn]

theorem coord_w5 (w:Vec3 K) (hz:w 0=0) (hn:w 1≠0):
    ∃b c:K,c≠0∧w=c • ![0,-1,b]:=by
  refine ⟨w 2/(-w 1),-w 1,neg_ne_zero.mpr hn,?_⟩
  funext i;fin_cases i <;>simp [smul_eq_mul,hz,div_eq_mul_inv] <;>field_simp [hn]

#print axioms dyad_smul_left
#print axioms projective_mul_zero_left
#print axioms gamma_dyad_eval
#print axioms coord_v4
#print axioms coord_v5
#print axioms coord_w4
#print axioms coord_w5
end M3Weighted233

/-! Canonical source body: Weighted233TriShape -/

/-! The six BC-shared positions, including the two incomplete
triangles with four independent shears. No scalar has been fixed
without a nonzero actual station coefficient. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns233} (N:Normal233 (K:=K) F) (L:Labeling233 F)

def triLab (j:Fin 6):Fin 14:=⟨j.val,by omega⟩
def fullTriLab (j:Fin 4):Fin 14:=⟨j.val,by omega⟩
def fullTriA (j:Fin 4):Fin 2:=![0,0,1,1] j
def fullTriB (j:Fin 4):Fin 3:=![0,2,0,1] j
def fullTriC (j:Fin 4):Fin 3:=![2,0,1,0] j
def triB :Fin 6→Fin 3:=![0,2,0,1,1,2]
def triC :Fin 6→Fin 3:=![2,0,1,0,2,1]

theorem tri_U_projective (hI:Fintype.card I≤21) (j:Fin 6):
    Projective (N.U L (triLab j)) (dyad (basisE (triC j)) (Bmat.row (triB j))):=by
  apply dyad_intersection _ _ _ (basisE_ne _) (BRow_ne _) (N.U_ne L hI _) 
  · exact N.U_C L _ _ (by fin_cases j <;>decide)
  · exact N.U_B L _ _ (by fin_cases j <;>decide)

theorem fullTri_V_projective (hI:Fintype.card I≤21) (j:Fin 4):
    Projective (N.V L (fullTriLab j)) (dyad (aColStd (fullTriA j)) (basisE (fullTriC j))):=by
  apply dyad_intersection _ _ _ (aCol_ne _) (basisE_ne _) (N.V_ne L hI _)
  · exact N.V_A L _ _ (by fin_cases j <;>decide)
  · exact N.V_C L _ _ (by fin_cases j <;>decide)

theorem fullTri_W_projective (hI:Fintype.card I≤21) (j:Fin 4):
    Projective (N.W L (fullTriLab j)) (dyad ((Tcol N.a).col (fullTriB j)) (aRowStd (fullTriA j))):=by
  apply dyad_intersection _ _ _ (TColumn_ne _ _) (aRow_ne _) (N.W_ne L hI _)
  · exact N.W_B L _ _ (by fin_cases j <;>decide)
  · exact N.W_A L _ _ (by fin_cases j <;>decide)

theorem tri4_V_projective (hI:Fintype.card I≤21):
    ∃e:K,Projective (N.V L 4) (dyad ![-e,1,-1+e] (basisE 2)):=by
  obtain ⟨v,hv⟩:=N.V_C L 4 2 (by decide)
  have hU:=tri_U_projective N L hI 0
  have hz:=N.Ccross L 4 0 2 (by decide) (by decide) (by decide)
  change Projective (N.U L 0) (dyad (basisE 2) (Bmat.row 0)) at hU
  have hz':dyad (basisE 2) (Bmat.row 0)*dyad v (basisE 2)=0:=by
    rw [←hv]
    exact projective_mul_zero_left hU hz
  have hsum:=dyad_cross_dot_zero _ _ _ _ (basisE_ne 2) (basisE_ne 2) hz'
  have hs:v 0+v 1+v 2=0:=by
    simpa [Bmat,Matrix.row,dotProduct,Fin.sum_univ_three] using hsum
  have hh:=N.mem_B L 4 1 (by decide)
  have hβ: N.T.beta (BCtest N.a 1) (L.designated 4)≠0:=by
    simpa [activeSlice,MatrixTape.beta] using hh
  have he:=gamma_dyad_eval N.T.rotate.rotate (L.designated 4)
      ((Tcol N.a).col 1) (Bmat.row 1) v (basisE 2) hv
  change N.T.beta (BCtest N.a 1) (L.designated 4)=_ at he
  rw [he] at hβ
  have hn:v 1≠0:=by
    intro hz;apply hβ
    simp [Bmat,Matrix.row,dotProduct,Fin.sum_univ_three,hz]
  obtain ⟨e,c,hc,hv'⟩:=coord_v4 v hs hn
  refine ⟨e,c,hc,?_⟩
  rw [hv,hv',dyad_smul_left]

theorem tri5_V_projective (hI:Fintype.card I≤21):
    ∃d:K,Projective (N.V L 5) (dyad ![-1,d,1-d] (basisE 1)):=by
  obtain ⟨v,hv⟩:=N.V_C L 5 1 (by decide)
  have hU:=tri_U_projective N L hI 2
  have hz:=N.Ccross L 5 2 1 (by decide) (by decide) (by decide)
  change Projective (N.U L 2) (dyad (basisE 1) (Bmat.row 0)) at hU
  have hz':dyad (basisE 1) (Bmat.row 0)*dyad v (basisE 1)=0:=by
    rw [←hv]
    exact projective_mul_zero_left hU hz
  have hsum:=dyad_cross_dot_zero _ _ _ _ (basisE_ne 1) (basisE_ne 1) hz'
  have hs:v 0+v 1+v 2=0:=by
    simpa [Bmat,Matrix.row,dotProduct,Fin.sum_univ_three] using hsum
  have hh:=N.mem_B L 5 2 (by decide)
  have hβ: N.T.beta (BCtest N.a 2) (L.designated 5)≠0:=by
    simpa [activeSlice,MatrixTape.beta] using hh
  have he:=gamma_dyad_eval N.T.rotate.rotate (L.designated 5)
      ((Tcol N.a).col 2) (Bmat.row 2) v (basisE 1) hv
  change N.T.beta (BCtest N.a 2) (L.designated 5)=_ at he
  rw [he] at hβ
  have hn:v 0≠0:=by
    intro hz;apply hβ
    simp [Bmat,Matrix.row,dotProduct,Fin.sum_univ_three,hz]
  obtain ⟨d,c,hc,hv'⟩:=coord_v5 v hs hn
  refine ⟨d,c,hc,?_⟩
  rw [hv,hv',dyad_smul_left]

theorem tri4_W_projective (hI:Fintype.card I≤21):
    ∃b:K,Projective (N.W L 4) (dyad ((Tcol N.a).col 1) ![0,-b,1]):=by
  obtain ⟨w,hw⟩:=N.W_B L 4 1 (by decide)
  have hU:=tri_U_projective N L hI 3
  have hz:=N.Bcross L 3 4 1 (by decide) (by decide) (by decide)
  change Projective (N.U L 3) (dyad (basisE 0) (Bmat.row 1)) at hU
  have hz':dyad ((Tcol N.a).col 1) w*dyad (basisE 0) (Bmat.row 1)=0:=by
    rw [←hw]
    exact projective_mul_zero_right hU hz
  have hzero:=dyad_cross_dot_zero _ _ _ _ (TColumn_ne N.a 1) (BRow_ne 1) hz'
  have hs:w 0=0:=by rwa [dotBasis_right] at hzero
  have hh:=N.mem_C L 4 2 (by decide)
  have hγ:N.T.gamma (CCtest (K:=K) 2) (L.designated 4)≠0:=by simpa [activeSlice] using hh
  have he:=gamma_dyad_eval N.T (L.designated 4) (basisE 2) (basisE 2)
    ((Tcol N.a).col 1) w hw
  change N.T.gamma (CCtest (K:=K) 2) (L.designated 4)=_ at he
  rw [he,dotBasis_left,dotBasis_left] at hγ
  have hn:w 2≠0:=fun hz=>hγ (by rw [hz,mul_zero])
  obtain ⟨b,c,hc,hw'⟩:=coord_w4 w hs hn
  refine ⟨b,c,hc,?_⟩
  rw [hw,hw',dyad_smul_right]

theorem tri5_W_projective (hI:Fintype.card I≤21):
    ∃b:K,Projective (N.W L 5) (dyad ((Tcol N.a).col 2) ![0,-1,b]):=by
  obtain ⟨w,hw⟩:=N.W_B L 5 2 (by decide)
  have hU:=tri_U_projective N L hI 1
  have hz:=N.Bcross L 1 5 2 (by decide) (by decide) (by decide)
  change Projective (N.U L 1) (dyad (basisE 0) (Bmat.row 2)) at hU
  have hz':dyad ((Tcol N.a).col 2) w*dyad (basisE 0) (Bmat.row 2)=0:=by
    rw [←hw]
    exact projective_mul_zero_right hU hz
  have hzero:=dyad_cross_dot_zero _ _ _ _ (TColumn_ne N.a 2) (BRow_ne 2) hz'
  have hs:w 0=0:=by rwa [dotBasis_right] at hzero
  have hh:=N.mem_C L 5 1 (by decide)
  have hγ:N.T.gamma (CCtest (K:=K) 1) (L.designated 5)≠0:=by simpa [activeSlice] using hh
  have he:=gamma_dyad_eval N.T (L.designated 5) (basisE 1) (basisE 1)
    ((Tcol N.a).col 2) w hw
  change N.T.gamma (CCtest (K:=K) 1) (L.designated 5)=_ at he
  rw [he,dotBasis_left,dotBasis_left] at hγ
  have hn:w 1≠0:=fun hz=>hγ (by rw [hz,mul_zero])
  obtain ⟨b,c,hc,hw'⟩:=coord_w5 w hs hn
  refine ⟨b,c,hc,?_⟩
  rw [hw,hw',dyad_smul_right]

#print axioms tri_U_projective
#print axioms fullTri_V_projective
#print axioms fullTri_W_projective
#print axioms tri4_V_projective
#print axioms tri5_V_projective
#print axioms tri4_W_projective
#print axioms tri5_W_projective
end M3Weighted233

/-! Canonical source body: Weighted233TriData -/

/-! All six shared BC positions have one simultaneous set of actual
shears. Each of the displayed factors is supported projectively,
with no inconsistent independent normalization of reciprocal terms. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns233}

structure TriData (N:Normal233 (K:=K) F) (L:Labeling233 F) where
  b:K
  c:K
  d:K
  e:K
  U:∀j:Fin 6,Projective (N.U L (triLab j)) (dyad (basisE (triC j)) (Bmat.row (triB j)))
  V:∀j:Fin 6,Projective (N.V L (triLab j))
      ((Params.mk N.a b c d e).triV j)
  W:∀j:Fin 6,Projective (N.W L (triLab j))
      ((Params.mk N.a b c d e).triW j)

def TriData.P {N:Normal233 (K:=K) F} {L:Labeling233 F} (D:TriData N L):Params K:=
  ⟨N.a,D.b,D.c,D.d,D.e⟩

theorem exists_triData (N:Normal233 (K:=K) F) (L:Labeling233 F)
    (hI:Fintype.card I≤21):Nonempty (TriData N L):=by
  obtain ⟨e,he⟩:=tri4_V_projective N L hI
  obtain ⟨d,hd⟩:=tri5_V_projective N L hI
  obtain ⟨b,hb⟩:=tri4_W_projective N L hI
  obtain ⟨c,hc⟩:=tri5_W_projective N L hI
  refine ⟨⟨b,c,d,e,tri_U_projective N L hI,?_,?_⟩⟩
  · intro j;fin_cases j
    · exact fullTri_V_projective N L hI 0
    · exact fullTri_V_projective N L hI 1
    · exact fullTri_V_projective N L hI 2
    · exact fullTri_V_projective N L hI 3
    · exact he
    · exact hd
  · intro j;fin_cases j
    · exact fullTri_W_projective N L hI 0
    · exact fullTri_W_projective N L hI 1
    · exact fullTri_W_projective N L hI 2
    · exact fullTri_W_projective N L hI 3
    · exact hb
    · exact hc

noncomputable def triDataOf (N:Normal233 (K:=K) F) (L:Labeling233 F)
    (hI:Fintype.card I≤21):TriData N L:=Classical.choice (exists_triData N L hI)
#print axioms exists_triData
#print axioms triDataOf
end M3Weighted233

/-! Canonical source body: Weighted233CrossKernel -/

/-! The two reciprocal companions determine a unique inner physical
line whenever their cross vector is nonzero. This is purely
three-dimensional elementary algebra, in every characteristic. -/
namespace M3Weighted233
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def crossVec (r s:Vec3 K):Vec3 K:=
 ![r 1*s 2-r 2*s 1,r 2*s 0-r 0*s 2,r 0*s 1-r 1*s 0]

theorem cross_kernel_pairs (v r s:Vec3 K)
    (hr:dotProduct r v=0) (hs:dotProduct s v=0):
    ∀i j:Fin 3,v i*crossVec r s j=v j*crossVec r s i:=by
  intro i j
  have hR:r 0*v 0+r 1*v 1+r 2*v 2=0:=by simpa [dotProduct,Fin.sum_univ_three] using hr
  have hS:s 0*v 0+s 1*v 1+s 2*v 2=0:=by simpa [dotProduct,Fin.sum_univ_three] using hs
  have h01:v 0*crossVec r s 1=v 1*crossVec r s 0:=by
    simp [crossVec]
    linear_combination r 2*hS-s 2*hR
  have h02:v 0*crossVec r s 2=v 2*crossVec r s 0:=by
    simp [crossVec]
    linear_combination s 1*hR-r 1*hS
  have h12:v 1*crossVec r s 2=v 2*crossVec r s 1:=by
    simp [crossVec]
    linear_combination r 0*hS-s 0*hR
  fin_cases i <;>fin_cases j <;>first|rfl|exact h01|exact h02|exact h12|exact h01.symm|exact h02.symm|exact h12.symm

def VecProjective (v w:Vec3 K):Prop:=∃c:K,c≠0∧v=c • w

theorem cross_kernel_projective (v r s:Vec3 K)
    (hv:v≠0) (hc:crossVec r s≠0) (hr:dotProduct r v=0) (hs:dotProduct s v=0):
    VecProjective v (crossVec r s):=by
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hc
  change crossVec r s j≠0 at hj
  let c:=v j/crossVec r s j
  have he:v=c • crossVec r s:=by
    funext i
    change v i=c*crossVec r s i
    apply mul_right_cancel₀ hj
    rw [cross_kernel_pairs v r s hr hs i j]
    dsimp [c]
    field_simp [hj] <;>ring
  refine ⟨c,?_,he⟩
  intro hz;apply hv
  rw [he,hz,zero_smul]

theorem cross_kernel_to_line (v r s w:Vec3 K) (c:K)
    (hc:c≠0) (hw:w≠0) (hv:v≠0)
    (hcross:crossVec r s=c • w)
    (hr:dotProduct r v=0) (hs:dotProduct s v=0):
    VecProjective v w:=by
  obtain ⟨a,ha,he⟩:=cross_kernel_projective v r s hv (by rw [hcross];exact smul_ne_zero hc hw) hr hs
  refine ⟨a*c,mul_ne_zero ha hc,?_⟩
  rw [he,hcross,smul_smul]

theorem vecProjective_dyad_left (v w r:Vec3 K) (h:VecProjective v w):
    Projective (dyad v r) (dyad w r):=by
  obtain ⟨c,hc,rfl⟩:=h
  exact ⟨c,hc,dyad_smul_left ..⟩

theorem vecProjective_dyad_right (r v w:Vec3 K) (h:VecProjective v w):
    Projective (dyad r v) (dyad r w):=by
  obtain ⟨c,hc,rfl⟩:=h
  exact ⟨c,hc,dyad_smul_right ..⟩

theorem vec_nonzero_of_left_dyad {v r:Vec3 K} (h:dyad v r≠0):v≠0:=by
  intro hz;apply h;rw [hz];simp [dyad]
theorem vec_nonzero_of_right_dyad {v r:Vec3 K} (h:dyad v r≠0):r≠0:=by
  intro hz;apply h;rw [hz];simp [dyad]

#print axioms cross_kernel_pairs
#print axioms cross_kernel_projective
#print axioms cross_kernel_to_line
end M3Weighted233

/-! Canonical source body: Weighted233SoloShape -/

/-! A solo label in an actual station has both reciprocal companions
already known projectively. Their two inner vectors determine the
remaining literal inner line; all three cyclic banks use this same
lemma. -/
namespace M3Weighted233
open M3Foundation M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem atom_left_shape {T:Tape} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (dyad a r)).card=3)
    (l i j:I) (hl:l∈activeSlice T (dyad a r)) (hi:i∈activeSlice T (dyad a r))
    (hj:j∈activeSlice T (dyad a r)) (hli:l≠i) (hlj:l≠j) (hL:T.U l≠0)
    (v w q:Vec3 K) (c:K) (hc:c≠0) (hq:q≠0) (hcross:crossVec v w=c • q)
    (hV:Projective (T.V i) (dyad v r)) (hW:Projective (T.V j) (dyad w r)):
    Projective (T.U l) (dyad a q):=by
  obtain ⟨u,hu⟩:=atom_held_left_dyad h a r ha hr h3 l hl
  have huv:u≠0:=vec_nonzero_of_right_dyad (hu ▸ hL)
  have he1:=atom_held_cross_zero h a r ha hr h3 i l hi hl hli.symm
  have he2:=atom_held_cross_zero h a r ha hr h3 j l hj hl hlj.symm
  have hz1:=projective_mul_zero_right hV he1
  have hz2:=projective_mul_zero_right hW he2
  rw [hu] at hz1 hz2
  have hd1:=dyad_cross_dot_zero a u v r ha hr hz1
  have hd2:=dyad_cross_dot_zero a u w r ha hr hz2
  rw [dotProduct_comm] at hd1 hd2
  have he:=cross_kernel_to_line u v w q c hc hq huv hcross hd1 hd2
  rw [hu]
  exact vecProjective_dyad_right a u q he

theorem atom_right_shape {T:Tape} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (dyad a r)).card=3)
    (l i j:I) (hl:l∈activeSlice T (dyad a r)) (hi:i∈activeSlice T (dyad a r))
    (hj:j∈activeSlice T (dyad a r)) (hli:l≠i) (hlj:l≠j) (hL:T.V l≠0)
    (v w q:Vec3 K) (c:K) (hc:c≠0) (hq:q≠0) (hcross:crossVec v w=c • q)
    (hV:Projective (T.U i) (dyad a v)) (hW:Projective (T.U j) (dyad a w)):
    Projective (T.V l) (dyad q r):=by
  obtain ⟨u,hu⟩:=atom_held_right_dyad h a r ha hr h3 l hl
  have huv:u≠0:=vec_nonzero_of_left_dyad (hu ▸ hL)
  have he1:=atom_held_cross_zero h a r ha hr h3 l i hl hi hli
  have he2:=atom_held_cross_zero h a r ha hr h3 l j hl hj hlj
  have hz1:=projective_mul_zero_left hV he1
  have hz2:=projective_mul_zero_left hW he2
  rw [hu] at hz1 hz2
  have hd1:=dyad_cross_dot_zero a v u r ha hr hz1
  have hd2:=dyad_cross_dot_zero a w u r ha hr hz2
  have he:=cross_kernel_to_line u v w q c hc hq huv hcross hd1 hd2
  rw [hu]
  exact vecProjective_dyad_left u q r he

#print axioms atom_left_shape
#print axioms atom_right_shape
end M3Weighted233

/-! Canonical source body: Weighted233SoloTable -/

/-! Complete literal solo factors from their two reciprocal companions.
Every cross vector is precisely the normalized vector in the old233
table. All field denominators and arbitrary four-span capacities are
absent from this coordinate extraction. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns233}
variable {N:Normal233 (K:=K) F} {L:Labeling233 F} (D:TriData N L)

def aSoloLab (j:Fin 2):Fin 14:=⟨j.val+6,by omega⟩
def bSoloLab (j:Fin 3):Fin 14:=⟨j.val+8,by omega⟩
def cSoloLab (j:Fin 3):Fin 14:=⟨j.val+11,by omega⟩
def aFirst:Fin 2→Fin 6:=![0,2]
def aSecond:Fin 2→Fin 6:=![1,3]
def bFirst:Fin 3→Fin 6:=![0,3,1]
def bSecond:Fin 3→Fin 6:=![2,4,5]
def cFirst:Fin 3→Fin 6:=![1,2,0]
def cSecond:Fin 3→Fin 6:=![3,5,4]

def aSoloVRow (a:K):Fin 2→Vec3 K:=![![-1,1,-1],![a,1,-1]]
def aSoloWCol :Fin 2→Vec3 K:=![basisE 1,-basisE 2]
def bSoloWRow :Fin 3→Vec3 K:=![-basisE 0,-basisE 1,basisE 2]
def bSoloUCol (P:Params K):Fin 3→Vec3 K:=![![-1,1,1],![1,-1,-P.b],![1,-P.c,-1]]
def cSoloURow (P:Params K):Fin 3→Vec3 K:=![basisE 2,![1-P.d,0,1],![0,1-P.e,1]]
def cSoloVCol :Fin 3→Vec3 K:=![basisE 2,![0,1,-1],![-1,0,1]]

theorem aSoloVRow_ne (a:K) (j:Fin 2):aSoloVRow a j≠0:=by
  intro h;have hh:=congrFun h (1:Fin 3)
  fin_cases j <;>simp [aSoloVRow] at hh
theorem aSoloWCol_ne (j:Fin 2):(aSoloWCol j:Vec3 K)≠0:=by
  fin_cases j <;>simp [aSoloWCol,basisE_ne]
theorem bSoloWRow_ne (j:Fin 3):(bSoloWRow j:Vec3 K)≠0:=by
  fin_cases j <;>simp [bSoloWRow,basisE_ne]
theorem bSoloUCol_ne (P:Params K) (j:Fin 3):bSoloUCol P j≠0:=by
  intro h;have hh:=congrFun h (0:Fin 3)
  fin_cases j <;>simp [bSoloUCol] at hh
theorem cSoloURow_ne (P:Params K) (j:Fin 3):cSoloURow P j≠0:=by
  intro h;have hh:=congrFun h (2:Fin 3)
  fin_cases j <;>simp [cSoloURow,basisE] at hh
theorem cSoloVCol_ne (j:Fin 3):(cSoloVCol j:Vec3 K)≠0:=by
  intro h;have hh:=congrFun h (2:Fin 3)
  fin_cases j <;>simp [cSoloVCol,basisE] at hh

theorem aSoloV_cross (a:K) (j:Fin 2):
    crossVec ((Tcol a).col (triB (aFirst j))) ((Tcol a).col (triB (aSecond j)))=aSoloVRow a j:=by
  funext i;fin_cases j <;>fin_cases i <;>simp [crossVec,Tcol,Matrix.col,triB,aFirst,aSecond,aSoloVRow]
theorem aSoloW_cross (j:Fin 2):
    crossVec (basisE (K:=K) (triC (aFirst j))) (basisE (triC (aSecond j)))=aSoloWCol j:=by
  funext i;fin_cases j <;>fin_cases i <;>simp [crossVec,basisE,triC,aFirst,aSecond,aSoloWCol]
theorem bSoloW_cross (j:Fin 3):
    crossVec (basisE (K:=K) (triC (bFirst j))) (basisE (triC (bSecond j)))=bSoloWRow j:=by
  funext i;fin_cases j <;>fin_cases i <;>simp [crossVec,basisE,triC,bFirst,bSecond,bSoloWRow]
theorem bSoloU_cross (P:Params K) (j:Fin 3):
    crossVec (P.triWRow (bFirst j)) (P.triWRow (bSecond j))=bSoloUCol P j:=by
  funext i;fin_cases j <;>fin_cases i <;>simp [crossVec,Params.triWRow,bFirst,bSecond,bSoloUCol]
theorem cSoloU_cross (P:Params K) (j:Fin 3):
    crossVec (P.triVCol (cFirst j)) (P.triVCol (cSecond j))=cSoloURow P j:=by
  funext i;fin_cases j <;>fin_cases i <;>simp [crossVec,Params.triVCol,basisE,cFirst,cSecond,cSoloURow] <;>ring
theorem cSoloV_cross (j:Fin 3):
    crossVec ((Bmat:Mat3 K).row (triB (cFirst j))) (Bmat.row (triB (cSecond j)))=cSoloVCol j:=by
  funext i;fin_cases j <;>fin_cases i <;>simp [crossVec,Bmat,Matrix.row,triB,cFirst,cSecond,cSoloVCol,basisE]

include D

theorem aSoloV_projective (hI:Fintype.card I≤21) (j:Fin 2):
    Projective (N.V L (aSoloLab j)) (dyad (aColStd j) (aSoloVRow N.a j)):=by
  have he:=atom_left_shape N.exact.rotate (aColStd j) (aRowStd j)
    (aCol_ne j) (aRow_ne j) (N.card_A j) (L.designated (aSoloLab j))
    (L.designated (triLab (aFirst j))) (L.designated (triLab (aSecond j)))
    (N.mem_A L _ j (by fin_cases j <;>decide))
    (N.mem_A L _ j (by fin_cases j <;>decide))
    (N.mem_A L _ j (by fin_cases j <;>decide))
    (fun h=>by have hh:=L.injective h; exact (show aSoloLab j≠triLab (aFirst j) from by fin_cases j <;>decide) hh)
    (fun h=>by have hh:=L.injective h; exact (show aSoloLab j≠triLab (aSecond j) from by fin_cases j <;>decide) hh)
    (N.V_ne L hI _) ((Tcol N.a).col (triB (aFirst j))) ((Tcol N.a).col (triB (aSecond j)))
    (aSoloVRow N.a j) 1 one_ne_zero (aSoloVRow_ne _ _)
    (by rw [one_smul,aSoloV_cross]) (by fin_cases j <;> exact D.W _) (by fin_cases j <;> exact D.W _)
  exact he

theorem aSoloW_projective (hI:Fintype.card I≤21) (j:Fin 2):
    Projective (N.W L (aSoloLab j)) (dyad (aSoloWCol j) (aRowStd j)):=by
  have he:=atom_right_shape N.exact.rotate (aColStd j) (aRowStd j)
    (aCol_ne j) (aRow_ne j) (N.card_A j) (L.designated (aSoloLab j))
    (L.designated (triLab (aFirst j))) (L.designated (triLab (aSecond j)))
    (N.mem_A L _ j (by fin_cases j <;>decide))
    (N.mem_A L _ j (by fin_cases j <;>decide))
    (N.mem_A L _ j (by fin_cases j <;>decide))
    (fun h=>by have hh:=L.injective h; exact (show aSoloLab j≠triLab (aFirst j) from by fin_cases j <;>decide) hh)
    (fun h=>by have hh:=L.injective h; exact (show aSoloLab j≠triLab (aSecond j) from by fin_cases j <;>decide) hh)
    (N.W_ne L hI _) (basisE (triC (aFirst j))) (basisE (triC (aSecond j)))
    (aSoloWCol j) 1 one_ne_zero (aSoloWCol_ne _) (by rw [one_smul,aSoloW_cross])
    (by fin_cases j <;> exact D.V _) (by fin_cases j <;> exact D.V _)
  exact he

theorem bSoloW_projective (hI:Fintype.card I≤21) (j:Fin 3):
    Projective (N.W L (bSoloLab j)) (dyad ((Tcol N.a).col j) (bSoloWRow j)):=by
  have he:=atom_left_shape N.exact.rotate.rotate ((Tcol N.a).col j) (Bmat.row j)
    (TColumn_ne _ _) (BRow_ne _) (N.card_B j) (L.designated (bSoloLab j))
    (L.designated (triLab (bFirst j))) (L.designated (triLab (bSecond j)))
    (N.mem_B L _ j (by fin_cases j <;>decide))
    (N.mem_B L _ j (by fin_cases j <;>decide))
    (N.mem_B L _ j (by fin_cases j <;>decide))
    (fun h=>by have hh:=L.injective h; exact (show bSoloLab j≠triLab (bFirst j) from by fin_cases j <;>decide) hh)
    (fun h=>by have hh:=L.injective h; exact (show bSoloLab j≠triLab (bSecond j) from by fin_cases j <;>decide) hh)
    (N.W_ne L hI _) (basisE (triC (bFirst j))) (basisE (triC (bSecond j)))
    (bSoloWRow j) 1 one_ne_zero (bSoloWRow_ne _) (by rw [one_smul,bSoloW_cross])
    (by fin_cases j <;> exact D.U _) (by fin_cases j <;> exact D.U _)
  exact he

theorem bSoloU_projective (hI:Fintype.card I≤21) (j:Fin 3):
    Projective (N.U L (bSoloLab j)) (dyad (bSoloUCol D.P j) (Bmat.row j)):=by
  have he:=atom_right_shape N.exact.rotate.rotate ((Tcol N.a).col j) (Bmat.row j)
    (TColumn_ne _ _) (BRow_ne _) (N.card_B j) (L.designated (bSoloLab j))
    (L.designated (triLab (bFirst j))) (L.designated (triLab (bSecond j)))
    (N.mem_B L _ j (by fin_cases j <;>decide))
    (N.mem_B L _ j (by fin_cases j <;>decide))
    (N.mem_B L _ j (by fin_cases j <;>decide))
    (fun h=>by have hh:=L.injective h; exact (show bSoloLab j≠triLab (bFirst j) from by fin_cases j <;>decide) hh)
    (fun h=>by have hh:=L.injective h; exact (show bSoloLab j≠triLab (bSecond j) from by fin_cases j <;>decide) hh)
    (N.U_ne L hI _) (D.P.triWRow (bFirst j)) (D.P.triWRow (bSecond j))
    (bSoloUCol D.P j) 1 one_ne_zero (bSoloUCol_ne _ _) (by rw [one_smul,bSoloU_cross])
    (by fin_cases j <;> exact D.W _) (by fin_cases j <;> exact D.W _)
  exact he

theorem cSoloU_projective (hI:Fintype.card I≤21) (j:Fin 3):
    Projective (N.U L (cSoloLab j)) (dyad (basisE j) (cSoloURow D.P j)):=by
  have he:=atom_left_shape N.exact (basisE j) (basisE j)
    (basisE_ne _) (basisE_ne _) (N.card_C j) (L.designated (cSoloLab j))
    (L.designated (triLab (cFirst j))) (L.designated (triLab (cSecond j)))
    (N.mem_C L _ j (by fin_cases j <;>decide))
    (N.mem_C L _ j (by fin_cases j <;>decide))
    (N.mem_C L _ j (by fin_cases j <;>decide))
    (fun h=>by have hh:=L.injective h; exact (show cSoloLab j≠triLab (cFirst j) from by fin_cases j <;>decide) hh)
    (fun h=>by have hh:=L.injective h; exact (show cSoloLab j≠triLab (cSecond j) from by fin_cases j <;>decide) hh)
    (N.U_ne L hI _) (D.P.triVCol (cFirst j)) (D.P.triVCol (cSecond j))
    (cSoloURow D.P j) 1 one_ne_zero (cSoloURow_ne _ _) (by rw [one_smul,cSoloU_cross])
    (by fin_cases j <;> exact D.V _) (by fin_cases j <;> exact D.V _)
  exact he

theorem cSoloV_projective (hI:Fintype.card I≤21) (j:Fin 3):
    Projective (N.V L (cSoloLab j)) (dyad (cSoloVCol j) (basisE j)):=by
  have he:=atom_right_shape N.exact (basisE j) (basisE j)
    (basisE_ne _) (basisE_ne _) (N.card_C j) (L.designated (cSoloLab j))
    (L.designated (triLab (cFirst j))) (L.designated (triLab (cSecond j)))
    (N.mem_C L _ j (by fin_cases j <;>decide))
    (N.mem_C L _ j (by fin_cases j <;>decide))
    (N.mem_C L _ j (by fin_cases j <;>decide))
    (fun h=>by have hh:=L.injective h; exact (show cSoloLab j≠triLab (cFirst j) from by fin_cases j <;>decide) hh)
    (fun h=>by have hh:=L.injective h; exact (show cSoloLab j≠triLab (cSecond j) from by fin_cases j <;>decide) hh)
    (N.V_ne L hI _) (Bmat.row (triB (cFirst j))) (Bmat.row (triB (cSecond j)))
    (cSoloVCol j) 1 one_ne_zero (cSoloVCol_ne _) (by rw [one_smul,cSoloV_cross])
    (by fin_cases j <;> exact D.U _) (by fin_cases j <;> exact D.U _)
  exact he

#print axioms aSoloV_projective
#print axioms aSoloW_projective
#print axioms bSoloW_projective
#print axioms bSoloU_projective
#print axioms cSoloU_projective
#print axioms cSoloV_projective
end M3Weighted233

/-! Canonical source body: Weighted233TriScales -/

/-! Exact scalar product normalization of the six shared BC terms.
The exceptional h=1,i=2 term has a^-1, not 1. This follows from
the own actual C test, with no numerical or characteristic premise. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns233} {N:Normal233 (K:=K) F} {L:Labeling233 F}
variable (D:TriData N L)

def triCoeff (P:Params K) (j:Fin 6):K:=
  dotProduct (basisE (triC j)) ((Tcol P.a).col (triB j)) *
  dotProduct (basisE (triC j)) (P.triWRow j) *
  dotProduct (Bmat.row (triB j)) (P.triVCol j)

theorem triCoeff_scale (P:Params K) (ha:P.a≠0) (j:Fin 6):
    P.triScale j*triCoeff P j=1:=by
  fin_cases j <;>simp [Params.triScale,triCoeff,triC,triB,Tcol,Bmat,Matrix.col,Matrix.row,basisE,
    Params.triWRow,Params.triVCol,dotProduct,Fin.sum_univ_three,ha] <;>field_simp [ha] <;>ring

theorem triCoeff_ne (P:Params K) (ha:P.a≠0) (j:Fin 6):triCoeff P j≠0:=by
  intro hz;have he:=triCoeff_scale P ha j;rw [hz,mul_zero] at he;exact zero_ne_one he

theorem tri_scalar_product (j:Fin 6) (la mu nu:K)
    (hu:N.U L (triLab j)=la • dyad (basisE (triC j)) (Bmat.row (triB j)))
    (hv:N.V L (triLab j)=mu • D.P.triV j)
    (hw:N.W L (triLab j)=nu • D.P.triW j):
    la*mu*nu=D.P.triScale j:=by
  let i:=triC j
  let h:=triB j
  have hn:=N.Cown L (triLab j) i (by fin_cases j <;>decide)
  have hw':N.W L (triLab j)=dyad (nu • (Tcol N.a).col h) (D.P.triWRow j):=by
    rw [hw,dyad_smul_left]
    rfl
  have hγ:=gamma_dyad_eval N.T (L.designated (triLab j)) (basisE i) (basisE i)
    (nu • (Tcol N.a).col h) (D.P.triWRow j) hw'
  change N.T.gamma (CCtest (K:=K) i) (L.designated (triLab j))=_ at hγ
  rw [dotProduct_smul] at hγ
  change _=nu*dotProduct (basisE i) ((Tcol N.a).col h)*dotProduct (basisE i) (D.P.triWRow j) at hγ
  change N.T.gamma (CCtest (K:=K) i) (L.designated (triLab j)) •
    (N.U L (triLab j)*N.V L (triLab j))=CCtest i at hn
  rw [hγ,hu,hv,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul] at hn
  change _ • (dyad (basisE i) (Bmat.row h)*dyad (D.P.triVCol j) (basisE i))=dyad (basisE i) (basisE i) at hn
  rw [dyad_mul,smul_smul] at hn
  have he:=congrFun (congrFun hn i) i
  simp [dyad,Matrix.vecMulVec_apply,basisE,smul_eq_mul] at he
  have hval:(la*mu*nu)*triCoeff D.P j=1:=by
    unfold triCoeff
    rw [show D.P.a=N.a from rfl]
    dsimp [i,h] at he
    linear_combination he
  apply mul_right_cancel₀ (triCoeff_ne D.P N.aNZ j)
  rw [hval,triCoeff_scale D.P N.aNZ j]

structure TermScale (K:Type*) [Field K] where
  u:K
  v:K
  w:K
  unit:u*v*w=1

def identityScale :TermScale K:=⟨1,1,1,by simp⟩
theorem TermScale.uNZ (S:TermScale K):S.u≠0:=by intro hz;have he:=S.unit;rw [hz,zero_mul,zero_mul] at he;exact zero_ne_one he
theorem TermScale.vNZ (S:TermScale K):S.v≠0:=by intro hz;have he:=S.unit;rw [hz,mul_zero,zero_mul] at he;exact zero_ne_one he
theorem TermScale.wNZ (S:TermScale K):S.w≠0:=by intro hz;have he:=S.unit;rw [hz,mul_zero] at he;exact zero_ne_one he

theorem tri_can_scale (j:Fin 6):
    ∃s:TermScale K,s.u • N.U L (triLab j)=D.P.triU j ∧
      s.v • N.V L (triLab j)=D.P.triV j ∧ s.w • N.W L (triLab j)=D.P.triW j:=by
  obtain ⟨la,hla,hu⟩:=D.U j
  obtain ⟨mu,hmu,hv⟩:=D.V j
  obtain ⟨nu,hnu,hw⟩:=D.W j
  let s:TermScale K:=⟨mu*nu,mu⁻¹,nu⁻¹,by field_simp [hmu,hnu] <;>ring⟩
  have he:=tri_scalar_product D j la mu nu hu hv hw
  refine ⟨s,?_,?_,?_⟩
  · change (mu*nu) • N.U L (triLab j)=_
    rw [hu,smul_smul]
    have hnula:mu*nu*la=D.P.triScale j:=by rw [←he] <;>ring
    rw [hnula]
    rfl
  · change mu⁻¹ • N.V L (triLab j)=_
    rw [hv,smul_smul,inv_mul_cancel₀ hmu,one_smul] <;>rfl
  · change nu⁻¹ • N.W L (triLab j)=_
    rw [hw,smul_smul,inv_mul_cancel₀ hnu,one_smul] <;>rfl

#print axioms triCoeff_scale
#print axioms tri_scalar_product
#print axioms tri_can_scale
end M3Weighted233

/-! Canonical source body: Weighted233SoloScales -/

/-! The two fixed factors of each solo term may be normalized using
inverse projective scalars, with the remaining factor absorbing their
product. This is an exact per-term scaling, not an additional constraint. -/
namespace M3Weighted233
open M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns233} {N:Normal233 (K:=K) F} {L:Labeling233 F}
variable (D:TriData N L)

theorem aSoloV_form (P:Params K) (j:Fin 2):
    dyad (aColStd j) (aSoloVRow P.a j)=P.oldA_V j:=by
  ext i s;fin_cases j <;>fin_cases i <;>fin_cases s <;>
    simp [dyad,Matrix.vecMulVec_apply,aColStd,liftA,basisE,aSoloVRow,Params.oldA_V]
theorem aSoloW_form (P:Params K) (j:Fin 2):
    dyad (aSoloWCol j) (aRowStd j)=P.oldA_W j:=by
  ext i s;fin_cases j <;>fin_cases i <;>fin_cases s <;>
    simp [dyad,Matrix.vecMulVec_apply,aSoloWCol,basisE,aRowStd,Params.oldA_W]
theorem bSoloU_form (P:Params K) (j:Fin 3):
    dyad (bSoloUCol P j) (Bmat.row j)=P.bSoloU j:=by
  ext i s;fin_cases j <;>fin_cases i <;>fin_cases s <;>
    simp [dyad,Matrix.vecMulVec_apply,bSoloUCol,Bmat,Matrix.row,basisE,Params.bSoloU]
theorem bSoloW_form (P:Params K) (j:Fin 3):
    dyad ((Tcol P.a).col j) (bSoloWRow j)=P.bSoloW j:=by
  ext i s;fin_cases j <;>fin_cases i <;>fin_cases s <;>
    simp [dyad,Matrix.vecMulVec_apply,bSoloWRow,Tcol,Matrix.col,basisE,Params.bSoloW]
theorem cSoloU_form (P:Params K) (j:Fin 3):
    dyad (basisE j) (cSoloURow P j)=P.cSoloU j:=by
  ext i s;fin_cases j <;>fin_cases i <;>fin_cases s <;>
    simp [dyad,Matrix.vecMulVec_apply,cSoloURow,basisE,Params.cSoloU]
theorem cSoloV_form (P:Params K) (j:Fin 3):
    dyad (cSoloVCol j) (basisE j)=P.cSoloV j:=by
  ext i s;fin_cases j <;>fin_cases i <;>fin_cases s <;>
    simp [dyad,Matrix.vecMulVec_apply,cSoloVCol,basisE,Params.cSoloV]

theorem aSolo_can_scale (hI:Fintype.card I≤21) (j:Fin 2):
    ∃s:TermScale K,s.v • N.V L (aSoloLab j)=D.P.oldA_V j ∧
      s.w • N.W L (aSoloLab j)=D.P.oldA_W j:=by
  obtain ⟨mu,hmu,hV⟩:=aSoloV_projective D hI j
  obtain ⟨nu,hnu,hW⟩:=aSoloW_projective D hI j
  refine ⟨⟨mu*nu,mu⁻¹,nu⁻¹,by field_simp [hmu,hnu] <;>ring⟩,?_,?_⟩
  · change mu⁻¹ • N.V L (aSoloLab j)=_
    rw [hV,smul_smul,inv_mul_cancel₀ hmu,one_smul]
    exact aSoloV_form D.P j
  · change nu⁻¹ • N.W L (aSoloLab j)=_
    rw [hW,smul_smul,inv_mul_cancel₀ hnu,one_smul,aSoloW_form D.P]

theorem bSolo_can_scale (hI:Fintype.card I≤21) (j:Fin 3):
    ∃s:TermScale K,s.u • N.U L (bSoloLab j)=D.P.bSoloU j ∧
      s.w • N.W L (bSoloLab j)=D.P.bSoloW j:=by
  obtain ⟨la,hla,hU⟩:=bSoloU_projective D hI j
  obtain ⟨nu,hnu,hW⟩:=bSoloW_projective D hI j
  refine ⟨⟨la⁻¹,la*nu,nu⁻¹,by field_simp [hla,hnu] <;>ring⟩,?_,?_⟩
  · change la⁻¹ • N.U L (bSoloLab j)=_
    rw [hU,smul_smul,inv_mul_cancel₀ hla,one_smul,bSoloU_form D.P]
  · change nu⁻¹ • N.W L (bSoloLab j)=_
    rw [hW,smul_smul,inv_mul_cancel₀ hnu,one_smul]
    exact bSoloW_form D.P j

theorem cSolo_can_scale (hI:Fintype.card I≤21) (j:Fin 3):
    ∃s:TermScale K,s.u • N.U L (cSoloLab j)=D.P.cSoloU j ∧
      s.v • N.V L (cSoloLab j)=D.P.cSoloV j:=by
  obtain ⟨la,hla,hU⟩:=cSoloU_projective D hI j
  obtain ⟨mu,hmu,hV⟩:=cSoloV_projective D hI j
  refine ⟨⟨la⁻¹,mu⁻¹,la*mu,by field_simp [hla,hmu] <;>ring⟩,?_,?_⟩
  · change la⁻¹ • N.U L (cSoloLab j)=_
    rw [hU,smul_smul,inv_mul_cancel₀ hla,one_smul,cSoloU_form D.P]
  · change mu⁻¹ • N.V L (cSoloLab j)=_
    rw [hV,smul_smul,inv_mul_cancel₀ hmu,one_smul,cSoloV_form D.P]

#print axioms aSolo_can_scale
#print axioms bSolo_can_scale
#print axioms cSolo_can_scale
end M3Weighted233
