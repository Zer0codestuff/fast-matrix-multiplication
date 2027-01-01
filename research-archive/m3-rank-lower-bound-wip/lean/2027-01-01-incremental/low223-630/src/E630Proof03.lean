import E630Proof02
import ChartCrossScales730
import ChartScales627


/- Exact body of CrossScales630.lean; imports hoisted. -/
/-! Pairwise literal dyad geometry of the 630 assigned support. SOURCE DRAFT. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure CrossScales630 {T:Tape730 (K:=K)} {D:AxisNormalized630 T} (F:Frames630 T D):Prop where
  A0b0 : VecScale730 (F.A0.b 0) vec1
  A0b1 : VecScale730 (F.A0.b 1) vec0
  A0d0 : VecScale730 (F.A0.d 0) vec1
  A1b0 : VecScale730 (F.A1.b 0) vecJ
  A1b1 : VecScale730 (F.A1.b 1) vec1
  A1d0 : VecScale730 (F.A1.d 0) vec0
  B0b0 : VecScale730 (F.B0.b 0) p1_630
  B0d0 : VecScale730 (F.B0.d 0) vec0
  B0d1 : VecScale730 (F.B0.d 1) vec2
  B1b0 : VecScale730 (F.B1.b 0) p0_630
  B1d0 : VecScale730 (F.B1.d 0) vec1
  B1d1 : VecScale730 (F.B1.d 1) vec0
  C0b0 : VecScale730 (F.C0.b 0) vec1
  C0b1 : VecScale730 (F.C0.b 1) vec0
  C0d0 : VecScale730 (F.C0.d 0) vec1
  C1b0 : VecScale730 (F.C1.b 0) vec0
  C1d0 : VecScale730 (F.C1.d 0) vec0
  C1d1 : VecScale730 (F.C1.d 1) vec1
  C2b0 : VecScale730 (F.C2.b 0) vec1
  C2d1 : VecScale730 (F.C2.d 1) vec0

theorem crossScales630 {T:Tape730 (K:=K)} {D:AxisNormalized630 T} (F:Frames630 T D):CrossScales630 F:=by
  have hW0:=held_intersection730 (T.W 0) _ _ _ _ (F.A0.dNZ 0) p0_ne630
    frame_vec1_ne730 (F.B1.bNZ 0) (F.A0.hV 0) (F.B1.hU 0)
  have hV0:=held_intersection730 (T.V 0) _ _ _ _ frame_vec0_ne730 (F.A0.bNZ 0)
    (F.C1.dNZ 0) frame_vec1_ne730 (F.A0.hU 0) (F.C1.hV 0)
  have hV5:=held_intersection730 (T.V 5) _ _ _ _ frame_vec0_ne730 (F.A0.bNZ 1)
    (F.C2.dNZ 1) frame_vec0_ne730 (F.A0.hU 1) (F.C2.hV 1)
  have hW1:=held_intersection730 (T.W 1) _ _ _ _ (F.A1.dNZ 0) p1_ne730
    frame_vec0_ne730 (F.B0.bNZ 0) (F.A1.hV 0) (F.B0.hU 0)
  have hV1:=held_intersection730 (T.V 1) _ _ _ _ frame_vec1_ne730 (F.A1.bNZ 0)
    (F.C0.dNZ 0) vecJ_ne730 (F.A1.hU 0) (F.C0.hV 0)
  have hV4:=held_intersection730 (T.V 4) _ _ _ _ frame_vec1_ne730 (F.A1.bNZ 1)
    (F.C1.dNZ 1) frame_vec1_ne730 (F.A1.hU 1) (F.C1.hV 1)
  have hU1:=held_intersection730 (T.U 1) _ _ _ _ (F.B0.dNZ 0) frame_vec1_ne730
    frame_vec0_ne730 (F.C0.bNZ 0) (F.B0.hV 0) (F.C0.hU 0)
  have hU2:=held_intersection730 (T.U 2) _ _ _ _ (F.B0.dNZ 1) frame_vec1_ne730
    frame_vec2_ne730 (F.C2.bNZ 0) (F.B0.hV 1) (F.C2.hU 0)
  have hU0:=held_intersection730 (T.U 0) _ _ _ _ (F.B1.dNZ 0) frame_vec0_ne730
    frame_vec1_ne730 (F.C1.bNZ 0) (F.B1.hV 0) (F.C1.hU 0)
  have hU3:=held_intersection730 (T.U 3) _ _ _ _ (F.B1.dNZ 1) frame_vec0_ne730
    frame_vec0_ne730 (F.C0.bNZ 1) (F.B1.hV 1) (F.C0.hU 1)
  exact ⟨hV0.2,hV5.2,hW0.1,hV1.2,hV4.2,hW1.1,hW1.2.symm,hU1.1,hU2.1,hW0.2.symm,
    hU0.1,hU3.1,hU1.2.symm,hU3.2.symm,hV1.1.symm,hU0.2.symm,hV0.1.symm,hV4.1.symm,
    hU2.2.symm,hV5.1.symm⟩

#print axioms crossScales630
end M3Low630

/- Exact body of AxisCorner630.lean; imports hoisted. -/
/-! One-parameter reciprocal corner with two known coordinate rows.
The same chart normalizes A0 and C0; swap row/column and coordinates for C1.
SOURCE DRAFT, not a compiled theorem. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure AxisCorner630 (b d:Fin 3→Vec3 K) where
  x:K
  b2:VecScale730 (b 2) ![x,0,1]
  d1:VecScale730 (d 1) ![1,0,-x]
  d2:VecScale730 (d 2) vec2

theorem axis_corner630 (b d:Fin 3→Vec3 K)
    (hb:∀i,b i≠0) (hd:∀i,d i≠0)
    (hcross:∀i j,i≠j→dotProduct (d i) (b j)=0)
    (hown:∀i,dotProduct (d i) (b i)≠0)
    (hb0:VecScale730 (b 0) vec1) (hb1:VecScale730 (b 1) vec0)
    (hd0:VecScale730 (d 0) vec1):Nonempty (AxisCorner630 b d):=by
  have hd20:(d 2) 0=0:=by
    have hh:=hb1.dot_zero_right.mp (hcross 2 1 (by decide))
    rwa [dotProduct_comm,dot_vec0_730] at hh
  have hd21:(d 2) 1=0:=by
    have hh:=hb0.dot_zero_right.mp (hcross 2 0 (by decide))
    rwa [dotProduct_comm,dot_vec1_730] at hh
  have d2:=scale_vec2_730 (d 2) (hd 2) hd20 hd21
  let v:=b 2
  have hv1:v 1=0:=by
    have hh:=hd0.dot_zero_left.mp (hcross 0 2 (by decide))
    rwa [dot_vec1_730] at hh
  have hv2:v 2≠0:=by
    intro hz;apply hown 2
    exact d2.dot_zero_left.mpr (by rw [dot_vec2_730];exact hz)
  let x:=v 0/v 2
  have b2:VecScale730 v ![x,0,1]:=by
    refine ⟨v 2,hv2,?_⟩
    funext j;fin_cases j <;> simp [hv1,x,hv2,mul_comm,mul_div_cancel₀]
  let w:=d 1
  have hw1:w 1=0:=by
    have hh:=hb0.dot_zero_right.mp (hcross 1 0 (by decide))
    rwa [dotProduct_comm,dot_vec1_730] at hh
  have hw0:w 0≠0:=by
    intro hz;apply hown 1
    exact hb1.dot_zero_right.mpr (by rw [dotProduct_comm,dot_vec0_730];exact hz)
  have hw2:w 2= -x*w 0:=by
    have hh:=b2.dot_zero_right.mp (hcross 1 2 (by decide))
    have hh':w 0*x+w 2=0:=by simpa [dotProduct,Fin.sum_univ_three,w] using hh
    linear_combination hh'
  have d1:VecScale730 w ![1,0,-x]:=by
    refine ⟨w 0,hw0,?_⟩
    funext j;fin_cases j <;> simp [hw1,hw2,mul_comm]
  exact ⟨⟨x,b2,d1,d2⟩⟩

#print axioms axis_corner630
end M3Low630

/- Exact body of ChartScales630.lean; imports hoisted. -/
/-! Complete projective reciprocal coordinates of all held 630 factors.
Reuses actual 627 reciprocal charts by explicit coordinate permutation. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure ChartScales630 {T:Tape730 (K:=K)} {D:AxisNormalized630 T} (F:Frames630 T D) where
  z1:K
  z2:K
  z3:K
  z4:K
  z5:K
  z6:K
  z7:K
  z8:K
  z9:K
  A0b2:VecScale730 (F.A0.b 2) ![z1,0,1]
  A0d1:VecScale730 (F.A0.d 1) ![1,0,-z1]
  A0d2:VecScale730 (F.A0.d 2) vec2
  A1b2:VecScale730 (F.A1.b 2) ![0,z2,1]
  A1d1:VecScale730 (F.A1.d 1) ![z2-1,1,-z2]
  A1d2:VecScale730 (F.A1.d 2) ![-1,0,1]
  B0b1:VecScale730 (F.B0.b 1) ![0,-z3,1]
  B0b2:VecScale730 (F.B0.b 2) vec1
  B0d2:VecScale730 (F.B0.d 2) ![-1,1,z3]
  B1b1:VecScale730 (F.B1.b 1) ![1,0,-z4]
  B1b2:VecScale730 (F.B1.b 2) vec2
  B1d2:VecScale730 (F.B1.d 2) ![z4,-1,1]
  C0b2:VecScale730 (F.C0.b 2) ![z5,0,1]
  C0d1:VecScale730 (F.C0.d 1) ![1,0,-z5]
  C0d2:VecScale730 (F.C0.d 2) vec2
  C1b1:VecScale730 (F.C1.b 1) ![0,1,-z6]
  C1b2:VecScale730 (F.C1.b 2) vec2
  C1d2:VecScale730 (F.C1.d 2) ![0,z6,1]
  C2b1:VecScale730 (F.C2.b 1) ![1,z7*z9-z8,-z7]
  C2b2:VecScale730 (F.C2.b 2) ![0,-z9,1]
  C2d0:VecScale730 (F.C2.d 0) ![z8,1,z9]
  C2d2:VecScale730 (F.C2.d 2) ![z7,0,1]

theorem chartScales630_exists {T:Tape730 (K:=K)} {D:AxisNormalized630 T}
    (F:Frames630 T D) (G:CrossScales630 F):Nonempty (ChartScales630 F):=by
  obtain ⟨A0⟩:=axis_corner630 _ _ F.A0.bNZ F.A0.dNZ F.A0.cross F.A0.own
    G.A0b0 G.A0b1 G.A0d0
  obtain ⟨A1⟩:=reciprocal_Acorner627 _ _ F.A1.bNZ F.A1.dNZ F.A1.cross F.A1.own
    G.A1b0 G.A1b1 G.A1d0
  obtain ⟨B0⟩:=reciprocal_Bcorner627 (fun i=>swap12Vec627 (F.B0.b i))
    (fun i=>swap12Vec627 (F.B0.d i)) (fun i=>swap12_nonzero627 (F.B0.bNZ i))
    (fun i=>swap12_nonzero627 (F.B0.dNZ i))
    (fun i j hij=>by rw [swap12_dot627];exact F.B0.cross i j hij)
    (fun i=>by rw [swap12_dot627];exact F.B0.own i)
    (swap12_scale627 G.B0b0) (swap12_scale627 G.B0d0) (swap12_scale627 G.B0d1)
  obtain ⟨B1⟩:=reciprocal_Bcorner627 (fun i=>swap01Vec627 (F.B1.b i))
    (fun i=>swap01Vec627 (F.B1.d i)) (fun i=>swap01_nonzero627 (F.B1.bNZ i))
    (fun i=>swap01_nonzero627 (F.B1.dNZ i))
    (fun i j hij=>by rw [swap01_dot627];exact F.B1.cross i j hij)
    (fun i=>by rw [swap01_dot627];exact F.B1.own i)
    (swap01_scale627 G.B1b0) (swap01_scale627 G.B1d0) (swap01_scale627 G.B1d1)
  obtain ⟨C0⟩:=axis_corner630 _ _ F.C0.bNZ F.C0.dNZ F.C0.cross F.C0.own
    G.C0b0 G.C0b1 G.C0d0
  obtain ⟨C1⟩:=axis_corner630 (fun i=>swap01Vec627 (F.C1.d i))
    (fun i=>swap01Vec627 (F.C1.b i)) (fun i=>swap01_nonzero627 (F.C1.dNZ i))
    (fun i=>swap01_nonzero627 (F.C1.bNZ i))
    (fun i j hij=>by rw [swap01_dot627,dotProduct_comm];exact F.C1.cross j i hij.symm)
    (fun i=>by rw [swap01_dot627,dotProduct_comm];exact F.C1.own i)
    (swap01_scale627 G.C1d0) (swap01_scale627 G.C1d1) (swap01_scale627 G.C1b0)
  obtain ⟨C2⟩:=reciprocal_corner627 (fun i=>swap01Vec627 (F.C2.b i))
    (fun i=>swap01Vec627 (F.C2.d i))
    (fun i j hij=>by rw [swap01_dot627];exact F.C2.cross i j hij)
    (fun i=>by rw [swap01_dot627];exact F.C2.own i)
    (swap01_scale627 G.C2b0) (swap01_scale627 G.C2d1)
  refine ⟨⟨A0.x,A1.x,B0.x,B1.x,C0.x,C1.x,C2.x,C2.y,C2.z,
    A0.b2,A0.d1,A0.d2,A1.b2,A1.d1,A1.d2,?_,?_,?_,?_,?_,?_,C0.b2,C0.d1,C0.d2,
    ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have h:=swap12_scale627 B0.b1
    rw [swap12_invol627] at h
    simpa [swap12Vec627,vec2,vec1] using h
  · have h:=swap12_scale627 B0.b2
    rw [swap12_invol627] at h
    simpa [swap12Vec627,vec2,vec1] using h
  · have h:=swap12_scale627 B0.d2
    rw [swap12_invol627] at h
    simpa [swap12Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 B1.b1
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 B1.b2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 B1.d2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C1.d1
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C1.d2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C1.b2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C2.b1
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C2.b2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C2.d0
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C2.d2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h

#print axioms chartScales630_exists
end M3Low630

/- Exact body of ProjectiveChart630.lean; imports hoisted. -/
/-! Full projective 630 table derived from literal actual atom supports. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure Params630 (K:Type*) where
  z1:K
  z2:K
  z3:K
  z4:K
  z5:K
  z6:K
  z7:K
  z8:K
  z9:K

def Utable630 (P:Params630 K) (j:Fin 21):M3Low223.Mat3 (K:=K):=
  match j.val with
  | 0=>Matrix.vecMulVec vec1 vec0
  | 1=>Matrix.vecMulVec vec0 vec1
  | 2=>Matrix.vecMulVec vec2 vec1
  | 3=>Matrix.vecMulVec vec0 vec0
  | 4=>Matrix.vecMulVec vec1 ![0,1,-P.z6]
  | 5=>Matrix.vecMulVec vec2 ![1,P.z7*P.z9-P.z8,-P.z7]
  | 8=>Matrix.vecMulVec ![-1,1,P.z3] vec1
  | 9=>Matrix.vecMulVec ![P.z4,-1,1] vec0
  | 10=>Matrix.vecMulVec vec0 ![P.z5,0,1]
  | 11=>Matrix.vecMulVec vec1 vec2
  | 12=>Matrix.vecMulVec vec2 ![0,-P.z9,1]
  | _=>0

def knownU630:Finset (Fin 21):={0,1,2,3,4,5,8,9,10,11,12}

def Vtable630 (P:Params630 K) (j:Fin 21):M3Low223.Mat3 (K:=K):=
  match j.val with
  | 0=>Matrix.vecMulVec vec0 vec1
  | 1=>Matrix.vecMulVec vec1 vecJ
  | 2=>Matrix.vecMulVec ![P.z8,1,P.z9] vec0
  | 3=>Matrix.vecMulVec ![1,0,-P.z5] vecJ
  | 4=>Matrix.vecMulVec vec1 vec1
  | 5=>Matrix.vecMulVec vec0 vec0
  | 6=>Matrix.vecMulVec vec0 ![P.z1,0,1]
  | 7=>Matrix.vecMulVec vec1 ![0,P.z2,1]
  | 10=>Matrix.vecMulVec vec2 vecJ
  | 11=>Matrix.vecMulVec ![0,P.z6,1] vec1
  | 12=>Matrix.vecMulVec ![P.z7,0,1] vec0
  | _=>0

def knownV630:Finset (Fin 21):={0,1,2,3,4,5,6,7,10,11,12}

def Wtable630 (P:Params630 K) (j:Fin 21):M3Low223.Mat3 (K:=K):=
  match j.val with
  | 0=>Matrix.vecMulVec vec1 p0_630
  | 1=>Matrix.vecMulVec vec0 p1_630
  | 2=>Matrix.vecMulVec vec0 ![0,-P.z3,1]
  | 3=>Matrix.vecMulVec vec1 ![1,0,-P.z4]
  | 4=>Matrix.vecMulVec ![P.z2-1,1,-P.z2] p1_630
  | 5=>Matrix.vecMulVec ![1,0,-P.z1] p0_630
  | 6=>Matrix.vecMulVec vec2 p0_630
  | 7=>Matrix.vecMulVec ![-1,0,1] p1_630
  | 8=>Matrix.vecMulVec vec0 vec1
  | 9=>Matrix.vecMulVec vec1 vec2
  | _=>0

def knownW630:Finset (Fin 21):={0,1,2,3,4,5,6,7,8,9}

structure ProjectiveChart630 (T:Tape730 (K:=K)) where
  p:Params630 K
  exact:T.BrentExact
  stations:Station630 T
  U:∀j∈knownU630,∃k:K,k≠0∧T.U j=k•Utable630 p j
  V:∀j∈knownV630,∃k:K,k≠0∧T.V j=k•Vtable630 p j
  W:∀j∈knownW630,∃k:K,k≠0∧T.W j=k•Wtable630 p j

theorem projective_chart630 {T:Tape730 (K:=K)} (D:AxisNormalized630 T):
    Nonempty (ProjectiveChart630 T):=by
  classical
  obtain ⟨F⟩:=frames630_exists D
  have G:=crossScales630 F
  obtain ⟨S⟩:=chartScales630_exists F G
  let P:Params630 K:=⟨S.z1,S.z2,S.z3,S.z4,S.z5,S.z6,S.z7,S.z8,S.z9⟩
  refine ⟨⟨P,D.exact,D.stations,?_,?_,?_⟩⟩
  · intro j hj
    have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=8∨j=9∨j=10∨j=11∨j=12:=by
      simpa [knownU630] using hj
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have he:T.U 0=Matrix.vecMulVec vec1 (F.C1.b 0):=F.C1.hU 0
      rw [he];exact G.C1b0.outer_right
    · have he:T.U 1=Matrix.vecMulVec vec0 (F.C0.b 0):=F.C0.hU 0
      rw [he];exact G.C0b0.outer_right
    · have he:T.U 2=Matrix.vecMulVec vec2 (F.C2.b 0):=F.C2.hU 0
      rw [he];exact G.C2b0.outer_right
    · have he:T.U 3=Matrix.vecMulVec vec0 (F.C0.b 1):=F.C0.hU 1
      rw [he];exact G.C0b1.outer_right
    · have he:T.U 4=Matrix.vecMulVec vec1 (F.C1.b 1):=F.C1.hU 1
      rw [he];exact S.C1b1.outer_right
    · have he:T.U 5=Matrix.vecMulVec vec2 (F.C2.b 1):=F.C2.hU 1
      rw [he];exact S.C2b1.outer_right
    · have he:T.U 8=Matrix.vecMulVec (F.B0.d 2) vec1:=F.B0.hV 2
      rw [he];exact S.B0d2.outer_left
    · have he:T.U 9=Matrix.vecMulVec (F.B1.d 2) vec0:=F.B1.hV 2
      rw [he];exact S.B1d2.outer_left
    · have he:T.U 10=Matrix.vecMulVec vec0 (F.C0.b 2):=F.C0.hU 2
      rw [he];exact S.C0b2.outer_right
    · have he:T.U 11=Matrix.vecMulVec vec1 (F.C1.b 2):=F.C1.hU 2
      rw [he];exact S.C1b2.outer_right
    · have he:T.U 12=Matrix.vecMulVec vec2 (F.C2.b 2):=F.C2.hU 2
      rw [he];exact S.C2b2.outer_right
  · intro j hj
    have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=10∨j=11∨j=12:=by
      simpa [knownV630] using hj
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have he:T.V 0=Matrix.vecMulVec vec0 (F.A0.b 0):=F.A0.hU 0
      rw [he];exact G.A0b0.outer_right
    · have he:T.V 1=Matrix.vecMulVec vec1 (F.A1.b 0):=F.A1.hU 0
      rw [he];exact G.A1b0.outer_right
    · have he:T.V 2=Matrix.vecMulVec (F.C2.d 0) vec0:=F.C2.hV 0
      rw [he];exact S.C2d0.outer_left
    · have he:T.V 3=Matrix.vecMulVec (F.C0.d 1) vecJ:=F.C0.hV 1
      rw [he];exact S.C0d1.outer_left
    · have he:T.V 4=Matrix.vecMulVec vec1 (F.A1.b 1):=F.A1.hU 1
      rw [he];exact G.A1b1.outer_right
    · have he:T.V 5=Matrix.vecMulVec vec0 (F.A0.b 1):=F.A0.hU 1
      rw [he];exact G.A0b1.outer_right
    · have he:T.V 6=Matrix.vecMulVec vec0 (F.A0.b 2):=F.A0.hU 2
      rw [he];exact S.A0b2.outer_right
    · have he:T.V 7=Matrix.vecMulVec vec1 (F.A1.b 2):=F.A1.hU 2
      rw [he];exact S.A1b2.outer_right
    · have he:T.V 10=Matrix.vecMulVec (F.C0.d 2) vecJ:=F.C0.hV 2
      rw [he];exact S.C0d2.outer_left
    · have he:T.V 11=Matrix.vecMulVec (F.C1.d 2) vec1:=F.C1.hV 2
      rw [he];exact S.C1d2.outer_left
    · have he:T.V 12=Matrix.vecMulVec (F.C2.d 2) vec0:=F.C2.hV 2
      rw [he];exact S.C2d2.outer_left
  · intro j hj
    have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8∨j=9:=by
      simpa [knownW630] using hj
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have he:T.W 0=Matrix.vecMulVec (F.A0.d 0) p0_630:=F.A0.hV 0
      rw [he];exact G.A0d0.outer_left
    · have he:T.W 1=Matrix.vecMulVec (F.A1.d 0) p1_630:=F.A1.hV 0
      rw [he];exact G.A1d0.outer_left
    · have he:T.W 2=Matrix.vecMulVec vec0 (F.B0.b 1):=F.B0.hU 1
      rw [he];exact S.B0b1.outer_right
    · have he:T.W 3=Matrix.vecMulVec vec1 (F.B1.b 1):=F.B1.hU 1
      rw [he];exact S.B1b1.outer_right
    · have he:T.W 4=Matrix.vecMulVec (F.A1.d 1) p1_630:=F.A1.hV 1
      rw [he];exact S.A1d1.outer_left
    · have he:T.W 5=Matrix.vecMulVec (F.A0.d 1) p0_630:=F.A0.hV 1
      rw [he];exact S.A0d1.outer_left
    · have he:T.W 6=Matrix.vecMulVec (F.A0.d 2) p0_630:=F.A0.hV 2
      rw [he];exact S.A0d2.outer_left
    · have he:T.W 7=Matrix.vecMulVec (F.A1.d 2) p1_630:=F.A1.hV 2
      rw [he];exact S.A1d2.outer_left
    · have he:T.W 8=Matrix.vecMulVec vec0 (F.B0.b 2):=F.B0.hU 2
      rw [he];exact S.B0b2.outer_right
    · have he:T.W 9=Matrix.vecMulVec vec1 (F.B1.b 2):=F.B1.hU 2
      rw [he];exact S.B1b2.outer_right

#print axioms projective_chart630
end M3Low630
