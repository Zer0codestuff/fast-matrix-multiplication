import ChartScales627
/-! Full projective 627 table derived from literal actual atom supports. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure Params627 (K:Type*) where
  z1:K
  z2:K
  z3:K
  z4:K
  z5:K
  z6:K
  z7:K
  z8:K
  z9:K
  z10:K

def Utable627 (P:Params627 K) (j:Fin 21):M3Low223.Mat3 (K:=K):=
  match j.val with
  | 0=>Matrix.vecMulVec vec0 vec0
  | 1=>Matrix.vecMulVec vec0 vec1
  | 2=>Matrix.vecMulVec vec2 vec1
  | 3=>Matrix.vecMulVec vec1 vec0
  | 4=>Matrix.vecMulVec vec1 ![P.z5*P.z7-P.z6,1,-P.z5]
  | 5=>Matrix.vecMulVec vec2 ![1,P.z8*P.z10-P.z9,-P.z8]
  | 8=>Matrix.vecMulVec ![-1,1,P.z3] vec1
  | 9=>Matrix.vecMulVec ![-1,P.z4,1] vec0
  | 10=>Matrix.vecMulVec vec0 vec2
  | 11=>Matrix.vecMulVec vec1 ![-P.z7,0,1]
  | 12=>Matrix.vecMulVec vec2 ![0,-P.z10,1]
  | _=>0

def knownU627:Finset (Fin 21):={0,1,2,3,4,5,8,9,10,11,12}

def Vtable627 (P:Params627 K) (j:Fin 21):M3Low223.Mat3 (K:=K):=
  match j.val with
  | 0=>Matrix.vecMulVec vec0 vecJ
  | 1=>Matrix.vecMulVec vec1 vecJ
  | 2=>Matrix.vecMulVec ![P.z9,1,P.z10] vec0
  | 3=>Matrix.vecMulVec ![1,P.z6,P.z7] vec1
  | 4=>Matrix.vecMulVec vec1 vec1
  | 5=>Matrix.vecMulVec vec0 vec0
  | 6=>Matrix.vecMulVec vec0 ![P.z1,0,1]
  | 7=>Matrix.vecMulVec vec1 ![0,P.z2,1]
  | 10=>Matrix.vecMulVec vec2 vecJ
  | 11=>Matrix.vecMulVec ![0,P.z5,1] vec1
  | 12=>Matrix.vecMulVec ![P.z8,0,1] vec0
  | _=>0

def knownV627:Finset (Fin 21):={0,1,2,3,4,5,6,7,10,11,12}

def Wtable627 (P:Params627 K) (j:Fin 21):M3Low223.Mat3 (K:=K):=
  match j.val with
  | 0=>Matrix.vecMulVec vec1 p0_627
  | 1=>Matrix.vecMulVec vec0 p1_627
  | 2=>Matrix.vecMulVec vec0 ![0,-P.z3,1]
  | 3=>Matrix.vecMulVec vec1 ![0,1,-P.z4]
  | 4=>Matrix.vecMulVec ![P.z2-1,1,-P.z2] p1_627
  | 5=>Matrix.vecMulVec ![1,P.z1-1,-P.z1] p0_627
  | 6=>Matrix.vecMulVec ![0,-1,1] p0_627
  | 7=>Matrix.vecMulVec ![-1,0,1] p1_627
  | 8=>Matrix.vecMulVec vec0 vec1
  | 9=>Matrix.vecMulVec vec1 vec2
  | _=>0

def knownW627:Finset (Fin 21):={0,1,2,3,4,5,6,7,8,9}

structure ProjectiveChart627 (T:Tape730 (K:=K)) where
  p:Params627 K
  exact:T.BrentExact
  stations:Station627 T
  U:∀j∈knownU627,∃k:K,k≠0∧T.U j=k•Utable627 p j
  V:∀j∈knownV627,∃k:K,k≠0∧T.V j=k•Vtable627 p j
  W:∀j∈knownW627,∃k:K,k≠0∧T.W j=k•Wtable627 p j

theorem projective_chart627 {T:Tape730 (K:=K)} (D:AxisNormalized627 T):
    Nonempty (ProjectiveChart627 T):=by
  classical
  obtain ⟨F⟩:=frames627_exists D
  have G:=crossScales627 F
  obtain ⟨S⟩:=chartScales627_exists F G
  let P:Params627 K:=⟨S.z1,S.z2,S.z3,S.z4,S.z5,S.z6,S.z7,S.z8,S.z9,S.z10⟩
  refine ⟨⟨P,D.exact,D.stations,?_,?_,?_⟩⟩
  · intro j hj
    have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=8∨j=9∨j=10∨j=11∨j=12:=by
      simpa [knownU627] using hj
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have he:T.U 0=Matrix.vecMulVec vec0 (F.C0.b 0):=F.C0.hU 0
      rw [he];exact G.C0b0.outer_right
    · have he:T.U 1=Matrix.vecMulVec vec0 (F.C0.b 1):=F.C0.hU 1
      rw [he];exact G.C0b1.outer_right
    · have he:T.U 2=Matrix.vecMulVec vec2 (F.C2.b 0):=F.C2.hU 0
      rw [he];exact G.C2b0.outer_right
    · have he:T.U 3=Matrix.vecMulVec vec1 (F.C1.b 0):=F.C1.hU 0
      rw [he];exact G.C1b0.outer_right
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
      simpa [knownV627] using hj
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have he:T.V 0=Matrix.vecMulVec vec0 (F.A0.b 0):=F.A0.hU 0
      rw [he];exact G.A0b0.outer_right
    · have he:T.V 1=Matrix.vecMulVec vec1 (F.A1.b 0):=F.A1.hU 0
      rw [he];exact G.A1b0.outer_right
    · have he:T.V 2=Matrix.vecMulVec (F.C2.d 0) vec0:=F.C2.hV 0
      rw [he];exact S.C2d0.outer_left
    · have he:T.V 3=Matrix.vecMulVec (F.C1.d 0) vec1:=F.C1.hV 0
      rw [he];exact S.C1d0.outer_left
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
      simpa [knownW627] using hj
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have he:T.W 0=Matrix.vecMulVec (F.A0.d 0) p0_627:=F.A0.hV 0
      rw [he];exact G.A0d0.outer_left
    · have he:T.W 1=Matrix.vecMulVec (F.A1.d 0) p1_627:=F.A1.hV 0
      rw [he];exact G.A1d0.outer_left
    · have he:T.W 2=Matrix.vecMulVec vec0 (F.B0.b 1):=F.B0.hU 1
      rw [he];exact S.B0b1.outer_right
    · have he:T.W 3=Matrix.vecMulVec vec1 (F.B1.b 1):=F.B1.hU 1
      rw [he];exact S.B1b1.outer_right
    · have he:T.W 4=Matrix.vecMulVec (F.A1.d 1) p1_627:=F.A1.hV 1
      rw [he];exact S.A1d1.outer_left
    · have he:T.W 5=Matrix.vecMulVec (F.A0.d 1) p0_627:=F.A0.hV 1
      rw [he];exact S.A0d1.outer_left
    · have he:T.W 6=Matrix.vecMulVec (F.A0.d 2) p0_627:=F.A0.hV 2
      rw [he];exact S.A0d2.outer_left
    · have he:T.W 7=Matrix.vecMulVec (F.A1.d 2) p1_627:=F.A1.hV 2
      rw [he];exact S.A1d2.outer_left
    · have he:T.W 8=Matrix.vecMulVec vec0 (F.B0.b 2):=F.B0.hU 2
      rw [he];exact S.B0b2.outer_right
    · have he:T.W 9=Matrix.vecMulVec vec1 (F.B1.b 2):=F.B1.hU 2
      rw [he];exact S.B1b2.outer_right

#print axioms projective_chart627
end M3Low627
