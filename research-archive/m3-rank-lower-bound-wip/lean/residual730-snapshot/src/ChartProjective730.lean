import ChartC0Solos730
/-! Projective version of the audited table; every entry is a nonzero
literal matrix scalar, not a reassignment of a rank-one term. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure Params730 (K:Type*) where
  eps : K
  a : K
  b : K
  c : K
  d : K
  z : K

noncomputable def Utable730 (P:Params730 K) (j:Fin 21):Mat3 (K:=K):=by
  classical
  exact match j.val with
  | 0=>Matrix.vecMulVec vec2 b0_730
  | 1=>Matrix.vecMulVec vec1 (b1_730 P.eps)
  | 2=>Matrix.vecMulVec vec0 b0_730
  | 3=>Matrix.vecMulVec vec0 (b1_730 P.eps)
  | 4=>Matrix.vecMulVec vec1 ![0,1,-P.b]
  | 7=>Matrix.vecMulVec ![1,-1,1] b0_730
  | 8=>Matrix.vecMulVec ![P.c,-1,1] (b1_730 P.eps)
  | 9=>Matrix.vecMulVec vec0 (u9_730 P.eps P.a)
  | 10=>Matrix.vecMulVec vec1 vec2
  | 11=>Matrix.vecMulVec vec2 ![0,-P.z,1]
  | 12=>Matrix.vecMulVec vec2 vec1
  | _=>0

noncomputable def Vtable730 (P:Params730 K) (j:Fin 21):Mat3 (K:=K):=by
  classical
  exact match j.val with
  | 0=>Matrix.vecMulVec vec0 vec0
  | 1=>Matrix.vecMulVec vec0 vec1
  | 2=>Matrix.vecMulVec vec1 vecJ
  | 3=>Matrix.vecMulVec (v3_730 P.eps P.a) vecJ
  | 4=>Matrix.vecMulVec vec1 vec1
  | 5=>Matrix.vecMulVec vec0 vec2
  | 6=>Matrix.vecMulVec vec1 ![0,P.d,1]
  | 9=>Matrix.vecMulVec (v9_730 P.eps) vecJ
  | 10=>Matrix.vecMulVec ![-P.eps,P.b,1] vec1
  | 11=>Matrix.vecMulVec vec2 vec0
  | 12=>Matrix.vecMulVec ![-1,1,P.z] vec0
  | _=>0

def Wtable730 (P:Params730 K) (j:Fin 21):Mat3 (K:=K):=
  match j.val with
  | 0=>Matrix.vecMulVec vec0 p0_730
  | 1=>Matrix.vecMulVec vec1 p0_730
  | 2=>Matrix.vecMulVec vec0 p1_730
  | 3=>Matrix.vecMulVec vec1 ![1,0,-P.c]
  | 4=>Matrix.vecMulVec ![P.d-1,1,-P.d] p1_730
  | 5=>Matrix.vecMulVec vec2 p0_730
  | 6=>Matrix.vecMulVec ![-1,0,1] p1_730
  | 7=>Matrix.vecMulVec vec0 ![0,-1,0]
  | 8=>Matrix.vecMulVec vec1 vec2
  | _=>0

def knownU730:Finset (Fin 21):={0,1,2,3,4,7,8,9,10,11,12}
def knownV730:Finset (Fin 21):={0,1,2,3,4,5,6,9,10,11,12}
def knownW730:Finset (Fin 21):={0,1,2,3,4,5,6,7,8}

structure ProjectiveChart730 (T:Tape730 (K:=K)) where
  p : Params730 K
  heps : p.eps=0∨p.eps=1
  hz : p.eps=0∨p.z≠1
  exact : T.BrentExact
  stations : Station730 T (b1_730 p.eps)
  U : ∀j∈knownU730,∃k:K,k≠0∧T.U j=k•Utable730 p j
  V : ∀j∈knownV730,∃k:K,k≠0∧T.V j=k•Vtable730 p j
  W : ∀j∈knownW730,∃k:K,k≠0∧T.W j=k•Wtable730 p j

theorem projective_chart730 {T:Tape730 (K:=K)} (D:AxisNormalized730 T):
    Nonempty (ProjectiveChart730 T):=by
  classical
  obtain ⟨F⟩:=frames730_exists D
  have G:=crossScales730 F
  obtain ⟨A⟩:=AChartScales730_exists F G
  obtain ⟨B⟩:=BChartScales730_exists F G
  obtain ⟨C⟩:=C0ChartScales730_exists F G
  obtain ⟨D'⟩:=C12ChartScales730_exists F G
  let P:Params730 K:=⟨D.eps,C.a,D'.b,B.c,A.d,D.z⟩
  refine ⟨⟨P,D.heps,D.hz,D.exact,D.stations,?_,?_,?_⟩⟩
  · intro j hj
    have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=7∨j=8∨j=9∨j=10∨j=11∨j=12:=by
      simpa [knownU730] using hj
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have he:T.U 0=Matrix.vecMulVec vec2 (F.C2.b 0):=F.C2.hU 0
      rw [he];exact G.C2b0.outer_right
    · have he:T.U 1=Matrix.vecMulVec vec1 (F.C1.b 0):=F.C1.hU 0
      rw [he];exact G.C1b0.outer_right
    · have he:T.U 2=Matrix.vecMulVec vec0 (F.C0.b 0):=F.C0.hU 0
      rw [he];exact G.C0b0.outer_right
    · have he:T.U 3=Matrix.vecMulVec vec0 (F.C0.b 1):=F.C0.hU 1
      rw [he];exact G.C0b1.outer_right
    · have he:T.U 4=Matrix.vecMulVec vec1 (F.C1.b 1):=F.C1.hU 1
      rw [he];exact D'.C1b1.outer_right
    · have he:T.U 7=Matrix.vecMulVec (F.B0.d 2) b0_730:=F.B0.hV 2
      rw [he];exact B.d02.outer_left
    · have he:T.U 8=Matrix.vecMulVec (F.B1.d 2) (b1_730 D.eps):=F.B1.hV 2
      rw [he];exact B.d12.outer_left
    · have he:T.U 9=Matrix.vecMulVec vec0 (F.C0.b 2):=F.C0.hU 2
      rw [he];exact C.b2.outer_right
    · have he:T.U 10=Matrix.vecMulVec vec1 (F.C1.b 2):=F.C1.hU 2
      rw [he];exact D'.C1b2.outer_right
    · have he:T.U 11=Matrix.vecMulVec vec2 (F.C2.b 1):=F.C2.hU 1
      rw [he];exact D'.C2b1.outer_right
    · have he:T.U 12=Matrix.vecMulVec vec2 (F.C2.b 2):=F.C2.hU 2
      rw [he];exact D'.C2b2.outer_right
  · intro j hj
    have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=9∨j=10∨j=11∨j=12:=by
      simpa [knownV730] using hj
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have he:T.V 0=Matrix.vecMulVec vec0 (F.A0.b 0):=F.A0.hU 0
      rw [he];exact G.A0b0.outer_right
    · have he:T.V 1=Matrix.vecMulVec vec0 (F.A0.b 1):=F.A0.hU 1
      rw [he];exact G.A0b1.outer_right
    · have he:T.V 2=Matrix.vecMulVec vec1 (F.A1.b 0):=F.A1.hU 0
      rw [he];exact G.A1b0.outer_right
    · have he:T.V 3=Matrix.vecMulVec (F.C0.d 1) vecJ:=F.C0.hV 1
      rw [he];exact C.d1.outer_left
    · have he:T.V 4=Matrix.vecMulVec vec1 (F.A1.b 1):=F.A1.hU 1
      rw [he];exact G.A1b1.outer_right
    · have he:T.V 5=Matrix.vecMulVec vec0 (F.A0.b 2):=F.A0.hU 2
      rw [he];exact A.b02.outer_right
    · have he:T.V 6=Matrix.vecMulVec vec1 (F.A1.b 2):=F.A1.hU 2
      rw [he];exact A.b12.outer_right
    · have he:T.V 9=Matrix.vecMulVec (F.C0.d 2) vecJ:=F.C0.hV 2
      rw [he];exact C.d2.outer_left
    · have he:T.V 10=Matrix.vecMulVec (F.C1.d 2) vec1:=F.C1.hV 2
      rw [he];exact D'.C1d2.outer_left
    · exact D.V11
    · exact D.V12
  · intro j hj
    have hh:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8:=by
      simpa [knownW730] using hj
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have he:T.W 0=Matrix.vecMulVec (F.A0.d 0) p0_730:=F.A0.hV 0
      rw [he];exact G.A0d0.outer_left
    · have he:T.W 1=Matrix.vecMulVec (F.A0.d 1) p0_730:=F.A0.hV 1
      rw [he];exact G.A0d1.outer_left
    · have he:T.W 2=Matrix.vecMulVec (F.A1.d 0) p1_730:=F.A1.hV 0
      rw [he];exact G.A1d0.outer_left
    · have he:T.W 3=Matrix.vecMulVec vec1 (F.B1.b 1):=F.B1.hU 1
      rw [he];exact B.b11.outer_right
    · have he:T.W 4=Matrix.vecMulVec (F.A1.d 1) p1_730:=F.A1.hV 1
      rw [he];exact A.d11.outer_left
    · exact D.W5
    · have he:T.W 6=Matrix.vecMulVec (F.A1.d 2) p1_730:=F.A1.hV 2
      rw [he];exact A.d12.outer_left
    · have he:T.W 7=Matrix.vecMulVec vec0 (F.B0.b 2):=F.B0.hU 2
      rw [he];exact B.b02.outer_right
    · have he:T.W 8=Matrix.vecMulVec vec1 (F.B1.b 2):=F.B1.hU 2
      rw [he];exact B.b12.outer_right

#print axioms projective_chart730
end M3Low223
