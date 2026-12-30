import Chart730Core
import ExactPlaneSeven
import ExactPlaneEight
/-! Audited normalized chart records for the graph [7,29,30].
These are explicit intermediate statements: existence from PhysicalNumbering
is not claimed in this module. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3PlaneFilter
variable {K : Type*} [Field K]

def A0set : Finset (Fin 21) := {0,1,5}
def A1set : Finset (Fin 21) := {2,4,6}
def B0set : Finset (Fin 21) := {0,2,7}
def B1set : Finset (Fin 21) := {1,3,8}
def C0set : Finset (Fin 21) := {2,3,9}
def C1set : Finset (Fin 21) := {1,4,10}
def C2set : Finset (Fin 21) := {0,11,12}

structure Station730 (T : Tape730 (K:=K)) (b1 : Fin 3→K) : Prop where
  A0 : activeSlice T.rotate (Matrix.vecMulVec vec0 ![0,1,1])=A0set
  A1 : activeSlice T.rotate (Matrix.vecMulVec vec1 ![1,1,0])=A1set
  B0 : activeSlice T.rotate.rotate (Matrix.vecMulVec vec0 ![1,1,0])=B0set
  B1 : activeSlice T.rotate.rotate (Matrix.vecMulVec vec1 b1)=B1set
  C0 : activeSlice T (Matrix.vecMulVec vec0 vecJ)=C0set
  C1 : activeSlice T (Matrix.vecMulVec vec1 vec1)=C1set
  C2 : activeSlice T (Matrix.vecMulVec vec2 vec0)=C2set
  allA : ∀ G,CAtom T.rotate G→G=A0set∨G=A1set
  allB : ∀ G,CAtom T.rotate.rotate G→G=B0set∨G=B1set
  allC : ∀ G,CAtom T G→G=C0set∨G=C1set∨G=C2set

structure Chart730Zero (T : Tape730 (K:=K)) where
  a : K
  b : K
  c : K
  d : K
  stations : Station730 T vec0
  U0 : T.U 0=Matrix.vecMulVec vec2 ![1,1,0]
  U1 : T.U 1=Matrix.vecMulVec vec1 vec0
  U2 : T.U 2=Matrix.vecMulVec vec0 ![1,1,0]
  U3 : T.U 3=Matrix.vecMulVec vec0 vec0
  U4 : T.U 4=Matrix.vecMulVec vec1 ![0,1,-b]
  U7 : T.U 7=Matrix.vecMulVec ![1,-1,1] ![1,1,0]
  U8 : T.U 8=Matrix.vecMulVec ![c,-1,1] vec0
  U9 : T.U 9=Matrix.vecMulVec vec0 ![a,0,1]
  U10 : T.U 10=Matrix.vecMulVec vec1 vec2
  U11 : T.U 11=Matrix.vecMulVec vec2 vec2
  U12 : T.U 12=Matrix.vecMulVec vec2 vec1
  V0 : T.V 0=Matrix.vecMulVec vec0 vec0
  V1 : T.V 1=Matrix.vecMulVec vec0 vec1
  V2 : T.V 2=Matrix.vecMulVec vec1 vecJ
  V3 : T.V 3=Matrix.vecMulVec ![1,-1,-a] vecJ
  V4 : T.V 4=Matrix.vecMulVec vec1 vec1
  V5 : T.V 5=Matrix.vecMulVec vec0 vec2
  V6 : T.V 6=Matrix.vecMulVec vec1 ![0,d,1]
  V9 : T.V 9=Matrix.vecMulVec vec2 vecJ
  V10 : T.V 10=Matrix.vecMulVec ![0,b,1] vec1
  V11 : T.V 11=Matrix.vecMulVec vec2 vec0
  V12 : T.V 12=Matrix.vecMulVec ![-1,1,0] vec0
  W0 : T.W 0=Matrix.vecMulVec vec0 ![0,1,1]
  W1 : T.W 1=Matrix.vecMulVec vec1 ![0,1,1]
  W2 : T.W 2=Matrix.vecMulVec vec0 ![1,1,0]
  W3 : T.W 3=Matrix.vecMulVec vec1 ![1,0,-c]
  W4 : T.W 4=Matrix.vecMulVec ![d-1,1,-d] ![1,1,0]
  W5 : T.W 5=Matrix.vecMulVec vec2 ![0,1,1]
  W6 : T.W 6=Matrix.vecMulVec ![-1,0,1] ![1,1,0]
  W7 : T.W 7=Matrix.vecMulVec vec0 ![0,-1,0]
  W8 : T.W 8=Matrix.vecMulVec vec1 vec2

structure Chart730One (T : Tape730 (K:=K)) where
  a : K
  b : K
  c : K
  d : K
  z : K
  hz : z≠1
  stations : Station730 T ![1,0,1]
  U0 : T.U 0=Matrix.vecMulVec vec2 ![1,1,0]
  U1 : T.U 1=Matrix.vecMulVec vec1 ![1,0,1]
  U2 : T.U 2=Matrix.vecMulVec vec0 ![1,1,0]
  U3 : T.U 3=Matrix.vecMulVec vec0 ![1,0,1]
  U4 : T.U 4=Matrix.vecMulVec vec1 ![0,1,-b]
  U7 : T.U 7=Matrix.vecMulVec ![1,-1,1] ![1,1,0]
  U8 : T.U 8=Matrix.vecMulVec ![c,-1,1] ![1,0,1]
  U9 : T.U 9=Matrix.vecMulVec vec0 ![1+a,0,a]
  U10 : T.U 10=Matrix.vecMulVec vec1 vec2
  U11 : T.U 11=Matrix.vecMulVec vec2 ![0,-z,1]
  U12 : T.U 12=Matrix.vecMulVec vec2 vec1
  V0 : T.V 0=Matrix.vecMulVec vec0 vec0
  V1 : T.V 1=Matrix.vecMulVec vec0 vec1
  V2 : T.V 2=Matrix.vecMulVec vec1 vecJ
  V3 : T.V 3=Matrix.vecMulVec ![-a,a,1+a] vecJ
  V4 : T.V 4=Matrix.vecMulVec vec1 vec1
  V5 : T.V 5=Matrix.vecMulVec vec0 vec2
  V6 : T.V 6=Matrix.vecMulVec vec1 ![0,d,1]
  V9 : T.V 9=Matrix.vecMulVec ![1,-1,-1] vecJ
  V10 : T.V 10=Matrix.vecMulVec ![-1,b,1] vec1
  V11 : T.V 11=Matrix.vecMulVec vec2 vec0
  V12 : T.V 12=Matrix.vecMulVec ![-1,1,z] vec0
  W0 : T.W 0=Matrix.vecMulVec vec0 ![0,1,1]
  W1 : T.W 1=Matrix.vecMulVec vec1 ![0,1,1]
  W2 : T.W 2=Matrix.vecMulVec vec0 ![1,1,0]
  W3 : T.W 3=Matrix.vecMulVec vec1 ![1,0,-c]
  W4 : T.W 4=Matrix.vecMulVec ![d-1,1,-d] ![1,1,0]
  W5 : T.W 5=Matrix.vecMulVec vec2 ![0,1,1]
  W6 : T.W 6=Matrix.vecMulVec ![-1,0,1] ![1,1,0]
  W7 : T.W 7=Matrix.vecMulVec vec0 ![0,-1,0]
  W8 : T.W 8=Matrix.vecMulVec vec1 vec2

end M3Low223
