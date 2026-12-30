import Chart730Table
/-! Corrected first gauge chart: the third coordinate of the second C2
solo is arbitrary. No invalid gauge-removability assumption. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3PlaneFilter
variable {K : Type*} [Field K]
structure Chart730ZeroGeneral (T : Tape730 (K:=K)) where
  a : K
  b : K
  c : K
  d : K
  z0 : K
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
  U11 : T.U 11=Matrix.vecMulVec vec2 ![0,-z0,1]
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
  V12 : T.V 12=Matrix.vecMulVec ![-1,1,z0] vec0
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
