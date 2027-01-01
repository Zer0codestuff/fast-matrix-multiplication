import Chart730Core
import Chart730Table
/-! Explicit physical support order and normalized station tests for 627. -/
open scoped Matrix
namespace M3Low627
open M3Foundation M3Native M3Atoms M3PlaneFilter M3Low223
variable {K:Type*} [Field K]
def A0set627:Finset (Fin 21):={0,5,6}
def A1set627:Finset (Fin 21):={1,4,7}
def B0set627:Finset (Fin 21):={1,2,8}
def B1set627:Finset (Fin 21):={0,3,9}
def C0set627:Finset (Fin 21):={0,1,10}
def C1set627:Finset (Fin 21):={3,4,11}
def C2set627:Finset (Fin 21):={2,5,12}

structure Station627 (T:Tape730 (K:=K)):Prop where
  A0:activeSlice T.rotate (Matrix.vecMulVec vec0 ![1,0,1])=A0set627
  A1:activeSlice T.rotate (Matrix.vecMulVec vec1 ![1,1,0])=A1set627
  B0:activeSlice T.rotate.rotate (Matrix.vecMulVec vec0 vec1)=B0set627
  B1:activeSlice T.rotate.rotate (Matrix.vecMulVec vec1 vec0)=B1set627
  C0:activeSlice T (Matrix.vecMulVec vec0 vecJ)=C0set627
  C1:activeSlice T (Matrix.vecMulVec vec1 vec1)=C1set627
  C2:activeSlice T (Matrix.vecMulVec vec2 vec0)=C2set627
  allA:∀G,CAtom T.rotate G→G=A0set627∨G=A1set627
  allB:∀G,CAtom T.rotate.rotate G→G=B0set627∨G=B1set627
  allC:∀G,CAtom T G→G=C0set627∨G=C1set627∨G=C2set627
end M3Low627
