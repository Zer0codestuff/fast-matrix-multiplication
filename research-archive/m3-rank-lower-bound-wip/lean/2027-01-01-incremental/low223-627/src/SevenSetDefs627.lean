import SevenConstruct627
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]


namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

noncomputable def cut (_Q:SevenBase627 E):Finset (Fin 21):=(P.I\P.Lmiss)\D.O
def solo (_Q:SevenBase627 E):Finset (Fin 21):=P.Lmiss\{E.l1,E.l2}
def test:M3Low223.Mat3 (K:=K):=Matrix.vecMulVec D.q Q.p
noncomputable def G:Finset (Fin 21):=activeSlice S.rotate Q.test


end SevenBase627
end M3Low627
