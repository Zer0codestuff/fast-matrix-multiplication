import SixChart627
import ExactPlaneSevenMixed
import PlaneSelectorDirection
import MixedProjectedRelations
import CommonRowReciprocal
/-! An actual exact-seven plane gives the mixed endpoint and an
isolated exterior selector, with full projected relations. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

structure SevenBase627 {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    (E:SixData627 D) where
  M:MixedSeven S P.I P.Lmiss P.r P.t P.b
  p:Vec3 K
  hp:p≠0
  hx:S.alpha (Matrix.vecMulVec D.q p) P.X=1
  hs:∀i∉insert P.X (P.Lmiss∪(P.I\P.Lmiss)),S.alpha (Matrix.vecMulVec D.q p) i=0
  hl:projectedWord730 S D.q p D.j0 M.l≠0
  hOld:∀i∈P.Lmiss,i≠M.l→projectedWord730 S D.q p D.j0 i=0
  w:{i // i∈P.I\P.Lmiss}→K
  hRel:∀i:{j // j∈P.I\P.Lmiss},projectedWord730 S D.q p D.j0 i.val=
    w i•projectedWord730 S D.q p D.j0 M.l


end M3Low627
