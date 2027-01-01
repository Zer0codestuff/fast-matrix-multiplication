import Tape
noncomputable section
namespace M3Aligned966
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "M3" => Matrix (Fin 3) (Fin 3) K
local notation "V3" => Fin 3→K
def eOld (j:Fin 2):V3:=Pi.single j.castSucc 1

theorem eOld_nonzero (j:Fin 2):eOld (K:=K) j≠0:=by
  intro he
  have hh:=congrFun he j.castSucc
  simp [eOld] at hh

def stationTest (j:Fin 2):M3:=Matrix.vecMulVec (eOld j) (eOld j)

#print axioms eOld_nonzero
end M3Aligned966
