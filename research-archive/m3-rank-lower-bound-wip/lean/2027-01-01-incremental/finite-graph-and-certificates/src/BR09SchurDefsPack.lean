import BR09OldDataCorePack
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


/- SOURCE R09SchurDefs.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0

def schurS (a b c x y z:K):Matrix (Fin 10) (Fin 10) K:=evalMat ![a,b,c] ![x,y,z] stage50
end M3Graph.R09
