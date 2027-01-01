import BZeroTensorCorePack
import SymbolicPivotDet


/- SOURCE R09ZeroFlattenDef.lean -/
namespace M3Graph.R09Loc
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
def zeroSFlatten (p q r:K):Matrix (Fin 6) (Fin 3×Fin 6) K:=fun i ac=>
  let a:Fin 6:=Fin.castAdd 3 ac.1
  zeroMatrix p q r (e6 a 0) (e6 a 1) (e6 a 2) (e6 a 3) (e6 a 4) (e6 a 5) i ac.2
end M3Graph.R09Loc
