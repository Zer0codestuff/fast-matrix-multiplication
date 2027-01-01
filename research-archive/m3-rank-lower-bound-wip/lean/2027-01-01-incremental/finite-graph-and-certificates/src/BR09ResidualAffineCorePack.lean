import BR09ResidualAffineChecks0Pack
import BR09ResidualAffineChecks1Pack


/- SOURCE R09ResidualAffineCore.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped BigOperators
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]
theorem residualAffine_all (a b c:Fin 6):residualAffineCheck a b c=true:=by
  fin_cases a
  · exact residualAffine0 b c
  · exact residualAffine1 b c
  · exact residualAffine2 b c
  · exact residualAffine3 b c
  · exact residualAffine4 b c
  · exact residualAffine5 b c
def canonParameterVector (x y:Fin 3→K):Fin 6→K:=
  ![x 0,x 1,x 2,y 0,y 1,y 2]
theorem idMixed_eval (x y:Fin 3→K):
    (fun i=>eval x y (idMixedVars i))=canonParameterVector x y:=by
  funext i
  fin_cases i <;>simp [idMixedVars,canonParameterVector,eval_mixedBaseVar,eval_mixedShearVar]

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.residualAffine_all
