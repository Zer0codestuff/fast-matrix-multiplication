import RegularI5HalfKernel

/-! Exact literal evaluation and binary right-probe linear maps.
Their normal classification can be verified independently. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
section Abstract
variable {K V Y:Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]
def mapEvalAt (x:V):(V→ₗ[K]Y)→ₗ[K]Y where
  toFun F:=F x
  map_add' F G:=rfl
  map_smul' t F:=rfl
end Abstract
variable {K:Type*} [Field K]
def binaryRightProject (f g:Fin 3→K):Matrix (Fin 2) (Fin 3) K→ₗ[K]Matrix (Fin 2) (Fin 2) K where
  toFun M:=M*literalRightProbeMatrix f g
  map_add' X Y:=Matrix.add_mul _ _ _
  map_smul' t X:=Matrix.smul_mul _ _ _
#print axioms mapEvalAt
#print axioms binaryRightProject
end M3Atoms
