import RegularLiteralD8
/-! Right two-probe projection from the literal three-coordinate bank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K:Type*} [Field K]
def literalRightProbeMatrix (f g:Fin 3→K):Matrix (Fin 3) (Fin 2) K:=Matrix.of fun p q=>if q=0 then f p else g p

def literalRightProbeMap (f g:Fin 3→K) :
    Matrix (Fin 2×Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 2×Fin 3) (Fin 2) K where
  toFun M:=M*literalRightProbeMatrix f g
  map_add' X Y:=Matrix.add_mul _ _ _
  map_smul' t X:=Matrix.smul_mul _ _ _

end M3Atoms
