import BR09ConstraintCompletePack


/- SOURCE R09NativeTransportCore.lean -/
namespace M3R09Linear
open M3Laurent
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def oldNativeCoeff (rev:Bool) (u v w:Nat):P:=
  if rev then nativeCoeff (oldCoord true v) (oldCoord true u) (oldCoord true w)
  else nativeCoeff w u v
def nativeTransportCheck (rev:Bool) (u v w:Fin 9):Bool:=
  eqCheck (renamePoly rev (nativeCoeff u.val v.val w.val)) (oldNativeCoeff rev u.val v.val w.val)
end M3R09Linear
