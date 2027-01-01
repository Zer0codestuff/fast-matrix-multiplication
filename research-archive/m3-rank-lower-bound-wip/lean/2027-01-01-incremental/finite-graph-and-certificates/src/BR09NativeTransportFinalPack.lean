import BR09NativeTransportCheck0Pack
import BR09NativeTransportCheck1Pack
import BR09NativeTransportCheck2Pack


/- SOURCE R09NativeTransportFinal.lean -/
namespace M3R09Linear
open M3Laurent
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem nativeTransport_all (rev:Bool) (u v w:Fin 9):nativeTransportCheck rev u v w=true:=by
  fin_cases u
  · exact nativeTransport0 rev v w
  · exact nativeTransport1 rev v w
  · exact nativeTransport2 rev v w
  · exact nativeTransport3 rev v w
  · exact nativeTransport4 rev v w
  · exact nativeTransport5 rev v w
  · exact nativeTransport6 rev v w
  · exact nativeTransport7 rev v w
  · exact nativeTransport8 rev v w

variable {K:Type*} [Field K]
theorem nativeTransport_eval (x:Fin 3→K) (rev:Bool) (u v w:Fin 9):
    eval (fun i=>x (paramPerm rev i)) (nativeCoeff u.val v.val w.val)=eval x (oldNativeCoeff rev u.val v.val w.val):=by
  rw [←renamePoly_eval]
  exact eqCheck_correct x (nativeTransport_all rev u v w)
end M3R09Linear
#print axioms M3R09Linear.nativeTransport_eval
