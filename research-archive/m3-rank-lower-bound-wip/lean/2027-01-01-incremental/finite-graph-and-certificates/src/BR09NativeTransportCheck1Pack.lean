import BR09NativeTransportCorePack


/- SOURCE R09NativeTransportCheck1.lean -/
namespace M3R09Linear
open M3Laurent
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem nativeTransport3:∀rev:Bool,∀v w:Fin 9,nativeTransportCheck rev 3 v w=true:=by decide
theorem nativeTransport4:∀rev:Bool,∀v w:Fin 9,nativeTransportCheck rev 4 v w=true:=by decide
theorem nativeTransport5:∀rev:Bool,∀v w:Fin 9,nativeTransportCheck rev 5 v w=true:=by decide
end M3R09Linear
