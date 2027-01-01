import BR09NativeTransportCorePack


/- SOURCE R09NativeTransportCheck0.lean -/
namespace M3R09Linear
open M3Laurent
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem nativeTransport0:∀rev:Bool,∀v w:Fin 9,nativeTransportCheck rev 0 v w=true:=by decide
theorem nativeTransport1:∀rev:Bool,∀v w:Fin 9,nativeTransportCheck rev 1 v w=true:=by decide
theorem nativeTransport2:∀rev:Bool,∀v w:Fin 9,nativeTransportCheck rev 2 v w=true:=by decide
end M3R09Linear
