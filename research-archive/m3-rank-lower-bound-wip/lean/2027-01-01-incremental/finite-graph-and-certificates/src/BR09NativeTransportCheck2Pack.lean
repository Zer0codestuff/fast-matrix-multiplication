import BR09NativeTransportCorePack


/- SOURCE R09NativeTransportCheck2.lean -/
namespace M3R09Linear
open M3Laurent
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem nativeTransport6:∀rev:Bool,∀v w:Fin 9,nativeTransportCheck rev 6 v w=true:=by decide
theorem nativeTransport7:∀rev:Bool,∀v w:Fin 9,nativeTransportCheck rev 7 v w=true:=by decide
theorem nativeTransport8:∀rev:Bool,∀v w:Fin 9,nativeTransportCheck rev 8 v w=true:=by decide
end M3R09Linear
