import BR09OldPrepackDataPack
import BR09OldPrepackBlocksPack


/- SOURCE R09OldPrepackTail50_1.lean -/
namespace M3Graph.R09
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem preTail50_1:prepackDAGBlock stage50 oldDAGRows oldAP oldEP oldTP 50 [58,59]=true:=by decide
end M3Graph.R09
