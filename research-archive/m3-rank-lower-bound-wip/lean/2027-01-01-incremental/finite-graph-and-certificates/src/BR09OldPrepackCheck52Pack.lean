import BR09OldPrepackDataPack


/- SOURCE R09OldPrepackCheck52.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem preDAG52:prepackDAGCheck stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 52=true:=by decide
theorem preDAG53:prepackDAGCheck stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 53=true:=by decide
end M3Graph.R09
