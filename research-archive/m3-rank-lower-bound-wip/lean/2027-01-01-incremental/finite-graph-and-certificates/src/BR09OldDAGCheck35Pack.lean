import BR09OldDAGDataPack


/- SOURCE R09OldDAGCheck35.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem dagCheck35:oldDAGCheck oldDAGRows oldDAGTrace 35=true:=by decide
theorem dagCheck36:oldDAGCheck oldDAGRows oldDAGTrace 36=true:=by decide
theorem dagCheck37:oldDAGCheck oldDAGRows oldDAGTrace 37=true:=by decide
theorem dagCheck38:oldDAGCheck oldDAGRows oldDAGTrace 38=true:=by decide
theorem dagCheck39:oldDAGCheck oldDAGRows oldDAGTrace 39=true:=by decide
end M3Graph.R09
