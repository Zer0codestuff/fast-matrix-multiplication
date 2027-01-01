import BR09OldDAGDataPack


/- SOURCE R09OldDAGCheck25.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem dagCheck25:oldDAGCheck oldDAGRows oldDAGTrace 25=true:=by decide
theorem dagCheck26:oldDAGCheck oldDAGRows oldDAGTrace 26=true:=by decide
theorem dagCheck27:oldDAGCheck oldDAGRows oldDAGTrace 27=true:=by decide
theorem dagCheck28:oldDAGCheck oldDAGRows oldDAGTrace 28=true:=by decide
theorem dagCheck29:oldDAGCheck oldDAGRows oldDAGTrace 29=true:=by decide
end M3Graph.R09
