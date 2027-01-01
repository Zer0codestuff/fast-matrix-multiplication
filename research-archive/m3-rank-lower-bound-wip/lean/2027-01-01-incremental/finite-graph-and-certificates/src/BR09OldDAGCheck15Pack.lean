import BR09OldDAGDataPack


/- SOURCE R09OldDAGCheck15.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem dagCheck15:oldDAGCheck oldDAGRows oldDAGTrace 15=true:=by decide
theorem dagCheck16:oldDAGCheck oldDAGRows oldDAGTrace 16=true:=by decide
theorem dagCheck17:oldDAGCheck oldDAGRows oldDAGTrace 17=true:=by decide
theorem dagCheck18:oldDAGCheck oldDAGRows oldDAGTrace 18=true:=by decide
theorem dagCheck19:oldDAGCheck oldDAGRows oldDAGTrace 19=true:=by decide
end M3Graph.R09
