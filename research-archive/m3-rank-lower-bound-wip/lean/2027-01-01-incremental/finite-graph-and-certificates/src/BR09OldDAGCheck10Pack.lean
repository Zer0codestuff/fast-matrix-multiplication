import BR09OldDAGDataPack


/- SOURCE R09OldDAGCheck10.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem dagCheck10:oldDAGCheck oldDAGRows oldDAGTrace 10=true:=by decide
theorem dagCheck11:oldDAGCheck oldDAGRows oldDAGTrace 11=true:=by decide
theorem dagCheck12:oldDAGCheck oldDAGRows oldDAGTrace 12=true:=by decide
theorem dagCheck13:oldDAGCheck oldDAGRows oldDAGTrace 13=true:=by decide
theorem dagCheck14:oldDAGCheck oldDAGRows oldDAGTrace 14=true:=by decide
end M3Graph.R09
