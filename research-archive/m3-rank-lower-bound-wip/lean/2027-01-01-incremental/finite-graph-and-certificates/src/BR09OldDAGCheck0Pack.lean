import BR09OldDAGDataPack


/- SOURCE R09OldDAGCheck0.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem dagCheck0:oldDAGCheck oldDAGRows oldDAGTrace 0=true:=by decide
theorem dagCheck1:oldDAGCheck oldDAGRows oldDAGTrace 1=true:=by decide
theorem dagCheck2:oldDAGCheck oldDAGRows oldDAGTrace 2=true:=by decide
theorem dagCheck3:oldDAGCheck oldDAGRows oldDAGTrace 3=true:=by decide
theorem dagCheck4:oldDAGCheck oldDAGRows oldDAGTrace 4=true:=by decide
end M3Graph.R09
