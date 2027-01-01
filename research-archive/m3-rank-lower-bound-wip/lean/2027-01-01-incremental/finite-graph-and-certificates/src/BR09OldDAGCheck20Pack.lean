import BR09OldDAGDataPack


/- SOURCE R09OldDAGCheck20.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem dagCheck20:oldDAGCheck oldDAGRows oldDAGTrace 20=true:=by decide
theorem dagCheck21:oldDAGCheck oldDAGRows oldDAGTrace 21=true:=by decide
theorem dagCheck22:oldDAGCheck oldDAGRows oldDAGTrace 22=true:=by decide
theorem dagCheck23:oldDAGCheck oldDAGRows oldDAGTrace 23=true:=by decide
theorem dagCheck24:oldDAGCheck oldDAGRows oldDAGTrace 24=true:=by decide
end M3Graph.R09
