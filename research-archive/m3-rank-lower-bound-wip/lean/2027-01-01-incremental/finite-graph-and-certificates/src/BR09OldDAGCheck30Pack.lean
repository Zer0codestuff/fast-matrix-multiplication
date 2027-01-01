import BR09OldDAGDataPack


/- SOURCE R09OldDAGCheck30.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem dagCheck30:oldDAGCheck oldDAGRows oldDAGTrace 30=true:=by decide
theorem dagCheck31:oldDAGCheck oldDAGRows oldDAGTrace 31=true:=by decide
theorem dagCheck32:oldDAGCheck oldDAGRows oldDAGTrace 32=true:=by decide
theorem dagCheck33:oldDAGCheck oldDAGRows oldDAGTrace 33=true:=by decide
theorem dagCheck34:oldDAGCheck oldDAGRows oldDAGTrace 34=true:=by decide
end M3Graph.R09
