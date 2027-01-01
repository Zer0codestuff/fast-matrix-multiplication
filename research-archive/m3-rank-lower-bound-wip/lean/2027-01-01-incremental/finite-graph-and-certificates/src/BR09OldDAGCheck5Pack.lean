import BR09OldDAGDataPack


/- SOURCE R09OldDAGCheck5.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem dagCheck5:oldDAGCheck oldDAGRows oldDAGTrace 5=true:=by decide
theorem dagCheck6:oldDAGCheck oldDAGRows oldDAGTrace 6=true:=by decide
theorem dagCheck7:oldDAGCheck oldDAGRows oldDAGTrace 7=true:=by decide
theorem dagCheck8:oldDAGCheck oldDAGRows oldDAGTrace 8=true:=by decide
theorem dagCheck9:oldDAGCheck oldDAGRows oldDAGTrace 9=true:=by decide
end M3Graph.R09
