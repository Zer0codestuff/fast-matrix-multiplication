import BR09OldPrepackDataPack


/- SOURCE R09OldPrepackMatchE50.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem preE50:prepackRow oldDAGRows oldEP 50=true:=by decide
theorem preE51:prepackRow oldDAGRows oldEP 51=true:=by decide
theorem preE52:prepackRow oldDAGRows oldEP 52=true:=by decide
theorem preE53:prepackRow oldDAGRows oldEP 53=true:=by decide
theorem preE54:prepackRow oldDAGRows oldEP 54=true:=by decide
end M3Graph.R09
