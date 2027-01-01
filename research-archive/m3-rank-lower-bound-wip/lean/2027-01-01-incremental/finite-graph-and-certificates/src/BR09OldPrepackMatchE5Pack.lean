import BR09OldPrepackDataPack


/- SOURCE R09OldPrepackMatchE5.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem preE5:prepackRow oldDAGRows oldEP 5=true:=by decide
theorem preE6:prepackRow oldDAGRows oldEP 6=true:=by decide
theorem preE7:prepackRow oldDAGRows oldEP 7=true:=by decide
theorem preE8:prepackRow oldDAGRows oldEP 8=true:=by decide
theorem preE9:prepackRow oldDAGRows oldEP 9=true:=by decide
end M3Graph.R09
