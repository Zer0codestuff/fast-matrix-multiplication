import BR09OldPrepackDataPack


/- SOURCE R09OldPrepackMatchE15.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem preE15:prepackRow oldDAGRows oldEP 15=true:=by decide
theorem preE16:prepackRow oldDAGRows oldEP 16=true:=by decide
theorem preE17:prepackRow oldDAGRows oldEP 17=true:=by decide
theorem preE18:prepackRow oldDAGRows oldEP 18=true:=by decide
theorem preE19:prepackRow oldDAGRows oldEP 19=true:=by decide
end M3Graph.R09
