import BR09OldPrepackDataPack


/- SOURCE R09OldPrepackMatchE0.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem preE0:prepackRow oldDAGRows oldEP 0=true:=by decide
theorem preE1:prepackRow oldDAGRows oldEP 1=true:=by decide
theorem preE2:prepackRow oldDAGRows oldEP 2=true:=by decide
theorem preE3:prepackRow oldDAGRows oldEP 3=true:=by decide
theorem preE4:prepackRow oldDAGRows oldEP 4=true:=by decide
end M3Graph.R09
