import BR09OldPrepackDataPack


/- SOURCE R09OldPrepackMatchE10.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem preE10:prepackRow oldDAGRows oldEP 10=true:=by decide
theorem preE11:prepackRow oldDAGRows oldEP 11=true:=by decide
theorem preE12:prepackRow oldDAGRows oldEP 12=true:=by decide
theorem preE13:prepackRow oldDAGRows oldEP 13=true:=by decide
theorem preE14:prepackRow oldDAGRows oldEP 14=true:=by decide
end M3Graph.R09
