import BR09OldPrepackDataPack


/- SOURCE R09OldPrepackMatchE30.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem preE30:prepackRow oldDAGRows oldEP 30=true:=by decide
theorem preE31:prepackRow oldDAGRows oldEP 31=true:=by decide
theorem preE32:prepackRow oldDAGRows oldEP 32=true:=by decide
theorem preE33:prepackRow oldDAGRows oldEP 33=true:=by decide
theorem preE34:prepackRow oldDAGRows oldEP 34=true:=by decide
end M3Graph.R09
