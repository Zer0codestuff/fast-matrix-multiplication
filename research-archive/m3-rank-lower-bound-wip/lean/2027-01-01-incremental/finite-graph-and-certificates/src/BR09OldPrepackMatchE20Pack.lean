import BR09OldPrepackDataPack


/- SOURCE R09OldPrepackMatchE20.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem preE20:prepackRow oldDAGRows oldEP 20=true:=by decide
theorem preE21:prepackRow oldDAGRows oldEP 21=true:=by decide
theorem preE22:prepackRow oldDAGRows oldEP 22=true:=by decide
theorem preE23:prepackRow oldDAGRows oldEP 23=true:=by decide
theorem preE24:prepackRow oldDAGRows oldEP 24=true:=by decide
end M3Graph.R09
