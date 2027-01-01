import BR09OldPrepackDataPack


/- SOURCE R09OldPrepackMatchE40.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem preE40:prepackRow oldDAGRows oldEP 40=true:=by decide
theorem preE41:prepackRow oldDAGRows oldEP 41=true:=by decide
theorem preE42:prepackRow oldDAGRows oldEP 42=true:=by decide
theorem preE43:prepackRow oldDAGRows oldEP 43=true:=by decide
theorem preE44:prepackRow oldDAGRows oldEP 44=true:=by decide
end M3Graph.R09
