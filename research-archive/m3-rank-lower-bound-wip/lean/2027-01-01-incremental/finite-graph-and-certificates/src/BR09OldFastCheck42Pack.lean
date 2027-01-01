import BR09OldDAGDataPack
import BR09OldFastTracePack


/- SOURCE R09OldFastCheck42.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fastDagCheck42:oldFastDAGCheckG stage0 stage50 oldDAGRows oldDAGTrace 42=true:=by decide
theorem fastDagCheck43:oldFastDAGCheckG stage0 stage50 oldDAGRows oldDAGTrace 43=true:=by decide
end M3Graph.R09
