import BR09OldDAGDataPack
import BR09OldFastTracePack


/- SOURCE R09OldFastCheck40.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fastDagCheck40:oldFastDAGCheckG stage0 stage50 oldDAGRows oldDAGTrace 40=true:=by decide
theorem fastDagCheck41:oldFastDAGCheckG stage0 stage50 oldDAGRows oldDAGTrace 41=true:=by decide
end M3Graph.R09
