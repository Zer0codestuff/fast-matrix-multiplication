import BR09OldDAGDataPack
import BR09OldFastTracePack


/- SOURCE R09OldFastCheck44.lean -/
namespace M3Graph.R09
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fastDagCheck44:oldFastDAGCheckG stage0 stage50 oldDAGRows oldDAGTrace 44=true:=by decide
theorem fastDagCheck45:oldFastDAGCheckG stage0 stage50 oldDAGRows oldDAGTrace 45=true:=by decide
end M3Graph.R09
