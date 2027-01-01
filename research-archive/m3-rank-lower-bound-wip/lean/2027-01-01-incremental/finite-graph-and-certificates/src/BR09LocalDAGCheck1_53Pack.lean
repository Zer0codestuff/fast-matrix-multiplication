import BR09LocalDAGData1Pack


/- SOURCE R09LocalDAGCheck1_53.lean -/
namespace M3Graph.R09Loc.Case1
open Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem localRow53:localCheck case1 sparseTable1 localDAG1 53=true:=by decide
theorem localRow54:localCheck case1 sparseTable1 localDAG1 54=true:=by decide
end M3Graph.R09Loc.Case1
