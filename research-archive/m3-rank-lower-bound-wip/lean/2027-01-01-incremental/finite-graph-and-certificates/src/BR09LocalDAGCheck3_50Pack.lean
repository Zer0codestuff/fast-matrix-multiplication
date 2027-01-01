import BR09LocalDAGData3Pack


/- SOURCE R09LocalDAGCheck3_50.lean -/
namespace M3Graph.R09Loc.Case3
open Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem localRow50:localCheck case3 sparseTable3 localDAG3 50=true:=by decide
theorem localRow51:localCheck case3 sparseTable3 localDAG3 51=true:=by decide
theorem localRow52:localCheck case3 sparseTable3 localDAG3 52=true:=by decide
theorem localRow53:localCheck case3 sparseTable3 localDAG3 53=true:=by decide
theorem localRow54:localCheck case3 sparseTable3 localDAG3 54=true:=by decide
end M3Graph.R09Loc.Case3
