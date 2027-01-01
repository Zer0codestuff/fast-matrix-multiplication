import BR09LocalDAGData3Pack


/- SOURCE R09LocalDAGCheck3_45.lean -/
namespace M3Graph.R09Loc.Case3
open Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem localRow45:localCheck case3 sparseTable3 localDAG3 45=true:=by decide
theorem localRow46:localCheck case3 sparseTable3 localDAG3 46=true:=by decide
theorem localRow47:localCheck case3 sparseTable3 localDAG3 47=true:=by decide
theorem localRow48:localCheck case3 sparseTable3 localDAG3 48=true:=by decide
theorem localRow49:localCheck case3 sparseTable3 localDAG3 49=true:=by decide
end M3Graph.R09Loc.Case3
