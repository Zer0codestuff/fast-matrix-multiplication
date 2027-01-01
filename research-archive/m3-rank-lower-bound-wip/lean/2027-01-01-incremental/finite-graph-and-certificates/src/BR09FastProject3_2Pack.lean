import BR09SparseCase3DataPack
import BR09FastSourceCheckPack


/- SOURCE R09FastProject3_2.lean -/
namespace M3Graph.R09Loc.Case3
open Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fastProject2:∀b c:Fin 6, fastProjectedCell spec3 canonicalBase case3.projected 2 b c=true:=by decide
end M3Graph.R09Loc.Case3
