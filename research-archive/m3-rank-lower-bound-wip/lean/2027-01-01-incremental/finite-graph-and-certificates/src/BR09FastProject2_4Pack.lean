import BR09SparseCase2DataPack
import BR09FastSourceCheckPack


/- SOURCE R09FastProject2_4.lean -/
namespace M3Graph.R09Loc.Case2
open Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fastProject4:∀b c:Fin 6, fastProjectedCell spec2 canonicalBase case2.projected 4 b c=true:=by decide
end M3Graph.R09Loc.Case2
