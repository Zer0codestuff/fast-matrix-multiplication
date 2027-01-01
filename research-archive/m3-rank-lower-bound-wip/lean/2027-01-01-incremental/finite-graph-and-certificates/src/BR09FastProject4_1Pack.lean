import BR09SparseCase4DataPack
import BR09FastSourceCheckPack


/- SOURCE R09FastProject4_1.lean -/
namespace M3Graph.R09Loc.Case4
open Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fastProject1:∀b c:Fin 6, fastProjectedCell spec4 canonicalBase case4.projected 1 b c=true:=by decide
end M3Graph.R09Loc.Case4
