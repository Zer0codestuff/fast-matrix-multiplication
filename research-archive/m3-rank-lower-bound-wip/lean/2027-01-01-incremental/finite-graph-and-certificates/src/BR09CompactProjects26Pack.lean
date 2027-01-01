import BR09SparseCase26DataPack
import BR09FastSourceCheckPack


/- SOURCE R09CompactProjects26.lean -/
namespace M3Graph.R09Loc.Case26
open Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem compactProject0:∀b c:Fin 6, fastProjectedCell spec26 canonicalBase case26.projected 0 b c=true:=by decide
theorem compactProject1:∀b c:Fin 6, fastProjectedCell spec26 canonicalBase case26.projected 1 b c=true:=by decide
theorem compactProject2:∀b c:Fin 6, fastProjectedCell spec26 canonicalBase case26.projected 2 b c=true:=by decide
theorem compactProject3:∀b c:Fin 6, fastProjectedCell spec26 canonicalBase case26.projected 3 b c=true:=by decide
theorem compactProject4:∀b c:Fin 6, fastProjectedCell spec26 canonicalBase case26.projected 4 b c=true:=by decide
end M3Graph.R09Loc.Case26
