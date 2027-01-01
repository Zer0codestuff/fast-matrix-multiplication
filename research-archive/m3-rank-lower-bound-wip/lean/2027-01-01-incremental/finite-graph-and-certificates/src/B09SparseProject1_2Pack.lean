import BR09SparseCase1DataPack


/- SOURCE R09SparseProject1_2.lean -/
namespace M3Graph.R09Loc.Case1
open Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem project2:∀b c:Fin 6, projectedCell spec1 canonicalBase case1.projected 2 b c=true:=by decide
theorem project3:∀b c:Fin 6, projectedCell spec1 canonicalBase case1.projected 3 b c=true:=by decide
end M3Graph.R09Loc.Case1
