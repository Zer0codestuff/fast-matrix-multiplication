import BR09OldPrepackCorePack


/- SOURCE R09OldPrepackDataCore.lean -/
namespace M3Graph.R09
open M3Graph.R09Loc.Fast
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rawOldPoly (r:List (Nat×ℤ)):FastPoly:=r.map fun t=>rawKeyTerm t.1 t.2
end M3Graph.R09
