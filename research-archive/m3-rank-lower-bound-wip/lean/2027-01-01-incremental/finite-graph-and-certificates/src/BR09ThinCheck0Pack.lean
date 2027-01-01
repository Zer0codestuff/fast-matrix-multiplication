import BR09ThinDataPack


/- SOURCE R09ThinCheck0.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem thinCheck0:thinChecks false 0=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ThinCheck1.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem thinCheck1:thinChecks false 1=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ThinCheck2.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem thinCheck2:thinChecks false 2=true:=by decide
end M3Graph.R09Loc
