import BR09ThinDataPack


/- SOURCE R09ThinCheck3.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem thinCheck3:thinChecks true 0=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ThinCheck4.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem thinCheck4:thinChecks true 1=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ThinCheck5.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem thinCheck5:thinChecks true 2=true:=by decide
end M3Graph.R09Loc
