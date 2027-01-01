import BR09ResidualAffineSyntaxPack


/- SOURCE R09ResidualAffineCheck3.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem residualAffine3:∀b c:Fin 6,residualAffineCheck 3 b c=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ResidualAffineCheck4.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem residualAffine4:∀b c:Fin 6,residualAffineCheck 4 b c=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ResidualAffineCheck5.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem residualAffine5:∀b c:Fin 6,residualAffineCheck 5 b c=true:=by decide
end M3Graph.R09Loc
