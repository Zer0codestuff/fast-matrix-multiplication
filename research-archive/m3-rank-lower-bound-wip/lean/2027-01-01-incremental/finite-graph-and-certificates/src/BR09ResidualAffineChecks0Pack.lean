import BR09ResidualAffineSyntaxPack


/- SOURCE R09ResidualAffineCheck0.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem residualAffine0:∀b c:Fin 6,residualAffineCheck 0 b c=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ResidualAffineCheck1.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem residualAffine1:∀b c:Fin 6,residualAffineCheck 1 b c=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ResidualAffineCheck2.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem residualAffine2:∀b c:Fin 6,residualAffineCheck 2 b c=true:=by decide
end M3Graph.R09Loc
