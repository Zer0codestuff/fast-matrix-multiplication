import BR09ZeroSliceSyntaxPack


/- SOURCE R09ZeroSliceCheck0.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem zeroCell0:∀b c:Fin 6,zeroCellCheck 0 b c=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ZeroSliceCheck1.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem zeroCell1:∀b c:Fin 6,zeroCellCheck 1 b c=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ZeroSliceCheck2.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem zeroCell2:∀b c:Fin 6,zeroCellCheck 2 b c=true:=by decide
end M3Graph.R09Loc
