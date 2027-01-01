import BR09ZeroSliceSyntaxPack


/- SOURCE R09ZeroSliceCheck3.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem zeroCell3:∀b c:Fin 6,zeroCellCheck 3 b c=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ZeroSliceCheck4.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem zeroCell4:∀b c:Fin 6,zeroCellCheck 4 b c=true:=by decide
end M3Graph.R09Loc

/- SOURCE R09ZeroSliceCheck5.lean -/
namespace M3Graph.R09Loc
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem zeroCell5:∀b c:Fin 6,zeroCellCheck 5 b c=true:=by decide
end M3Graph.R09Loc
