import BOffExprMemoPack


/- SOURCE AllOffdiagExprMemoProbe.lean -/
namespace M3AllOffdiag
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem exprMemoProbe:exprMemoCheck true 0 0 0=true:=by decide
theorem exprMemoProbe2:exprMemoCheck false 1 1 1=true:=by decide
end M3AllOffdiag
#print axioms M3AllOffdiag.exprMemoProbe
#print axioms M3AllOffdiag.exprMemoProbe2
