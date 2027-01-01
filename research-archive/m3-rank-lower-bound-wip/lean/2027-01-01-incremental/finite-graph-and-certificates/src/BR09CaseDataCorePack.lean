import BR09CaseSpecPack
import BR09MixedTracePack


/- SOURCE R09CaseDataCore.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent
open scoped Matrix BigOperators
structure CaseData where
  spec:CaseSpec
  projected:Array P
  trace:Array (TraceRow 0 6 55)
  diag:Array (List (Fin 12×Nat))

def caseTrace (C:CaseData) (i:Fin 55):TraceRow 0 6 55:=C.trace[i.val]?.getD []
def caseDiag (C:CaseData) (i:Fin 55):List (Fin 12×Nat):=C.diag[i.val]?.getD []
def diagGuardCheck (C:CaseData) (i:Fin 55):Bool:=
  (caseDiag C i).all fun t=>C.spec.units.contains t.1
def caseTraceCell (C:CaseData) (i j:Fin 55):Bool:=
  if j ≤ i then eqCheck (traceEntry (caseMatrix C.spec C.projected) j (caseTrace C i))
      (if i=j then factorProduct (caseDiag C i) else [])
  else true
def caseTraceRow (C:CaseData) (i:Fin 55):Bool:=
  diagGuardCheck C i && (List.finRange 55).all (caseTraceCell C i)

end M3Graph.R09Loc
