import BR09MixedTracePack


/- SOURCE R09OldDAGGenericSyntax.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

/-- Compact Laurent row certificate, now referencing earlier normalized
echelon rows rather than expanding into original rows. -/
def oldDAGSourceG (A0 E:LMat 3 3 60) (i:Fin 60):LMat 3 3 60:=
  fun k j=>if k=i then A0 i j else E k j

def oldDAGTargetCellG (A50:LMat 3 3 10) (E:LMat 3 3 60) (i j:Fin 60):Bool:=
  if j.val < 50 ∧ j.val ≤ i.val then
    eqCheck (E i j) (if i=j then one 3 3 else [])
  else if hi:i.val≥50 then if hj:j.val≥50 then
    eqCheck (E i j) (A50 ⟨i.val-50,by omega⟩ ⟨j.val-50,by omega⟩)
    else true else true

def oldDAGCheckG (A0:LMat 3 3 60) (A50:LMat 3 3 10) (E:LMat 3 3 60) (tr:Fin 60→TraceRow 3 3 60) (i:Fin 60):Bool:=
  ((tr i).all fun t=>t.1 ≤ i) &&
  ((List.finRange 60).all fun j=>eqCheck (traceEntry (oldDAGSourceG A0 E i) j (tr i)) (E i j)) &&
  ((List.finRange 60).all fun j=>oldDAGTargetCellG A50 E i j)

end M3Graph.R09
