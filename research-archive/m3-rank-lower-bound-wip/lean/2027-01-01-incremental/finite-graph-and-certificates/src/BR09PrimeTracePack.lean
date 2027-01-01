import BR09PrimeKeyPack
import BR09MixedTracePack


/- SOURCE R09PrimeTrace.lean -/
namespace M3Graph.R09Loc.Fast
open scoped BigOperators Matrix
open M3MixedLaurent
variable {K:Type*} [Field K]
abbrev FastTrace (n:Nat):=List (Fin n×FastPoly)
def packTrace {n:Nat} (R:TraceRow 0 6 n):FastTrace n:=R.map fun t=>(t.1,pack t.2)

def fastTraceEntry {n:Nat} (A:Fin n→Fin n→FastPoly) (j:Fin n):FastTrace n→FastPoly
  | []=>[]
  | t::ts=>add (mul t.2 (A t.1 j)) (fastTraceEntry A j ts)

theorem eval_fastTraceEntry {n:Nat} (x:Fin 6→K) (A:LMat 0 6 n) (j:Fin n) (R:TraceRow 0 6 n):
    fastEval x (fastTraceEntry (fun a b=>pack (A a b)) j (packTrace R))=evalP x (traceEntry A j R):=by
  induction R with
  | nil=>rfl
  | cons t ts ih=>
    change fastEval x (add (mul (pack t.2) (pack (A t.1 j))) (fastTraceEntry (fun a b=>pack (A a b)) j (packTrace ts)))=
      evalP x (plus (times t.2 (A t.1 j)) (traceEntry A j ts))
    rw [eval_add,eval_mul,eval_pack,eval_pack,ih,evalP_plus,evalP_times]

end M3Graph.R09Loc.Fast
#print axioms M3Graph.R09Loc.Fast.eval_fastTraceEntry
