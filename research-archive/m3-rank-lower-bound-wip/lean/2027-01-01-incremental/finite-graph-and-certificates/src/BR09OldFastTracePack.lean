import BR09OldFastShiftPack
import BR09OldDAGGenericSyntaxPack
import BR09FastSparseCorePack


/- SOURCE R09OldFastTrace.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open M3Graph.R09Loc.Fast
open scoped BigOperators
variable {K:Type*} [Field K]

/-- The data use signed radix digits with offset eight; all actual
polynomial exponents are still guarded by shiftBound. -/
def oldFastTraceEntry (A:LMat 3 3 60) (j:Fin 60):TraceRow 3 3 60→FastPoly
  | []=>[]
  | t::ts=>mergeAdd (mergeMul (shiftPoly 8 t.2) (shiftPoly 8 (A t.1 j))) (oldFastTraceEntry A j ts)
def oldFastTraceGuard (A:LMat 3 3 60) (j:Fin 60) (tr:TraceRow 3 3 60):Bool:=
  tr.all (fun t=>shiftBound 8 t.2 && shiftBound 8 (A t.1 j))
theorem oldFastTrace_eval (x y:Fin 3→K) (hx:∀i,x i≠0) (A:LMat 3 3 60) (j:Fin 60) (tr:TraceRow 3 3 60)
    (h:oldFastTraceGuard A j tr=true):
    fastEval (Fin.append x y) (oldFastTraceEntry A j tr)=shiftScale x 16*eval x y (traceEntry A j tr):=by
  induction tr with
  | nil=>simp [oldFastTraceEntry,traceEntry,fastEval,eval]
  | cons t ts ih=>
    have ht:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t (by simp))
    have hs:oldFastTraceGuard A j ts=true:=List.all_eq_true.mpr (fun u hu=>List.all_eq_true.mp h u (by simp [hu]))
    simp only [oldFastTraceEntry,mergeAdd_eval,mergeMul_eval,traceEntry,eval_plus,eval_times x y hx]
    rw [shiftPoly_eval x y hx _ _ ht.1,shiftPoly_eval x y hx _ _ ht.2,ih hs]
    have he:shiftScale x 16=shiftScale x 8*shiftScale x 8:=shiftScale_add x 8 8
    rw [he]
    ring

def oldFastCellCheck (A E:LMat 3 3 60) (tr:Fin 60→TraceRow 3 3 60) (i j:Fin 60):Bool:=
  oldFastTraceGuard (oldDAGSourceG A E i) j (tr i) && shiftBound 16 (E i j) &&
  fastEq (oldFastTraceEntry (oldDAGSourceG A E i) j (tr i)) (shiftPoly 16 (E i j))
theorem oldFastCell_sound (A E:LMat 3 3 60) (tr:Fin 60→TraceRow 3 3 60) (i j:Fin 60)
    (h:oldFastCellCheck A E tr i j=true) (x y:Fin 3→K) (hx:∀k,x k≠0):
    eval x y (traceEntry (oldDAGSourceG A E i) j (tr i))=eval x y (E i j):=by
  have hp:=Bool.and_eq_true_iff.mp h
  have hq:=Bool.and_eq_true_iff.mp hp.1
  have he:=fastEq_sound (Fin.append x y) hp.2
  rw [oldFastTrace_eval x y hx _ _ _ hq.1,shiftPoly_eval x y hx _ _ hq.2] at he
  exact mul_left_cancel₀ (shiftScale_ne x hx 16) he

def oldFastDAGCheckG (A0:LMat 3 3 60) (A50:LMat 3 3 10) (E:LMat 3 3 60) (tr:Fin 60→TraceRow 3 3 60) (i:Fin 60):Bool:=
  ((tr i).all fun t=>t.1 ≤ i) &&
  ((List.finRange 60).all (oldFastCellCheck A0 E tr i)) &&
  ((List.finRange 60).all (oldDAGTargetCellG A50 E i))
end M3Graph.R09
#print axioms M3Graph.R09.oldFastCell_sound
