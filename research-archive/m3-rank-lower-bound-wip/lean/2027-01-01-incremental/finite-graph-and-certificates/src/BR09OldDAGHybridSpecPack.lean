import BR09OldDAGTracePack
import BR09OldFastTracePack


/- SOURCE R09OldDAGHybridSpec.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
/-- Common semantic row certificate shared by the old exact list checker
and the new exact shifted-prime checker. Target checks are unchanged. -/
structure OldRowEvaluation (A0:LMat 3 3 60) (A50:LMat 3 3 10) (E:LMat 3 3 60)
    (tr:Fin 60→TraceRow 3 3 60) (i:Fin 60) (x y:Fin 3→K) : Prop where
  order:∀t∈tr i,t.1 ≤ i
  trace:∀j,eval x y (traceEntry (oldDAGSourceG A0 E i) j (tr i))=eval x y (E i j)
  target:∀j,oldDAGTargetCellG A50 E i j=true

theorem old_row_evaluation (A0:LMat 3 3 60) (A50:LMat 3 3 10) (E:LMat 3 3 60)
    (tr:Fin 60→TraceRow 3 3 60) (i:Fin 60) (x y:Fin 3→K) (h:oldDAGCheckG A0 A50 E tr i=true):
    OldRowEvaluation A0 A50 E tr i x y:=by
  have hh:=Bool.and_eq_true_iff.mp h
  have hp:=Bool.and_eq_true_iff.mp hh.1
  exact ⟨fun t ht=>by simpa using List.all_eq_true.mp hp.1 t ht,
    fun j=>eqCheck_correct x y (List.all_eq_true.mp hp.2 j (by simp)),
    fun j=>List.all_eq_true.mp hh.2 j (by simp)⟩

theorem fast_row_evaluation (A0:LMat 3 3 60) (A50:LMat 3 3 10) (E:LMat 3 3 60)
    (tr:Fin 60→TraceRow 3 3 60) (i:Fin 60) (x y:Fin 3→K) (hx:∀k,x k≠0)
    (h:oldFastDAGCheckG A0 A50 E tr i=true):OldRowEvaluation A0 A50 E tr i x y:=by
  have hh:=Bool.and_eq_true_iff.mp h
  have hp:=Bool.and_eq_true_iff.mp hh.1
  exact ⟨fun t ht=>by simpa using List.all_eq_true.mp hp.1 t ht,
    fun j=>oldFastCell_sound A0 E tr i j (List.all_eq_true.mp hp.2 j (by simp)) x y hx,
    fun j=>List.all_eq_true.mp hh.2 j (by simp)⟩
end M3Graph.R09
#print axioms M3Graph.R09.old_row_evaluation
#print axioms M3Graph.R09.fast_row_evaluation
