import BR09OldDAGGenericSyntaxPack


/- SOURCE R09OldDAGTrace.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
theorem mixed_trace_mem (x y:Fin 3→K) (hx:∀i,x i≠0)
    (S:Submodule K (Fin 60→K)) (A:LMat 3 3 60) (tr:TraceRow 3 3 60)
    (h:∀t∈tr,(evalMat x y A).row t.1∈S):
    (fun j=>eval x y (traceEntry A j tr))∈S:=by
  induction tr with
  | nil=>exact S.zero_mem
  | cons t ts ih=>
    have he:(fun j=>eval x y (traceEntry A j (t::ts)))=
      eval x y t.2 • (evalMat x y A).row t.1+(fun j=>eval x y (traceEntry A j ts)):=by
      funext j
      simp only [traceEntry,eval_plus,eval_times x y hx,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> rfl
    rw [he]
    exact S.add_mem (S.smul_mem _ (h t (by simp))) (ih (fun u hu=>h u (by simp [hu])))


end M3Graph.R09
#print axioms M3Graph.R09.mixed_trace_mem
