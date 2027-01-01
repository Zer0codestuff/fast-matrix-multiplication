import BR09OldDAGHybridMemPack


/- SOURCE R09OldDAGHybridSpan.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
theorem old_dag_span_rank_eval (A0:LMat 3 3 60) (A50:LMat 3 3 10) (E:LMat 3 3 60) (tr:Fin 60→TraceRow 3 3 60)
    (x y:Fin 3→K) (hx:∀i,x i≠0)
    (h:∀i,OldRowEvaluation A0 A50 E tr i x y):
    (evalMat x y E).rank≤(evalMat x y A0).rank:=by
  let A:=evalMat x y A0
  let B:=evalMat x y E
  let S:Submodule K (Fin 60→K):=Submodule.span K (Set.range A.row)
  have he (n:Nat):∀i:Fin 60,i.val=n→B.row i∈S:=by
    induction n using Nat.strong_induction_on with
    | ind n ih=>
      intro i hi
      apply oldDAG_memEval A0 A50 E tr x y hx S i (h i)
      · exact Submodule.subset_span (Set.mem_range_self i)
      · intro j hj
        exact ih j.val (by change j.val < i.val at hj;omega) j rfl
  have hh:Submodule.span K (Set.range B.row)≤S:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact he i.val i rfl
  have hmono:=Submodule.finrank_mono hh
  change Module.finrank K (Submodule.span K (Set.range B.row))≤
      Module.finrank K (Submodule.span K (Set.range A.row)) at hmono
  rw [Matrix.finrank_span_range_row,Matrix.finrank_span_range_row] at hmono
  exact hmono
end M3Graph.R09
#print axioms M3Graph.R09.old_dag_span_rank_eval
