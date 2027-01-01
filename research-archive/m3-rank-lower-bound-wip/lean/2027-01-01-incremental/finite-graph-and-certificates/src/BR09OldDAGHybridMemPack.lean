import BR09OldDAGHybridSpecPack


/- SOURCE R09OldDAGHybridMem.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
theorem oldDAG_memEval (A0:LMat 3 3 60) (A50:LMat 3 3 10) (E:LMat 3 3 60) (tr:Fin 60→TraceRow 3 3 60)
    (x y:Fin 3→K) (hx:∀i,x i≠0)
    (S:Submodule K (Fin 60→K)) (i:Fin 60)
    (hc:OldRowEvaluation A0 A50 E tr i x y)
    (h0:(evalMat x y A0).row i∈S)
    (hE:∀ j < i,(evalMat x y E).row j∈S):
    (evalMat x y E).row i∈S:=by
  have hm:=mixed_trace_mem x y hx S (oldDAGSourceG A0 E i) (tr i) (by
    intro t ht
    have hh:t.1 ≤ i:=hc.order t ht
    by_cases hti:t.1=i
    · have he:(evalMat x y (oldDAGSourceG A0 E i)).row t.1=(evalMat x y A0).row i:=by
        funext j
        simp [evalMat,Matrix.row,oldDAGSourceG,hti]
      rwa [he]
    · have he:(evalMat x y (oldDAGSourceG A0 E i)).row t.1=(evalMat x y E).row t.1:=by
        funext j
        simp [evalMat,Matrix.row,oldDAGSourceG,hti]
      rw [he]
      exact hE t.1 (lt_of_le_of_ne hh hti))
  have he:(fun j=>eval x y (traceEntry (oldDAGSourceG A0 E i) j (tr i)))=
      (evalMat x y E).row i:=by
    funext j
    exact hc.trace j
  rwa [he] at hm


end M3Graph.R09
#print axioms M3Graph.R09.oldDAG_memEval
