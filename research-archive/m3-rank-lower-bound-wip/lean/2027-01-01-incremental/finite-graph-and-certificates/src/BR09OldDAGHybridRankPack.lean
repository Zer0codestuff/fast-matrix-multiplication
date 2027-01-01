import BR09OldDAGHybridSpanPack
import BR09OldDAGTargetPack
import BR09OldPrefixRankPack


/- SOURCE R09OldDAGHybridRank.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
theorem old_dag_rank_lower_eval (A0:LMat 3 3 60) (A50:LMat 3 3 10) (E:LMat 3 3 60) (tr:Fin 60→TraceRow 3 3 60)
    (x y:Fin 3→K) (hx:∀i,x i≠0) (h:∀i,OldRowEvaluation A0 A50 E tr i x y):
    50+(evalMat x y A50).rank≤(evalMat x y A0).rank:=by
  have hd (i:Fin 60) (hi:i.val < 50):evalMat x y E i i=1:=old_target_diag A50 E i hi ((h i).target i) x y
  have hz (i j:Fin 60) (hj:j.val < 50) (hji:j.val < i.val):evalMat x y E i j=0:=old_target_lower A50 E i j hj hji ((h i).target j) x y
  have hS (i j:Fin 10):evalMat x y E ⟨50+i.val,by omega⟩ ⟨50+j.val,by omega⟩=evalMat x y A50 i j:=
    old_target_tail A50 E i j ((h ⟨50+i.val,by omega⟩).target ⟨50+j.val,by omega⟩) x y
  exact (echelon_prefix_rank_lower (k:=50) (l:=10) (evalMat x y E) (evalMat x y A50) hd hz hS).trans (old_dag_span_rank_eval A0 A50 E tr x y hx h)
end M3Graph.R09
#print axioms M3Graph.R09.old_dag_rank_lower_eval
