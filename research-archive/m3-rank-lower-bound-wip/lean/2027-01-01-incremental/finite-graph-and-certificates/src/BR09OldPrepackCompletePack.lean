import BR09OldDAGHybridRankPack
import BR09OldPrepackRows0Pack
import BR09OldPrepackRows1Pack
import BR09OldPrepackRows2Pack


/- SOURCE R09OldPrepackComplete.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem preOld_rows (x y:Fin 3→K) (hx:∀i,x i≠0) (i:Fin 60):
    OldRowEvaluation stage0 stage50 oldDAGRows oldDAGTrace i x y:=by
  by_cases h40:i.val < 40
  · let j:Fin 40:=⟨i.val,h40⟩
    have he:(⟨j.val,by have :=j.isLt;omega⟩:Fin 60)=i:=Fin.ext rfl
    exact he ▸ preOld_rows0 x y j
  by_cases h46:i.val < 46
  · let j:Fin 6:=⟨i.val-40,by omega⟩
    have he:(⟨40+j.val,by have :=j.isLt;omega⟩:Fin 60)=i:=by
      apply Fin.ext
      change 40+(i.val-40)=i.val
      omega
    exact he ▸ preOld_rows1 x y hx j
  · let j:Fin 14:=⟨i.val-46,by omega⟩
    have he:(⟨46+j.val,by have :=j.isLt;omega⟩:Fin 60)=i:=by
      apply Fin.ext
      change 46+(i.val-46)=i.val
      omega
    exact he ▸ preOld_rows2 x y hx j

theorem old50_rank_lower_sparse (x y:Fin 3→K) (hx:∀i,x i≠0):
    50+(evalMat x y stage50).rank≤(evalMat x y stage0).rank:=by
  exact old_dag_rank_lower_eval stage0 stage50 oldDAGRows oldDAGTrace x y hx (preOld_rows x y hx)
end M3Graph.R09
#print axioms M3Graph.R09.old50_rank_lower_sparse
