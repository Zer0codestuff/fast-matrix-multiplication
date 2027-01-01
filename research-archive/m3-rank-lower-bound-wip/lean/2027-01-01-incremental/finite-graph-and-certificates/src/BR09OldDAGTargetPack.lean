import BR09OldDAGGenericSyntaxPack


/- SOURCE R09OldDAGTarget.lean -/
namespace M3Graph.R09
open M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
theorem old_target_diag (A50:LMat 3 3 10) (E:LMat 3 3 60) (i:Fin 60) (hi:i.val < 50)
    (h:oldDAGTargetCellG A50 E i i=true) (x y:Fin 3→K):evalMat x y E i i=1:=by
  unfold oldDAGTargetCellG at h
  rw [if_pos ⟨hi,le_rfl⟩,if_pos rfl] at h
  exact (eqCheck_correct x y h).trans (eval_one x y)

theorem old_target_lower (A50:LMat 3 3 10) (E:LMat 3 3 60) (i j:Fin 60) (hj:j.val < 50) (hji:j.val < i.val)
    (h:oldDAGTargetCellG A50 E i j=true) (x y:Fin 3→K):evalMat x y E i j=0:=by
  have hn:i≠j:=fun h=>by rw [h] at hji;omega
  unfold oldDAGTargetCellG at h
  rw [if_pos ⟨hj,hji.le⟩,if_neg hn] at h
  exact (eqCheck_correct x y h).trans (by rfl)

theorem old_target_tail (A50:LMat 3 3 10) (E:LMat 3 3 60) (i j:Fin 10)
    (h:oldDAGTargetCellG A50 E ⟨50+i.val,by omega⟩ ⟨50+j.val,by omega⟩=true) (x y:Fin 3→K):
    evalMat x y E ⟨50+i.val,by omega⟩ ⟨50+j.val,by omega⟩=evalMat x y A50 i j:=by
  have hno:¬(50+j.val < 50 ∧ 50+j.val ≤ 50+i.val):=by omega
  have hi:50≤50+i.val:=by omega
  have hj:50≤50+j.val:=by omega
  unfold oldDAGTargetCellG at h
  rw [if_neg hno,dif_pos hi,dif_pos hj] at h
  have ei:(⟨50+i.val-50,by omega⟩:Fin 10)=i:=by ext;simp
  have ej:(⟨50+j.val-50,by omega⟩:Fin 10)=j:=by ext;simp
  rw [ei,ej] at h
  exact eqCheck_correct x y h
end M3Graph.R09
#print axioms M3Graph.R09.old_target_diag
#print axioms M3Graph.R09.old_target_lower
#print axioms M3Graph.R09.old_target_tail
