import BR09OldFastCheck40Pack
import BR09OldFastCheck42Pack
import BR09OldFastCheck44Pack
import BR09OldDAGHybridSpecPack


/- SOURCE R09OldPrepackRows1.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem preOld_rows1 (x y:Fin 3→K) (hx:∀i,x i≠0) (i:Fin 6):
    OldRowEvaluation stage0 stage50 oldDAGRows oldDAGTrace ⟨40+i.val,by omega⟩ x y:=by
  fin_cases i
  · exact fast_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 40 x y hx fastDagCheck40
  · exact fast_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 41 x y hx fastDagCheck41
  · exact fast_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 42 x y hx fastDagCheck42
  · exact fast_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 43 x y hx fastDagCheck43
  · exact fast_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 44 x y hx fastDagCheck44
  · exact fast_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 45 x y hx fastDagCheck45
end M3Graph.R09
#print axioms M3Graph.R09.preOld_rows1
