import BR09OldPrepackEAllPack
import BR09OldPrepackMatchA45Pack
import BR09OldPrepackMatchA50Pack
import BR09OldPrepackMatchA55Pack
import BR09OldPrepackCheck46Pack
import BR09OldPrepackBlockRow48Pack
import BR09OldPrepackBlockRow49Pack
import BR09OldPrepackBlockRow50Pack
import BR09OldPrepackBlockRow51Pack
import BR09OldPrepackCheck52Pack
import BR09OldPrepackBlockRow54Pack
import BR09OldPrepackBlockRow55Pack
import BR09OldPrepackBlockRow56Pack
import BR09OldPrepackBlockRow57Pack
import BR09OldPrepackBlockRow58Pack
import BR09OldPrepackBlockRow59Pack
import BR09OldDAGHybridSpecPack


/- SOURCE R09OldPrepackRows2.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem preOld_rows2 (x y:Fin 3→K) (hx:∀i,x i≠0) (i:Fin 14):
    OldRowEvaluation stage0 stage50 oldDAGRows oldDAGTrace ⟨46+i.val,by omega⟩ x y:=by
  fin_cases i
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 46 x y hx preA46 preE_all preDAG46
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 47 x y hx preA47 preE_all preDAG47
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 48 x y hx preA48 preE_all preDAG48
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 49 x y hx preA49 preE_all preDAG49
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 50 x y hx preA50 preE_all preDAG50
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 51 x y hx preA51 preE_all preDAG51
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 52 x y hx preA52 preE_all preDAG52
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 53 x y hx preA53 preE_all preDAG53
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 54 x y hx preA54 preE_all preDAG54
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 55 x y hx preA55 preE_all preDAG55
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 56 x y hx preA56 preE_all preDAG56
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 57 x y hx preA57 preE_all preDAG57
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 58 x y hx preA58 preE_all preDAG58
  · exact prepack_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 59 x y hx preA59 preE_all preDAG59
end M3Graph.R09
#print axioms M3Graph.R09.preOld_rows2
