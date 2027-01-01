import BR09OldDAGCheck0Pack
import BR09OldDAGCheck5Pack
import BR09OldDAGCheck10Pack
import BR09OldDAGCheck15Pack
import BR09OldDAGCheck20Pack
import BR09OldDAGCheck25Pack
import BR09OldDAGCheck30Pack
import BR09OldDAGCheck35Pack
import BR09OldDAGHybridSpecPack


/- SOURCE R09OldPrepackRows0.lean -/
namespace M3Graph.R09
open M3MixedLaurent
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem preOld_rows0 (x y:Fin 3→K) (i:Fin 40):
    OldRowEvaluation stage0 stage50 oldDAGRows oldDAGTrace ⟨i.val,by omega⟩ x y:=by
  fin_cases i
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 0 x y dagCheck0
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 1 x y dagCheck1
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 2 x y dagCheck2
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 3 x y dagCheck3
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 4 x y dagCheck4
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 5 x y dagCheck5
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 6 x y dagCheck6
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 7 x y dagCheck7
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 8 x y dagCheck8
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 9 x y dagCheck9
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 10 x y dagCheck10
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 11 x y dagCheck11
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 12 x y dagCheck12
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 13 x y dagCheck13
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 14 x y dagCheck14
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 15 x y dagCheck15
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 16 x y dagCheck16
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 17 x y dagCheck17
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 18 x y dagCheck18
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 19 x y dagCheck19
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 20 x y dagCheck20
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 21 x y dagCheck21
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 22 x y dagCheck22
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 23 x y dagCheck23
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 24 x y dagCheck24
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 25 x y dagCheck25
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 26 x y dagCheck26
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 27 x y dagCheck27
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 28 x y dagCheck28
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 29 x y dagCheck29
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 30 x y dagCheck30
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 31 x y dagCheck31
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 32 x y dagCheck32
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 33 x y dagCheck33
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 34 x y dagCheck34
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 35 x y dagCheck35
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 36 x y dagCheck36
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 37 x y dagCheck37
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 38 x y dagCheck38
  · exact old_row_evaluation stage0 stage50 oldDAGRows oldDAGTrace 39 x y dagCheck39
end M3Graph.R09
#print axioms M3Graph.R09.preOld_rows0
