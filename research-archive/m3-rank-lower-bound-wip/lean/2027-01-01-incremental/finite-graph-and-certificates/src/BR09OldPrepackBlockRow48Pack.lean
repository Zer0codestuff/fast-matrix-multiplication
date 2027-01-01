import BR09OldPrepackBlock48_0Pack
import BR09OldPrepackFront48_0Pack
import BR09OldPrepackFront48_1Pack
import BR09OldPrepackBlock48_5Pack


/- SOURCE R09OldPrepackBlockRow48.lean -/
namespace M3Graph.R09
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem preDAG48:prepackDAGCheck stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 48=true:=by
  apply prepackDAG_from_blocks stage50 oldDAGRows oldDAGTrace oldAP oldEP oldTP 48 [[0,1,2,3,4,5,6,7,8,9],[10,11,12,13,14,15,16,17,18,19],[20,21,22,23,24,25,26,27,28,29],[30,31,32,33,34,35,36,37,38,39],[40,41,42,43,44,45,46,47,48,49],[50,51,52,53,54,55,56,57,58,59]] (by decide) (by decide) (by decide)
  intro L hL
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hL
  rcases hL with h0|h1|h2|h3|h4|h5
  · subst L
    exact preBlock48_0
  · subst L
    exact preBlock48_1
  · subst L
    exact preBlock48_2
  · subst L
    exact preBlock48_3
  · subst L
    exact preBlock48_4
  · subst L
    exact preBlock48_5
end M3Graph.R09
