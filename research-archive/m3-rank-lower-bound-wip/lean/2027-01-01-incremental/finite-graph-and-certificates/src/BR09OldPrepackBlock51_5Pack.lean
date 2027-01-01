import BR09OldPrepackSubblocksPack
import BR09OldPrepackTail51_0Pack
import BR09OldPrepackTail51_1Pack


/- SOURCE R09OldPrepackBlock51_5.lean -/
namespace M3Graph.R09
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem preBlock51_5:prepackDAGBlock stage50 oldDAGRows oldAP oldEP oldTP 51 [50,51,52,53,54,55,56,57,58,59]=true:=by
  apply prepackBlock_from_subblocks stage50 oldDAGRows oldAP oldEP oldTP 51 [50,51,52,53,54,55,56,57,58,59] [[50,51,52,53,54,55,56,57,58],[59]] (by decide)
  intro B hB
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hB
  rcases hB with h0|h1
  · subst B
    exact preTail51_0
  · subst B
    exact preTail51_1
end M3Graph.R09
