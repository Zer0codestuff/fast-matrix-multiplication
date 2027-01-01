import BR09OldPrepackSubblocksPack
import BR09OldPrepackTail56_0Pack
import BR09OldPrepackTail56_1Pack
import BR09OldPrepackTail56_2Pack
import BR09OldPrepackTail56_3Pack


/- SOURCE R09OldPrepackBlock56_5.lean -/
namespace M3Graph.R09
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem preBlock56_5:prepackDAGBlock stage50 oldDAGRows oldAP oldEP oldTP 56 [50,51,52,53,54,55,56,57,58,59]=true:=by
  apply prepackBlock_from_subblocks stage50 oldDAGRows oldAP oldEP oldTP 56 [50,51,52,53,54,55,56,57,58,59] [[50,51,52,53,54,55,56],[57],[58],[59]] (by decide)
  intro B hB
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hB
  rcases hB with h0|h1|h2|h3
  · subst B
    exact preTail56_0
  · subst B
    exact preTail56_1
  · subst B
    exact preTail56_2
  · subst B
    exact preTail56_3
end M3Graph.R09
