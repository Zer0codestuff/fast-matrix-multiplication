import HighMemoData44
namespace M3Graph
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem rowMemo44_eq_9:rowMemo44 9=hitRows44Data.map (rowChoices 4 9):=by apply beq_iff_eq.mp;decide
#print axioms rowMemo44_eq_9
end M3Graph
