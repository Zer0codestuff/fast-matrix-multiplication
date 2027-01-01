import HighMemoData44
namespace M3Graph
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem rowMemo44_eq_5:rowMemo44 5=hitRows44Data.map (rowChoices 4 5):=by apply beq_iff_eq.mp;decide
#print axioms rowMemo44_eq_5
end M3Graph
