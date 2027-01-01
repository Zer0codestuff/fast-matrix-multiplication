import HighMemoData44
namespace M3Graph
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem rowMemo44_eq_14:rowMemo44 14=hitRows44Data.map (rowChoices 4 14):=by apply beq_iff_eq.mp;decide
#print axioms rowMemo44_eq_14
end M3Graph
