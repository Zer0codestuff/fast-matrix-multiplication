import HighMemoData34
namespace M3Graph
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem rowMemo34_eq_14:rowMemo34 14=hitRows34Data.map (rowChoices 4 14):=by apply beq_iff_eq.mp;decide
#print axioms rowMemo34_eq_14
end M3Graph
