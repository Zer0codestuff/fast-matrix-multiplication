import HighMemoData34
namespace M3Graph
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem rowMemo34_eq_12:rowMemo34 12=hitRows34Data.map (rowChoices 4 12):=by apply beq_iff_eq.mp;decide
#print axioms rowMemo34_eq_12
end M3Graph
