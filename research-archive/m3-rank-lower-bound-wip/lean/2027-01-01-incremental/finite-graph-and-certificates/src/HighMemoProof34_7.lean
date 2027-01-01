import HighMemoData34
namespace M3Graph
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem rowMemo34_eq_7:rowMemo34 7=hitRows34Data.map (rowChoices 4 7):=by apply beq_iff_eq.mp;decide
#print axioms rowMemo34_eq_7
end M3Graph
