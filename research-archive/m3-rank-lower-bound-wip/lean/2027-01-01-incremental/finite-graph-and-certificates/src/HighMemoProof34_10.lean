import HighMemoData34
namespace M3Graph
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem rowMemo34_eq_10:rowMemo34 10=hitRows34Data.map (rowChoices 4 10):=by apply beq_iff_eq.mp;decide
#print axioms rowMemo34_eq_10
end M3Graph
