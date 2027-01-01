import HighMemoProof44_3
import HighMemoProof44_5
import HighMemoProof44_6
import HighMemoProof44_7
import HighMemoProof44_9
import HighMemoProof44_10
import HighMemoProof44_11
import HighMemoProof44_12
import HighMemoProof44_13
import HighMemoProof44_14
namespace M3Graph
theorem rowMemo44_exact (u:Nat) (hu:u∈hitMasks 4):rowMemo44 u=hitRows44Data.map (rowChoices 4 u):=by
  have h:hitMasks 4=[3, 5, 6, 7, 9, 10, 11, 12, 13, 14]:=by decide
  rw [h] at hu
  simp at hu
  rcases hu with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · subst u
    exact rowMemo44_eq_3
  · subst u
    exact rowMemo44_eq_5
  · subst u
    exact rowMemo44_eq_6
  · subst u
    exact rowMemo44_eq_7
  · subst u
    exact rowMemo44_eq_9
  · subst u
    exact rowMemo44_eq_10
  · subst u
    exact rowMemo44_eq_11
  · subst u
    exact rowMemo44_eq_12
  · subst u
    exact rowMemo44_eq_13
  · subst u
    exact rowMemo44_eq_14
end M3Graph
#print axioms M3Graph.rowMemo44_exact
