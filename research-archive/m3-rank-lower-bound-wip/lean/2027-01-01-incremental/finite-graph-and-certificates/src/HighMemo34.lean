import HighMemoProof34_3
import HighMemoProof34_5
import HighMemoProof34_6
import HighMemoProof34_7
import HighMemoProof34_9
import HighMemoProof34_10
import HighMemoProof34_11
import HighMemoProof34_12
import HighMemoProof34_13
import HighMemoProof34_14
namespace M3Graph
theorem rowMemo34_exact (u:Nat) (hu:u∈hitMasks 4):rowMemo34 u=hitRows34Data.map (rowChoices 4 u):=by
  have h:hitMasks 4=[3, 5, 6, 7, 9, 10, 11, 12, 13, 14]:=by decide
  rw [h] at hu
  simp at hu
  rcases hu with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · subst u
    exact rowMemo34_eq_3
  · subst u
    exact rowMemo34_eq_5
  · subst u
    exact rowMemo34_eq_6
  · subst u
    exact rowMemo34_eq_7
  · subst u
    exact rowMemo34_eq_9
  · subst u
    exact rowMemo34_eq_10
  · subst u
    exact rowMemo34_eq_11
  · subst u
    exact rowMemo34_eq_12
  · subst u
    exact rowMemo34_eq_13
  · subst u
    exact rowMemo34_eq_14
end M3Graph
#print axioms M3Graph.rowMemo34_exact
