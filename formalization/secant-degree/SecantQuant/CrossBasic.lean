import SecantQuant.Inversions
import SecantQuant.TwoForm

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Bipartite cross 2-form on `Fin (r + r)` representing an `r × r` matrix `M`:
`crossForm M = sum_{i, j : Fin r} M i j • e_{inl i} ∧ e_{inr j}`. -/
def crossForm {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) : ExtAlg (r + r) :=
  twoForm (Matrix.fromBlocks 0 M (-Mᵀ) 0 |>.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)

end SecantQuant
