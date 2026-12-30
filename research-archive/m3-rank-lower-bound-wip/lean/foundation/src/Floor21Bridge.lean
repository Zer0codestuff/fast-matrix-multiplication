import Floor21BridgeForms
import TapeOperations
import MMRank.PublicTheorem

/-! Unconditional length floor for the local Brent representation, obtained
from the independently built, licensed Ivanov theorem. -/
namespace M3Foundation
variable {K I : Type*} [Field K] [Fintype I]
theorem MatrixTape.BrentExact.length_ge_twenty_one
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) : 21 ≤ Fintype.card I :=
  MMRank.matrix_multiplication_length_ge_twenty_one
    T.floor21Left T.floor21Right T.W h.floor21_ab

/-- The previously established length floor discharges the local minimality
premise for every exact length-21 tape over any field. -/
theorem MatrixTape.BrentExact.isMinimal_of_card_eq21
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hc : Fintype.card I = 21) : T.IsMinimal := by
  refine ⟨h, ?_⟩
  intro n hn T' hT'
  have hp := hT'.length_ge_twenty_one
  simp only [Fintype.card_fin] at hp
  omega

#print axioms M3Foundation.MatrixTape.BrentExact.length_ge_twenty_one
#print axioms M3Foundation.MatrixTape.BrentExact.isMinimal_of_card_eq21
end M3Foundation
