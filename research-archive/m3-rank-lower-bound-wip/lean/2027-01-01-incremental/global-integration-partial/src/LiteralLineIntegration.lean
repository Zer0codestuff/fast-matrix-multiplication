import WeakFourIntegration
import LiteralLineCapacity

/-! Exact sharp singleton-normal bound in all three literal banks.
No reliance on the weaker line-three or retired sharp span-four. -/
namespace M3Integration
open M3Foundation M3Native M3Pointcap M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem exact_literal_line_all
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I≤21) :
    LiteralCapacity T.U 1 2 ∧ LiteralCapacity T.V 1 2 ∧ LiteralCapacity T.W 1 2 :=
  ⟨fun L hL=>literalLineCapacity_U hT hi L hL,
   fun L hL=>literalLineCapacity_V hT hi L hL,
   fun L hL=>literalLineCapacity_W hT hi L hL⟩

set_option pp.fullNames true
#print axioms exact_literal_line_all
end M3Integration
