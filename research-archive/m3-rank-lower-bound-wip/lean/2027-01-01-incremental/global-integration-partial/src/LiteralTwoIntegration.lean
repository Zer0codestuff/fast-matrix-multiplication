import WeakFourIntegration
import LiteralTwoCapacity

/-! Exact sharp codimension-two normal bound in all three literal banks.
No reliance on the weaker line-three or retired sharp span-four. -/
namespace M3Integration
open M3Foundation M3Native M3Pointcap M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem exact_literal_two_all
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I≤21) :
    LiteralCapacity T.U 2 4 ∧ LiteralCapacity T.V 2 4 ∧ LiteralCapacity T.W 2 4 :=
  ⟨fun L hL=>literalTwoCapacity_U hT hi L hL,
   fun L hL=>literalTwoCapacity_V hT hi L hL,
   fun L hL=>literalTwoCapacity_W hT hi L hL⟩

set_option pp.fullNames true
#print axioms exact_literal_two_all
end M3Integration
