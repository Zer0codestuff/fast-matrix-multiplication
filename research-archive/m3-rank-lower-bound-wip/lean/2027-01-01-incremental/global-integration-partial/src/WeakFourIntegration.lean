import FoundationIntegration
import LiteralWeakFourExact
import LiteralFiveCapacity

/-! Transport the certified weak literal-span-four and literal-span-five
bounds to every cyclic coefficient bank. No sharp arbitrary-span-four
assumption and no retired equality14 classification. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Pointcap M3Conductor Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

def LiteralCapacity (M:I→Matrix (Fin 3) (Fin 3) K) (d k:Nat):Prop:=
  ∀ L:Finset I,Module.finrank K (labelSpan (K:=K) M L)≤d→L.card≤k

theorem exact_weak_literal_four_all
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I≤21) :
    LiteralCapacity T.U 4 7 ∧ LiteralCapacity T.V 4 7 ∧ LiteralCapacity T.W 4 7 :=
  ⟨fun L hL=>literalWeakFourCapacity_W hT.rotate hi L hL,
   fun L hL=>literalWeakFourCapacity_W hT.rotate.rotate hi L hL,
   fun L hL=>literalWeakFourCapacity_W hT hi L hL⟩

theorem exact_literal_five_all
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I≤21) :
    LiteralCapacity T.U 5 9 ∧ LiteralCapacity T.V 5 9 ∧ LiteralCapacity T.W 5 9 :=
  ⟨fun L hL=>literalFiveCapacity_W hT.rotate (by decide) (by decide) (by decide) hi L hL,
   fun L hL=>literalFiveCapacity_W hT.rotate.rotate (by decide) (by decide) (by decide) hi L hL,
   fun L hL=>literalFiveCapacity_W hT (by decide) (by decide) (by decide) hi L hL⟩

set_option pp.fullNames true
#print axioms exact_weak_literal_four_all
#print axioms exact_literal_five_all
end M3Integration
